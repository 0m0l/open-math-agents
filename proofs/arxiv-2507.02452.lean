import OMAStatements.S_arxiv_2507_02452

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2507_02452
noncomputable section
namespace Barrier

abbrev P := ℤ × ℤ
abbrev Field := P → Bool
abbrev Rate := Set.Icc (0 : ℝ) 1

def law (a : Rate) : Measure Field :=
  Measure.infinitePi (fun _ : P => bernoulliMeasure false true a)

instance (a : Rate) : IsProbabilityMeasure (law a) := by
  unfold law
  infer_instance

def w (a : Rate) (b : Bool) : ℝ := if b then 1 - a.val else a.val

def box (S : Finset P) (g : Field) : Set Field := {f | ∀ p ∈ S, f p = g p}

lemma box_mass (a : Rate) (S : Finset P) (g : Field) :
    (law a).real (box S g) = ∏ p ∈ S, w a (g p) := by
  change ((Measure.infinitePi (fun _ : P => bernoulliMeasure false true a))
    (Set.pi (S : Set P) (fun p => {g p}))).toReal = _
  rw [Measure.infinitePi_pi _ (by measurability), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  change (bernoulliMeasure false true a).real {g p} = _
  cases g p <;> simp [w]

def X (p : P) := p.1 + 2 * p.2
def E (p : P) : P := (p.1, p.2 + 1)
def D (d : Bool) (p : P) : P :=
  if d then (p.1 + 1, p.2 - 1) else (p.1 - 1, p.2)

lemma XD (d : Bool) (p : P) : X (D d p) = X p - 1 := by
  cases d <;> simp [X, D] <;> omega

inductive Reach (f : Field) (h : ℤ) : ℕ → P → Prop
  | done {n p} : h ≤ X p → Reach f h n p
  | east {n p} : f p = false → Reach f h n (E p) → Reach f h (n+1) p
  | step {n p} (d : Bool) : Reach f h n (D d p) → Reach f h (n+1) p

variable {f : Field} {h : ℤ} {p : P} {n : ℕ}

lemma extend (r : Reach f h n p) : Reach f h (n+1) p := by
  induction r with
  | done hx => exact .done hx
  | east hf _ ih => exact .east hf ih
  | step d _ ih => exact .step d ih

lemma push (r : Reach f h (n+1) p) (hp : X p < h) : Reach f h n (E p) := by
  induction n generalizing p with
  | zero =>
    cases r with
    | done hx => omega
    | east _ rr => exact rr
    | step d rr =>
      cases rr with
      | done hx => rw [XD] at hx; omega
  | succ n ih =>
    cases r with
    | done hx => omega
    | east _ rr => exact rr
    | step d rr =>
      apply Reach.step d
      rw [show D d (E p) = E (D d p) by cases d <;> simp [D, E]]
      exact ih rr (by rw [XD]; omega)

inductive Phase
  | free
  | one (d : Bool)
  | two (d : Bool)

open Phase

def next : Phase → Phase
  | two d => one d
  | _ => free

def ok : Phase → Bool → Prop
  | free, _ => True
  | one b, d | two b, d => b = d

def avoid (f : Field) (h : ℤ) (n : ℕ) (p : P) : Phase → Prop
  | free => True
  | one d => ¬ Reach f h n (D (!d) p)
  | two d => ¬ Reach f h n (D (!d) p) ∧ ¬ Reach f h n (D (!d) (E p))

inductive Walk (f : Field) (h : ℤ) : ℕ → Finset P → P → Phase → Prop
  | done {n S p m} : h ≤ X p → Walk f h n S p m
  | east {n S p m} : p ∉ S → f p = false →
      Walk f h n (insert p S) (E p) (next m) → Walk f h (n+1) S p m
  | step {n S p m} (d : Bool) : p ∉ S → f p = true → ok m d →
      Walk f h n (insert p S) (D d p) (two d) → Walk f h (n+1) S p m

lemma pad {S : Finset P} {m : Phase} (r : Walk f h n S p m) :
    Walk f h (n+1) S p m := by
  induction r with
  | done ht => exact .done ht
  | east b c _ hrec => exact .east b c hrec
  | step d b c u _ hrec => exact .step d b c u hrec

lemma tracePath (r : Reach f h n p) (S : Finset P) (m : Phase)
    (hs : ∀ q ∈ S, ¬ Reach f h n q) (ha : avoid f h n p m) :
    Walk f h n S p m := by
  induction n generalizing S m p with
  | zero =>
    cases r with
    | done hx => exact .done hx
  | succ n ih =>
    by_cases hx : h ≤ X p
    · exact .done hx
    have fresh : p ∉ S := fun hp => hs p hp r
    by_cases short : Reach f h n p
    · have hsmall : avoid f h n p m := by
        cases m with
        | free => trivial
        | one d => exact fun a => ha (extend a)
        | two d => exact ⟨fun a => ha.1 (extend a), fun a => ha.2 (extend a)⟩
      have hw := ih short S m (fun q hq a => hs q hq (extend a)) hsmall
      exact pad hw
    have hist : ∀ q ∈ insert p S, ¬ Reach f h n q := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact short
      · exact fun a => hs q hq (extend a)
    cases hf : f p with
    | false =>
      refine .east fresh hf (ih (push r (by omega)) _ _ hist ?_)
      cases m with
      | free | one => trivial
      | two d => exact fun a => ha.2 (extend a)
    | true =>
      cases r with
      | done ht => contradiction
      | east he => simp [hf] at he
      | step d rr =>
        refine .step d fresh hf ?_ (ih rr _ _ hist ?_)
        · cases m with
          | free => trivial
          | one b =>
            by_cases hb : b = d
            · exact hb
            · have : (!b) = d := by cases b <;> cases d <;> simp_all
              exact False.elim (ha (this.symm ▸ extend rr))
          | two b =>
            by_cases hb : b = d
            · exact hb
            · have : (!b) = d := by cases b <;> cases d <;> simp_all
              exact False.elim (ha.1 (this.symm ▸ extend rr))
        · constructor
          · intro a
            have he := push (extend a) (by rw [XD, XD]; omega)
            rw [show E (D (!d) (D d p)) = p by cases d <;> simp [D, E]] at he
            exact short he
          · rw [show D (!d) (E (D d p)) = p by cases d <;> simp [D, E]]
            exact short

def cap : Phase → ℝ
  | free => 2
  | one _ => 1.25
  | two _ => 1

def count : Phase → ℝ
  | free => 2
  | _ => 1

def tilt (h : ℤ) (p : P) : ℝ := (0.7 : ℝ) ^ (h - X p)

lemma tiltE (h : ℤ) (p : P) : tilt h (E p) = tilt h p * (100 / 49) := by
  unfold tilt
  rw [show h - X (E p) = h - X p + (-2) by simp [E, X]; omega,
    zpow_add₀ (by norm_num)]
  norm_num

lemma tiltD (h : ℤ) (p : P) (d : Bool) : tilt h (D d p) = tilt h p * 0.7 := by
  unfold tilt
  rw [XD, show h - (X p - 1) = h - X p + 1 by omega, zpow_add₀ (by norm_num), zpow_one]

lemma drift (a : Rate) (ha : a.val ≤ 0.138) (m : Phase) :
    w a false * (100/49) * cap (next m) + count m * (w a true * 0.7 * 1) ≤ cap m := by
  cases m <;> simp only [w, cap, next, count, Bool.false_eq_true, if_false, if_true] <;>
    linarith [a.property.1]

def event (h : ℤ) (n : ℕ) (S : Finset P) (g : Field) (p : P) (m : Phase) :
    Set Field := {f | f ∈ box S g ∧ Walk f h n S p m}

lemma upd {S : Finset P} {g : Field} (hg : f ∈ box S g) :
    f ∈ box (insert p S) (Function.update g p (f p)) := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · simp
  by_cases e : q = p
  · simp [e]
  · simpa [e] using hg q hq

lemma box_step (a : Rate) (S : Finset P) (g : Field) (hp : p ∉ S) (b : Bool) :
    (law a).real (box (insert p S) (Function.update g p b)) =
      w a b * (law a).real (box S g) := by
  rw [box_mass, box_mass, Finset.prod_insert hp, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [Function.update_of_ne (by rintro rfl; contradiction)]

def fork (m : Phase) (B : Bool → Set Field) : Set Field :=
  match m with
  | free => B false ∪ B true
  | one d | two d => B d

lemma in_fork {B : Bool → Set Field} {m : Phase} {d : Bool}
    (ho : ok m d) (hb : f ∈ B d) : f ∈ fork m B := by
  cases m with
  | free => cases d <;> simp [fork, hb]
  | one b | two b => change b = d at ho; simp [fork, ho, hb]

lemma fork_le (a : Rate) (m : Phase) (B : Bool → Set Field) (c : ℝ)
    (hb : ∀ d, (law a).real (B d) ≤ c) :
    (law a).real (fork m B) ≤ count m * c := by
  cases m with
  | free =>
    rw [fork, count, two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add (hb _) (hb _))
  | one d | two d => simpa [fork, count] using hb d

lemma bound (a : Rate) (ha : a.val ≤ 0.138) (h : ℤ) (n : ℕ) (S : Finset P)
    (g : Field) (p : P) (m : Phase) :
    (law a).real (event h n S g p m) ≤ (law a).real (box S g) * tilt h p * cap m := by
  induction n generalizing S g p m with
  | zero =>
    by_cases hx : h ≤ X p
    · have ht : 1 ≤ tilt h p := one_le_zpow_of_nonpos₀ (by norm_num) (by norm_num) (by omega)
      have hc : 1 ≤ cap m := by cases m <;> norm_num [cap]
      refine (measureReal_mono (s₂ := box S g) (fun _ hf => hf.1)).trans ?_
      exact (le_mul_of_one_le_right measureReal_nonneg ht).trans
        (le_mul_of_one_le_right (mul_nonneg measureReal_nonneg (by linarith : 0 ≤ tilt h p)) hc)
    · have he : event h 0 S g p m = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro f ⟨_, hw⟩
        cases hw with
        | done hq => contradiction
      rw [he, measureReal_empty]
      have ht : 0 < tilt h p := by unfold tilt; positivity
      have hc : 0 < cap m := by cases m <;> norm_num [cap]
      exact mul_nonneg (mul_nonneg measureReal_nonneg ht.le) hc.le
  | succ n ih =>
    by_cases hx : h ≤ X p
    · have ht : 1 ≤ tilt h p := one_le_zpow_of_nonpos₀ (by norm_num) (by norm_num) (by omega)
      have hc : 1 ≤ cap m := by cases m <;> norm_num [cap]
      refine (measureReal_mono (s₂ := box S g) (fun _ hf => hf.1)).trans ?_
      exact (le_mul_of_one_le_right measureReal_nonneg ht).trans
        (le_mul_of_one_le_right (mul_nonneg measureReal_nonneg (by linarith : 0 ≤ tilt h p)) hc)
    by_cases hp : p ∈ S
    · have he : event h (n+1) S g p m = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro f ⟨_, hw⟩
        cases hw <;> contradiction
      rw [he, measureReal_empty]
      have ht : 0 < tilt h p := by unfold tilt; positivity
      have hc : 0 < cap m := by cases m <;> norm_num [cap]
      exact mul_nonneg (mul_nonneg measureReal_nonneg ht.le) hc.le
    let A := event h n (insert p S) (Function.update g p false) (E p) (next m)
    let B := fun d => event h n (insert p S) (Function.update g p true) (D d p) (two d)
    have sub : event h (n+1) S g p m ⊆ A ∪ fork m B := by
      rintro f ⟨hg, hw⟩
      have hu := upd (p := p) hg
      cases hw with
      | done => contradiction
      | east _ hf hr => rw [hf] at hu; exact Or.inl ⟨hu, hr⟩
      | step d _ hf ho hr => rw [hf] at hu; exact Or.inr (in_fork ho ⟨hu, hr⟩)
    let z := (law a).real (box S g) * tilt h p
    have hz : 0 ≤ z := mul_nonneg measureReal_nonneg (by unfold tilt; positivity)
    have ea : (law a).real A ≤ z * (w a false * (100/49) * cap (next m)) := by
      refine (ih _ _ _ _).trans ?_
      rw [box_step a S g hp, tiltE]
      unfold z
      exact le_of_eq (by ring)
    have eb : ∀ d, (law a).real (B d) ≤ z * (w a true * 0.7 * 1) := by
      intro d
      refine (ih _ _ _ _).trans ?_
      rw [box_step a S g hp, tiltD, cap]
      unfold z
      exact le_of_eq (by ring)
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      ((add_le_add ea (fork_le a m B _ eb)).trans ?_))
    change _ ≤ z * cap m
    rw [mul_left_comm (count m) z, ← mul_add]
    exact mul_le_mul_of_nonneg_left (drift a ha m) hz

abbrev Coins (t : ℕ) := Fin t → Fin (t + 1) → Bool

def sample (t : ℕ) (f : Field) : Coins t := fun s i => f (s.val, i.val)

def cost : ℕ → ℕ
  | 0 => 1
  | s+1 => 1 + cost s + cost s + 1

lemma more (r : Reach f h n p) (k : ℕ) : Reach f h (n+k) p := by
  induction k with
  | zero => exact r
  | succ _ ih => exact extend ih

lemma bridge (t s : ℕ) (i : ℕ) (hi : i + s ≤ t)
    (hz : stavConfig t (coinField t (sample t f)) s ⟨i, by omega⟩ = false)
    (r : Reach f h n ((s : ℤ), (i : ℤ) + 1)) :
    Reach f h (n + cost s) ((s : ℤ), (i : ℤ)) := by
  induction s generalizing i n with
  | zero => simp [stavConfig] at hz
  | succ s ih =>
    have pass : ∀ (j : ℕ) (hj : j + s ≤ t),
        (stavConfig t (coinField t (sample t f)) s ⟨j, by omega⟩ &&
          f ((s : ℤ), (j : ℤ))) = false →
        ∀ k : ℕ, Reach f h k ((s : ℤ), (j : ℤ) + 1) →
          Reach f h (k + cost s) ((s : ℤ), (j : ℤ)) := by
      intro j hj z k hr
      cases hf : f ((s : ℤ), (j : ℤ)) with
      | false =>
        have hc : 0 < cost s := by cases s <;> simp [cost]
        rw [show k + cost s = k + (cost s - 1) + 1 by omega]
        exact .east hf (more hr _)
      | true =>
        simp only [hf, Bool.and_true] at z
        exact ih j hj z hr
    have hit : i < t := by omega
    have hst : s < t := by omega
    simp only [stavConfig, stavStepRow, dif_pos hit, coinField, dif_pos hst, sample,
      Bool.or_eq_false_iff] at hz
    have r₁ : Reach f h (n+1) ((s : ℤ), ((i + 1 : ℕ) : ℤ) + 1) := by
      apply Reach.step true
      simpa [D] using r
    have r₂ := pass (i+1) (by omega) hz.2 _ r₁
    rw [Nat.cast_add, Nat.cast_one] at r₂
    have r₃ := pass i (by omega) hz.1 _ r₂
    rw [cost, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    apply Reach.step false
    simpa [D] using r₃

def coord (t : ℕ) (u : Fin t × Fin (t+1)) : P := (u.1.val, u.2.val)

lemma fiber_mass (a : Rate) (t : ℕ) (ξ : Coins t) :
    (law a).real {f | sample t f = ξ} = coinWeight t a.val ξ := by
  classical
  have inj : Function.Injective (coord t) := by
    rintro ⟨s,i⟩ ⟨s',i'⟩ eq
    simpa [coord, Fin.ext_iff] using eq
  let g : Field := Function.extend (coord t) (fun u => ξ u.1 u.2) (fun _ => false)
  have eg (u : Fin t × Fin (t+1)) : g (coord t u) = ξ u.1 u.2 :=
    inj.extend_apply _ _ u
  have eq : {f | sample t f = ξ} = box (Finset.univ.image (coord t)) g := by
    ext f
    change sample t f = ξ ↔ ∀ p ∈ Finset.univ.image (coord t), f p = g p
    constructor
    · intro he p hp
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      rw [eg]
      exact congrFun (congrFun he u.1) u.2
    · intro he
      funext s i
      exact (he _ (Finset.mem_image_of_mem (coord t) (Finset.mem_univ (s,i)))).trans (eg (s,i))
  rw [eq, box_mass, Finset.prod_image inj.injOn, Fintype.prod_prod_type]
  simp only [eg, w, coinWeight]

def alive (t : ℕ) (ξ : Coins t) := stavConfig t (coinField t ξ) t 0

lemma live_le (a : Rate) (t : ℕ) :
    (law a).real {f | alive t (sample t f) = true} ≤ originProb t a.val := by
  let A := fun ξ : Coins t => if alive t ξ then {f | sample t f = ξ} else (∅ : Set Field)
  have sub : {f | alive t (sample t f) = true} ⊆ ⋃ ξ, A ξ := by
    intro f hf
    change alive t (sample t f) = true at hf
    exact Set.mem_iUnion.mpr ⟨sample t f, by simp [A, hf]⟩
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  unfold originProb
  refine Finset.sum_le_sum fun ξ _ => ?_
  change (law a).real (A ξ) ≤ if alive t ξ then coinWeight t a.val ξ else 0
  cases he : alive t ξ <;> simp [A, he, fiber_mass]

lemma dead_le (a : Rate) (ha : a.val ≤ 0.138) (t : ℕ) :
    (law a).real {f | alive t (sample t f) = false} ≤ 0.98 := by
  let g : Field := fun _ => false
  have sub : {f | alive t (sample t f) = false} ⊆
      event ((t : ℤ)+2) (0 + cost t) ∅ g ((t : ℤ), 0) free := by
    intro f hf
    have r : Reach f ((t : ℤ)+2) 0 ((t : ℤ), (↑(0 : ℕ) : ℤ) + 1) :=
      .done (by simp [X])
    have hr := bridge t t 0 (by omega) hf r
    exact ⟨by simp [box], tracePath hr ∅ free (by simp) trivial⟩
  refine (measureReal_mono sub).trans ((bound a ha _ _ _ _ _ _).trans ?_)
  rw [box_mass, Finset.prod_empty]
  norm_num [tilt, X, cap]

lemma survival (a : Rate) (ha : a.val ≤ 0.138) (t : ℕ) :
    0.02 ≤ originProb t a.val := by
  have sub : (Set.univ : Set Field) ⊆ {f | alive t (sample t f) = false} ∪
      {f | alive t (sample t f) = true} := by
    intro f _
    cases he : alive t (sample t f) <;> simp [he]
  have h := (measureReal_mono (μ := law a) sub).trans
    ((measureReal_union_le _ _).trans (add_le_add (dead_le a ha t) (live_le a t)))
  rw [probReal_univ] at h
  linarith

lemma death_one : (1 : ℝ) ∈ deathSet := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  intro ε he
  refine ⟨1, ?_⟩
  rintro (_ | t) ht
  · omega
  suffices originProb (t+1) 1 = 0 by rwa [this]
  unfold originProb
  apply Finset.sum_eq_zero
  intro ξ _
  by_cases h : ∃ s j, ξ s j = true
  · obtain ⟨s,j,hj⟩ := h
    have hz : coinWeight (t+1) 1 ξ = 0 := by
      unfold coinWeight
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj]
    simp [hz]
  · have hf (s j) : ξ s j = false := by
      cases heq : ξ s j with
      | false => rfl
      | true => exact (h ⟨s,j,heq⟩).elim
    simp [stavConfig, stavStepRow, coinField, hf]

end Barrier
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_02452.main := by
  refine lt_of_lt_of_le (show (0.1370721 : ℝ) < 0.138 by norm_num) ?_
  refine le_csInf ⟨1, Barrier.death_one⟩ ?_
  rintro a ⟨ha, hb, hc⟩
  by_contra! h
  obtain ⟨T, hT⟩ := hc 0.02 (by norm_num)
  exact (not_lt_of_ge (Barrier.survival ⟨a, ha, hb⟩ h.le T)) (hT T le_rfl)
