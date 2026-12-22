import OMAStatements.S_wp_o_minimal

namespace OMA.R_wp_o_minimal_R1

open OMA.S_wp_o_minimal
open Set Filter Function Topology

/- Finiteness for fixed equations. T may be the family of all terms.
   The four closure clauses force it to contain every term. -/
def H1 : Prop :=
  ∀ L : ℝ → ℝ, (∀ x : ℝ, 2 < x → AnalyticAt ℝ L x ∧ 0 < deriv L x) →
    (∀ x : ℝ, 2 < x → L (Real.log x + 2 - Real.log 2) = L x - 1) →
    let A := fun t : ℝ => L (3 + t ^ 2)
    ∃ T : ∀ n : ℕ, Set ((Fin n → ℝ) → ℝ),
      (∀ n (c : ℝ), (fun _ => c) ∈ T n) ∧
      (∀ n (i : Fin n), (fun x => x i) ∈ T n) ∧
      (∀ n, ∀ f ∈ T n, ∀ g ∈ T n, f + g ∈ T n ∧ f * g ∈ T n) ∧
      (∀ n k : ℕ, ∀ f ∈ T n, (iteratedDeriv k A) ∘ f ∈ T n) ∧
      ∀ n, ∀ f ∈ T n, {x | f x = 0 ∧ ∀ᶠ y in 𝓝[≠] x, f y ≠ 0}.Finite

def H2 : Prop :=
  ∀ A : ℝ → ℝ, AnalyticOnNhd ℝ A univ →
    (∃ T : ∀ n : ℕ, Set ((Fin n → ℝ) → ℝ),
      (∀ n (c : ℝ), (fun _ => c) ∈ T n) ∧
      (∀ n (i : Fin n), (fun x => x i) ∈ T n) ∧
      (∀ n, ∀ f ∈ T n, ∀ g ∈ T n, f + g ∈ T n ∧ f * g ∈ T n) ∧
      (∀ n k : ℕ, ∀ f ∈ T n, (iteratedDeriv k A) ∘ f ∈ T n) ∧
      ∀ n, ∀ f ∈ T n, {x | f x = 0 ∧ ∀ᶠ y in 𝓝[≠] x, f y ≠ 0}.Finite) →
    ∃ T : ∀ n : ℕ, Set ((Fin n → ℝ) → ℝ),
      (∀ n (c : ℝ), (fun _ => c) ∈ T n) ∧
      (∀ n (i : Fin n), (fun x => x i) ∈ T n) ∧
      (∀ n, ∀ f ∈ T n, ∀ g ∈ T n, f + g ∈ T n ∧ f * g ∈ T n) ∧
      (∀ n k : ℕ, ∀ f ∈ T n, (iteratedDeriv k A) ∘ f ∈ T n) ∧
      ∀ m n : ℕ, ∀ f ∈ T (m+n), ∃ N : ℕ, ∀ b : Fin m → ℝ,
        let s := {x : Fin n → ℝ | f (Fin.append b x) = 0}
        let C := connectedComponentIn s '' s
        C.Finite ∧ C.ncard ≤ N

def H3 : Prop :=
  ∀ A : ℝ → ℝ, AnalyticOnNhd ℝ A univ →
    (∃ T : ∀ n : ℕ, Set ((Fin n → ℝ) → ℝ),
      (∀ n (c : ℝ), (fun _ => c) ∈ T n) ∧
      (∀ n (i : Fin n), (fun x => x i) ∈ T n) ∧
      (∀ n, ∀ f ∈ T n, ∀ g ∈ T n, f + g ∈ T n ∧ f * g ∈ T n) ∧
      (∀ n k : ℕ, ∀ f ∈ T n, (iteratedDeriv k A) ∘ f ∈ T n) ∧
      ∀ m n : ℕ, ∀ f ∈ T (m+n), ∃ N : ℕ, ∀ b : Fin m → ℝ,
        let s := {x : Fin n → ℝ | f (Fin.append b x) = 0}
        let C := connectedComponentIn s '' s
        C.Finite ∧ C.ncard ≤ N) →
    ∃ D : ∀ n : ℕ, Set (Set (Fin n → ℝ)), IsExpansionOfRealField D ∧
      {x : Fin 2 → ℝ | A (x 0) = x 1} ∈ D 2 ∧
      ∀ B ∈ D 1, let s := {t : ℝ | (fun _ => t) ∈ B}
        (connectedComponentIn s '' s).Finite

lemma meet {D : ∀ n : ℕ, Set (Set (Fin n → ℝ))} (h : IsExpansionOfRealField D)
    {n : ℕ} {P Q : (Fin n → ℝ) → Prop}
    (hp : {x | P x} ∈ D n) (hq : {x | Q x} ∈ D n) :
    {x | P x ∧ Q x} ∈ D n := by
  have H := h.2.1 n _ (h.2.2.1 n _ (h.2.1 n _ hp) _ (h.2.1 n _ hq))
  rw [compl_union, compl_compl, compl_compl] at H
  exact H

lemma bindLast {D : ∀ n : ℕ, Set (Set (Fin n → ℝ))} (h : IsExpansionOfRealField D)
    {n : ℕ} {P : (Fin (n+1) → ℝ) → Prop} (hp : {x | P x} ∈ D (n+1)) :
    {x : Fin n → ℝ | ∃ t : ℝ, P (Fin.snoc x t)} ∈ D n := by
  convert h.2.2.2.2.2.1 n _ hp using 1
  ext x
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨Fin.snoc x t, ht, Fin.init_snoc _ _⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (Fin.last n), by simpa using hy⟩

lemma padLeft {D : ∀ n : ℕ, Set (Set (Fin n → ℝ))} (h : IsExpansionOfRealField D)
    {m : ℕ} {A : Set (Fin m → ℝ)} (ha : A ∈ D m)
    (n p : ℕ) (e : p = n + m) (g : Fin m → Fin p) (hg : ∀ i, (g i).val = n + i.val) :
    {x : Fin p → ℝ | (fun i => x (g i)) ∈ A} ∈ D p := by
  induction n generalizing p with
  | zero =>
    rw [Nat.zero_add] at e
    subst p
    have eg : g = id := by
      funext i
      apply Fin.ext
      simpa using hg i
    subst g
    exact ha
  | succ n ih =>
    cases p with
    | zero => omega
    | succ p =>
      let g' : Fin m → Fin p := fun i => ⟨n + i.val, by omega⟩
      have eg : g = fun i => (g' i).succ := by
        funext i
        apply Fin.ext
        change (g i).val = n + i.val + 1
        rw [hg]
        omega
      subst g
      exact h.2.2.2.2.1 p _ (ih p (by omega) g' (fun _ => rfl))

lemma collapse {D : ∀ n : ℕ, Set (Set (Fin n → ℝ))} (h : IsExpansionOfRealField D)
    (n k : ℕ) (B : Set (Fin (n+k) → ℝ)) (hb : B ∈ D (n+k))
    (u : Fin (n+k) → Fin n) (hu : ∀ i, i.val < n → (u i).val = i.val) :
    {x : Fin n → ℝ | (fun i => x (u i)) ∈ B} ∈ D n := by
  induction k with
  | zero =>
    have eu : u = id := funext fun i => Fin.ext (hu i i.isLt)
    subst u
    exact hb
  | succ k ih =>
    let l := Fin.last (n+k)
    let j : Fin (n+k) := ⟨(u l).val, by omega⟩
    have uj : u j.castSucc = u l := Fin.ext (hu j.castSucc (u l).isLt)
    have hd := h.2.2.2.2.2.2.1 _ l j.castSucc
    have hc := h.2.2.2.2.2.1 _ _ (meet h (P := fun x => x ∈ B) hb hd)
    have H := ih _ hc (fun i => u i.castSucc) (fun i hi => hu _ hi)
    convert H using 1
    ext x
    constructor
    · intro hx
      refine ⟨fun i => x (u i), ⟨hx, ?_⟩, rfl⟩
      exact congrArg x uj.symm
    · rintro ⟨y, ⟨hy, he⟩, ey⟩
      have ee : (fun i => x (u i)) = y := by
        funext i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · change x (u l) = y l
          rw [he, ← uj]
          exact (congrFun ey j).symm
        · exact (congrFun ey a).symm
      change (fun i => x (u i)) ∈ B
      rw [ee]
      exact hy

lemma coords {D : ∀ n : ℕ, Set (Set (Fin n → ℝ))} (h : IsExpansionOfRealField D)
    {m n : ℕ} {A : Set (Fin m → ℝ)} (ha : A ∈ D m) (φ : Fin m → Fin n) :
    {x : Fin n → ℝ | (fun i => x (φ i)) ∈ A} ∈ D n := by
  let g : Fin m → Fin (n+m) := fun i => ⟨n + i.val, by omega⟩
  let u : Fin (n+m) → Fin n := fun i =>
    if hi : i.val < n then ⟨i.val, hi⟩ else φ ⟨i.val - n, by omega⟩
  have hu : ∀ i, i.val < n → (u i).val = i.val := by
    intro i hi
    simp [u, hi]
  have he : ∀ i, u (g i) = φ i := by
    intro i
    simp [u, g]
  have H := collapse h n m _ (padLeft h ha n _ rfl g (fun _ => rfl)) u hu
  change {x : Fin n → ℝ | (fun i => x (u (g i))) ∈ A} ∈ D n at H
  simpa only [he] using H

lemma inverseGraph {D : ∀ n : ℕ, Set (Set (Fin n → ℝ))} (h : IsExpansionOfRealField D)
    {L f : ℝ → ℝ} (ha : {x : Fin 2 → ℝ | L (3 + x 0 ^ 2) = x 1} ∈ D 2)
    (hf : ∀ t y, f t = y ↔ (t < L 3 ∧ y = 3) ∨ (3 ≤ y ∧ L y = t)) :
    {x : Fin 2 → ℝ | f (x 0) = x 1} ∈ D 2 := by
  have hh := h
  obtain ⟨_, _, un, _, _, _, _, pt, lt, add, mul⟩ := hh
  have h₁ : {x : Fin 3 → ℝ | x 0 < x 2 ∧ x 2 = L 3 ∧ x 1 = 3} ∈ D 3 :=
    meet h (coords h lt ![0, 2]) (meet h (coords h (pt (L 3)) ![2])
      (coords h (pt 3) ![1]))
  have h₂ : {x : Fin 5 → ℝ | x 3 = 3 ∧ x 2 * x 2 = x 4 ∧ x 3 + x 4 = x 1 ∧
      L (3 + x 2 ^ 2) = x 0} ∈ D 5 :=
    meet h (coords h (pt 3) ![3]) (meet h (coords h mul ![2, 2, 4])
      (meet h (coords h add ![3, 4, 1]) (coords h ha ![2, 0])))
  have hl : {x : Fin 2 → ℝ | ∃ z : ℝ, x 0 < z ∧ z = L 3 ∧ x 1 = 3} ∈ D 2 :=
    bindLast h h₁
  have hr : {x : Fin 2 → ℝ | ∃ v r w : ℝ, r = 3 ∧ v * v = w ∧ r + w = x 1 ∧
      L (3 + v ^ 2) = x 0} ∈ D 2 :=
    bindLast h (bindLast h (bindLast h h₂))
  convert un 2 _ hl _ hr using 1
  ext x
  simp only [mem_ofPred_eq, mem_union, hf]
  constructor
  · rintro (⟨ht, hy⟩ | ⟨hy, ht⟩)
    · exact Or.inl ⟨_, ht, rfl, hy⟩
    · right
      have hs := Real.sq_sqrt (sub_nonneg.mpr hy)
      exact ⟨Real.sqrt (x 1 - 3), 3, x 1 - 3, rfl, by rwa [← sq],
        by ring, by rw [hs, show (3 : ℝ) + (x 1 - 3) = x 1 by ring, ht]⟩
  · rintro (⟨z, hz, rfl, hy⟩ | ⟨v, r, w, rfl, rfl, hw, ht⟩)
    · exact Or.inl ⟨hz, hy⟩
    · right
      rw [← hw, ← sq]
      exact ⟨le_add_of_nonneg_right (sq_nonneg v), ht⟩

lemma stepBounds {x : ℝ} (hx : 2 < x) :
    2 < Real.log x + 2 - Real.log 2 ∧
    Real.log x + 2 - Real.log 2 ≤ (x + 2) / 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 := Real.log_lt_log h2 hx
  have h3 := Real.log_le_sub_one_of_pos (div_pos (h2.trans hx) h2)
  rw [Real.log_div (h2.trans hx).ne' h2.ne'] at h3
  constructor <;> linarith

lemma mainBound {L : ℝ → ℝ} (hm : StrictMonoOn L (Ioi 2))
    (he : ∀ x : ℝ, 2 < x → L (Real.log x + 2 - Real.log 2) = L x - 1)
    (x : ℝ) (hx : 2 < x) : L x ≤ x / 2 + L 6 := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  induction n generalizing x with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases h : x ≤ 6
    · have H := hm.monotoneOn (show x ∈ Ioi (2 : ℝ) from hx)
        (show (6 : ℝ) ∈ Ioi 2 from by norm_num) h
      linarith
    · push_cast at hn
      obtain ⟨h₁, h₂⟩ := stepBounds hx
      have H := ih _ h₁ (by linarith)
      rw [he _ hx] at H
      linarith

lemma expStep {L : ℝ → ℝ} (hm : StrictMonoOn L (Ioi 2))
    (he : ∀ x : ℝ, 2 < x → L (Real.log x + 2 - Real.log 2) = L x - 1)
    (x : ℝ) (hx : 6 ≤ x) : L (Real.exp x) ≤ L x + 2 := by
  have hex : 2 < Real.exp x := by linarith [Real.add_one_le_exp x]
  have e := he _ hex
  rw [Real.log_exp] at e
  have h := (stepBounds hex).1
  rw [Real.log_exp] at h
  obtain ⟨h₁, h₂⟩ := stepBounds h
  have h3 : Real.log (x + 2 - Real.log 2) + 2 - Real.log 2 ≤ x := by
    linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have h4 := hm.monotoneOn h₁ (show 2 < x by linarith) h3
  rw [he _ h, e] at h4
  linarith

lemma iterateBound {L : ℝ → ℝ} (hm : StrictMonoOn L (Ioi 2))
    (he : ∀ x : ℝ, 2 < x → L (Real.log x + 2 - Real.log 2) = L x - 1)
    (t : ℝ) (ht : 6 ≤ t) (k : ℕ) :
    6 ≤ Real.exp^[k] t ∧ L (Real.exp^[k] t) ≤ t / 2 + L 6 + 2 * k := by
  induction k with
  | zero =>
    simpa using And.intro ht (mainBound hm he t (by linarith))
  | succ k ih =>
    rw [iterate_succ_apply']
    constructor
    · linarith [Real.add_one_le_exp (Real.exp^[k] t), ih.1]
    · push_cast
      linarith [expStep hm he _ ih.1, ih.2]

lemma ontoRay {L : ℝ → ℝ} (hc : ContinuousOn L (Ioi 2))
    (he : ∀ x : ℝ, 2 < x → L (Real.log x + 2 - Real.log 2) = L x - 1)
    (t : ℝ) (ht : L 3 ≤ t) : ∃ y : ℝ, 3 ≤ y ∧ L y = t := by
  have hb : ∀ n : ℕ, ∃ x : ℝ, 3 ≤ x ∧ L x = L 3 + n := by
    intro n
    induction n with
    | zero => exact ⟨3, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx, ex⟩ := ih
      have hy : 3 ≤ 2 * Real.exp (x - 2) := by
        linarith [Real.add_one_le_exp (x - 2)]
      have e := he (2 * Real.exp (x - 2)) (by linarith)
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        show Real.log 2 + (x - 2) + 2 - Real.log 2 = x by ring, ex] at e
      exact ⟨_, hy, by push_cast; linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (t - L 3)
  obtain ⟨x, hx, ex⟩ := hb n
  have H : ContinuousOn L (Icc 3 x) :=
    hc.mono (fun z hz => lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hz.1)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Icc hx H
    (show t ∈ Icc (L 3) (L x) from ⟨ht, by linarith⟩)
  exact ⟨y, hy.1, ey⟩

lemma witness {L : ℝ → ℝ} (hm : StrictMonoOn L (Ioi 2)) (hc : ContinuousOn L (Ioi 2))
    (he : ∀ x : ℝ, 2 < x → L (Real.log x + 2 - Real.log 2) = L x - 1) :
    ∃ f : ℝ → ℝ, (∀ t y, f t = y ↔ (t < L 3 ∧ y = 3) ∨ (3 ≤ y ∧ L y = t)) ∧
      ∀ k : ℕ, ∀ᶠ t in atTop, Real.exp^[k] t < f t := by
  have hex : ∀ t : ℝ, ∃ y : ℝ, (t < L 3 ∧ y = 3) ∨ (3 ≤ y ∧ L y = t) := by
    intro t
    rcases lt_or_ge t (L 3) with h | h
    · exact ⟨3, Or.inl ⟨h, rfl⟩⟩
    · obtain ⟨y, hy⟩ := ontoRay hc he t h
      exact ⟨y, Or.inr hy⟩
  choose f hf using hex
  have aux : ∀ {y : ℝ}, 3 ≤ y → y ∈ Ioi (2 : ℝ) :=
    fun {_} hy => lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hy
  refine ⟨f, ?_, ?_⟩
  · intro t y
    constructor
    · rintro rfl
      exact hf t
    · intro hy
      rcases hf t with ⟨hlt, eq⟩ | ⟨hle, eq⟩ <;>
        rcases hy with ⟨ht, ey⟩ | ⟨hy, ey⟩
      · exact eq.trans ey.symm
      · exact False.elim (hlt.not_ge (ey ▸ hm.monotoneOn (aux le_rfl) (aux hy) hy))
      · exact False.elim (ht.not_ge (eq ▸ hm.monotoneOn (aux le_rfl) (aux hle) hle))
      · exact hm.injOn (aux hle) (aux hy) (eq.trans ey.symm)
  · intro k
    filter_upwards [eventually_ge_atTop (6 : ℝ), eventually_ge_atTop (L 3),
      eventually_gt_atTop (2 * (L 6 + 2 * k))] with t ht hl hb
    obtain ⟨hy, ey⟩ := (hf t).resolve_left (fun h => hl.not_gt h.1)
    obtain ⟨hu, hv⟩ := iterateBound hm he t ht k
    by_contra! hn
    have h := hm.monotoneOn (aux hy) (aux (by linarith : (3 : ℝ) ≤ Real.exp^[k] t)) hn
    linarith

lemma oneInterval (s : Set ℝ) (hs : IsPreconnected s) :
    ∃ (a : Finset ℝ) (b : Finset (EReal × EReal)),
      s = (a : Set ℝ) ∪ ⋃ p ∈ b, {t : ℝ | p.1 < (t : EReal) ∧ (t : EReal) < p.2} := by
  classical
  let B : Set EReal := (fun x : ℝ => (x : EReal)) '' s
  let l := sInf B
  let u := sSup B
  let E : Set ℝ := s ∩ {l.toReal, u.toReal}
  have hfin : ({l.toReal, u.toReal} : Set ℝ).Finite :=
    (Set.finite_singleton _).insert _
  have hf : E.Finite := hfin.subset inter_subset_right
  refine ⟨hf.toFinset, {(l, u)}, ?_⟩
  ext t
  rw [mem_union, Finset.mem_coe, Set.Finite.mem_toFinset, mem_iUnion₂]
  constructor
  · intro ht
    have hb : (t : EReal) ∈ B := ⟨t, ht, rfl⟩
    rcases (show l ≤ (t : EReal) from sInf_le hb).eq_or_lt with h | h
    · left
      exact ⟨ht, Or.inl (by rw [h, EReal.toReal_coe])⟩
    rcases (show (t : EReal) ≤ u from le_sSup hb).eq_or_lt with g | g
    · left
      exact ⟨ht, Or.inr (by rw [← g, EReal.toReal_coe]; simp)⟩
    exact Or.inr ⟨(l, u), Finset.mem_singleton_self _, h, g⟩
  · rintro (h | ⟨p, hp, hpg⟩)
    · exact h.1
    obtain rfl := Finset.mem_singleton.mp hp
    obtain ⟨h, g⟩ : l < (t : EReal) ∧ (t : EReal) < u := hpg
    obtain ⟨_, ⟨x, hx, rfl⟩, hxt⟩ := sInf_lt_iff.mp h
    obtain ⟨_, ⟨y, hy, rfl⟩, hty⟩ := lt_sSup_iff.mp g
    exact hs.ordConnected.out hx hy
      ⟨(EReal.coe_lt_coe_iff.mp hxt).le, (EReal.coe_lt_coe_iff.mp hty).le⟩

lemma finiteIntervals (C : Set (Set ℝ)) (hc : C.Finite)
    (hp : ∀ s ∈ C, IsPreconnected s) :
    ∃ (a : Finset ℝ) (b : Finset (EReal × EReal)),
      ⋃₀ C = (a : Set ℝ) ∪ ⋃ p ∈ b, {t : ℝ | p.1 < (t : EReal) ∧ (t : EReal) < p.2} := by
  classical
  induction C, hc using Set.Finite.induction_on with
  | empty => exact ⟨∅, ∅, by simp⟩
  | @insert s C _ _ ih =>
    obtain ⟨a, b, h⟩ := oneInterval s (hp _ (mem_insert _ _))
    obtain ⟨a', b', h'⟩ := ih (fun t ht => hp _ (mem_insert_of_mem _ ht))
    refine ⟨a ∪ a', b ∪ b', ?_⟩
    rw [sUnion_insert, h', h]
    ext t
    simp only [mem_union, Finset.mem_coe, Finset.mem_union, mem_iUnion]
    grind

lemma unary {D : ∀ n : ℕ, Set (Set (Fin n → ℝ))}
    (hf : ∀ A ∈ D 1, let s := {t : ℝ | (fun _ => t) ∈ A}
      (connectedComponentIn s '' s).Finite) : IsOMinimal D := by
  intro A ha
  let s := {t : ℝ | (fun _ => t) ∈ A}
  have eq : s = ⋃₀ (connectedComponentIn s '' s) := by
    ext t
    constructor
    · intro ht
      exact ⟨_, ⟨t, ht, rfl⟩, mem_connectedComponentIn ht⟩
    · rintro ⟨_, ⟨x, _, rfl⟩, h⟩
      exact connectedComponentIn_subset _ _ h
  change ∃ (a : Finset ℝ) (b : Finset (EReal × EReal)),
    s = (a : Set ℝ) ∪ ⋃ p ∈ b, {t : ℝ | p.1 < (t : EReal) ∧ (t : EReal) < p.2}
  rw [eq]
  apply finiteIntervals _ (hf A ha)
  rintro _ ⟨x, _, rfl⟩
  exact isPreconnected_connectedComponentIn

lemma descent {b : ℝ} (hb : 2 < b) {P : ℝ → Prop}
    (base : ∀ x : ℝ, 2 < x → x < b → P x)
    (step : ∀ x : ℝ, 2 < x → P (Real.log x + 2 - Real.log 2) → P x)
    (x : ℝ) (hx : 2 < x) : P x := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((x - 2) / ((b - 2) / 2))
  replace hn := (div_lt_iff₀ (by linarith : (0 : ℝ) < (b - 2) / 2)).mp hn
  induction n generalizing x with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases h : x < b
    · exact base x hx h
    · apply step x hx
      obtain ⟨h₁, h₂⟩ := stepBounds hx
      apply ih _ h₁
      push_cast at hn
      linarith

lemma extendSeed {b : ℝ} (hb : 2 < b) (l : ℝ → ℝ)
    (he : ∀ x ∈ Ioo 2 b, l (Real.log x + 2 - Real.log 2) = l x - 1) :
    ∃ L : ℝ → ℝ, (∀ x ∈ Ioo 2 b, L x = l x) ∧
      (∀ x : ℝ, 2 < x → L (Real.log x + 2 - Real.log 2) = L x - 1) := by
  let H := fun x : ℝ => Real.log x + 2 - Real.log 2
  have base : ∀ n : ℕ, ∀ x ∈ Ioo 2 b, (n : ℝ) + l (H^[n] x) = l x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      obtain ⟨h₁, h₂⟩ := stepBounds hx.1
      have h₃ : H x ∈ Ioo 2 b := ⟨h₁, by change Real.log x + 2 - Real.log 2 < b; linarith [hx.2]⟩
      rw [iterate_succ_apply]
      push_cast
      have e : l (H x) = l x - 1 := he x hx
      linarith [ih (H x) h₃]
  have adv : ∀ x y : ℝ, (∀ᶠ n : ℕ in atTop, (n : ℝ) + l (H^[n] (H x)) = y) →
      ∀ᶠ n : ℕ in atTop, (n : ℝ) + l (H^[n] x) = y + 1 := by
    intro x y hy
    obtain ⟨m, hm⟩ := eventually_atTop.1 hy
    refine eventually_atTop.2 ⟨m + 1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [iterate_succ_apply]
      push_cast
      linarith [hm n (by omega)]
  have stable : ∀ x : ℝ, 2 < x → ∃ y : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) + l (H^[n] x) = y := by
    refine descent hb (P := fun x => ∃ y : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) + l (H^[n] x) = y) ?_ ?_
    · exact fun x hx hxb => ⟨l x, Eventually.of_forall fun n => base n x ⟨hx, hxb⟩⟩
    · rintro x _ ⟨y, hy⟩
      exact ⟨y + 1, adv x y hy⟩
  have ex : ∀ x : ℝ, ∃ y : ℝ, 2 < x → ∀ᶠ n : ℕ in atTop, (n : ℝ) + l (H^[n] x) = y := by
    intro x
    by_cases h : 2 < x
    · obtain ⟨y, hy⟩ := stable x h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun e => (h e).elim⟩
  choose L hL using ex
  refine ⟨L, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := (hL x hx.1).exists
    exact hn.symm.trans (base n x hx)
  · intro x hx
    have hh := adv x _ (hL (H x) (stepBounds hx).1)
    obtain ⟨n, hn, hn'⟩ := ((hL x hx).and hh).exists
    change L (H x) = L x - 1
    linarith

lemma extendAnalytic {b : ℝ} (hb : 2 < b) (l : ℝ → ℝ)
    (ha : ∀ x ∈ Ioo 2 b, AnalyticAt ℝ l x ∧ 0 < deriv l x)
    (he : ∀ x ∈ Ioo 2 b, l (Real.log x + 2 - Real.log 2) = l x - 1) :
    ∃ L : ℝ → ℝ, (∀ x : ℝ, 2 < x → AnalyticAt ℝ L x ∧ 0 < deriv L x) ∧
      (∀ x : ℝ, 2 < x → L (Real.log x + 2 - Real.log 2) = L x - 1) := by
  obtain ⟨L, hL, hE⟩ := extendSeed hb l he
  refine ⟨L, ?_, hE⟩
  refine descent hb (P := fun x => AnalyticAt ℝ L x ∧ 0 < deriv L x) ?_ ?_
  · intro x hx hxb
    have h : x ∈ Ioo 2 b := ⟨hx, hxb⟩
    have eq : l =ᶠ[𝓝 x] L := (isOpen_Ioo.eventually_mem h).mono (fun y hy => (hL y hy).symm)
    obtain ⟨a, d⟩ := ha x h
    exact ⟨a.congr eq, by rw [← eq.deriv_eq]; exact d⟩
  · intro x hx ih
    let H := fun z : ℝ => Real.log z + 2 - Real.log 2
    have hx' : 0 < x := by linarith
    have a : AnalyticAt ℝ H x :=
      ((analyticAt_id.log (show 0 < id x from hx')).add analyticAt_const).sub analyticAt_const
    have d : HasDerivAt H x⁻¹ x :=
      ((Real.hasDerivAt_log hx'.ne').add_const 2).sub_const (Real.log 2)
    have eq : (fun z => L (H z) + 1) =ᶠ[𝓝 x] L := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      change L (Real.log z + 2 - Real.log 2) + 1 = L z
      exact (sub_eq_iff_eq_add.mp (hE z hz).symm).symm
    have a' : AnalyticAt ℝ L (H x) := ih.1
    have d' := ((a'.differentiableAt.hasDerivAt.comp x d).add_const 1).congr_of_eventuallyEq
      eq.symm
    have ac : AnalyticAt ℝ (fun z => L (H z) + 1) x := (a'.comp a).add analyticAt_const
    refine ⟨ac.congr eq, ?_⟩
    rw [d'.deriv]
    exact mul_pos ih.2 (inv_pos.mpr hx')

lemma localLog {K : ℝ → ℝ} (ha : AnalyticAt ℝ K 0) (h0 : K 0 = 0)
    (hd : HasDerivAt K 1 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℝ), K (Real.log (1 + z / 2)) = K z / 2) :
    ∃ L : ℝ → ℝ, (∀ x : ℝ, 2 < x → AnalyticAt ℝ L x ∧ 0 < deriv L x) ∧
      (∀ x : ℝ, 2 < x → L (Real.log x + 2 - Real.log 2) = L x - 1) := by
  have hp : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < deriv K z :=
    ha.deriv.continuousAt.eventually (Ioi_mem_nhds (by rw [hd.deriv]; norm_num : 0 < deriv K 0))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (hp.and he))
  have good : ∀ z ∈ Ioo (-r) r, AnalyticAt ℝ K z ∧ 0 < deriv K z ∧
      K (Real.log (1 + z / 2)) = K z / 2 := by
    intro z hz
    apply hr'
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hz
  have hm : StrictMonoOn K (Ioo (-r) r) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun z hz => (good z hz).1.continuousAt.continuousWithinAt)
      (fun z hz => (good z (interior_subset hz)).2.1)
  have pos : ∀ x ∈ Ioo 2 (2 + r), 0 < K (x - 2) := by
    intro x hx
    obtain ⟨hx, hx'⟩ := hx
    rw [← h0]
    exact hm ⟨by linarith, hr⟩ ⟨by linarith, by linarith⟩ (by linarith)
  let l := fun x : ℝ => Real.log (K (x - 2)) / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : ∀ x ∈ Ioo 2 (2 + r), x - 2 ∈ Ioo (-r) r := by
    rintro x ⟨hx, hx'⟩
    exact ⟨by linarith, by linarith⟩
  refine extendAnalytic (show (2 : ℝ) < 2 + r by linarith) l ?_ ?_
  · intro x hx
    obtain ⟨a, d, _⟩ := good _ (hh x hx)
    have h := pos x hx
    have a' : AnalyticAt ℝ (fun z : ℝ => K (z - 2)) x :=
      a.comp (f := fun z => z - 2) (x := x) (analyticAt_id.sub analyticAt_const)
    have d' : HasDerivAt (fun z : ℝ => K (z - 2)) (deriv K (x - 2) * 1) x :=
      a.differentiableAt.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const 2)
    have dl := (d'.log h.ne').div_const (Real.log 2)
    refine ⟨(a'.log h).div_const, ?_⟩
    dsimp [l]
    rw [dl.deriv]
    exact div_pos (div_pos (mul_pos d one_pos) h) h2
  · intro x hx
    have e := (good _ (hh x hx)).2.2
    have h : 0 < x := by linarith [hx.1]
    have eq : Real.log x + 2 - Real.log 2 - 2 = Real.log (1 + (x - 2) / 2) := by
      rw [show 1 + (x - 2) / 2 = x / 2 by ring, Real.log_div h.ne' (by norm_num)]
      ring
    dsimp [l]
    rw [eq, e, Real.log_div (pos x hx).ne' (by norm_num), sub_div, div_self h2.ne']

lemma logBounds :
    ∀ z ∈ Metric.ball (0 : ℂ) (1 / 4),
      DifferentiableAt ℂ (fun z => Complex.log (1 + z / 2)) z ∧
      ‖Complex.log (1 + z / 2)‖ ≤ 3 / 5 * ‖z‖ ∧
      ‖2 * Complex.log (1 + z / 2) - z‖ ≤ 1 * ‖z‖ ^ 2 := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have e : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div]; norm_num
  have hz' : ‖z / 2‖ < 1 := by linarith
  have sl : 1 + z / 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re]
    left
    linarith [(abs_le.mp (Complex.abs_re_le_norm (z / 2))).1]
  have hd : HasDerivAt (fun x : ℂ => 1 + x / 2) (1 / 2) z :=
    ((hasDerivAt_id' z).div_const 2).const_add 1
  have b : ‖z / 2‖ ^ 2 * (1 - ‖z / 2‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 / 4 := by
    have hi : (1 - ‖z / 2‖)⁻¹ ≤ 2 :=
      (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖z / 2‖)).mpr (by linarith)
    have hb := mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z / 2‖)
    rw [e] at hb ⊢
    linarith
  refine ⟨(hd.clog sl).differentiableAt, ?_, ?_⟩
  · have h := (Complex.norm_log_one_add_le hz').trans (add_le_add b (le_refl _))
    nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_right hz.le (norm_nonneg z)]
  · have h := (Complex.norm_log_one_add_sub_self_le hz').trans b
    rw [show 2 * Complex.log (1 + z / 2) - z = 2 * (Complex.log (1 + z / 2) - z / 2) by ring,
      norm_mul]
    norm_num
    linarith [sq_nonneg ‖z‖]

lemma iterateGerm {F : ℂ → ℂ} {r : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) r, DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ 3 / 5 * ‖z‖)
    (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) (n : ℕ) :
    F^[n] z ∈ Metric.ball (0 : ℂ) r ∧ ‖F^[n] z‖ ≤ (3 / 5 : ℝ) ^ n * ‖z‖ ∧
    DifferentiableAt ℂ F^[n] z := by
  induction n with
  | zero => simpa using And.intro hz (And.intro (le_refl ‖z‖) (differentiableAt_id (𝕜 := ℂ) (x := z)))
  | succ n ih =>
    obtain ⟨hin, he, hd⟩ := ih
    obtain ⟨ha, hle⟩ := hb _ hin
    rw [iterate_succ']
    refine ⟨?_, ?_, ha.comp z hd⟩
    · rw [Metric.mem_ball, dist_zero_right] at hin ⊢
      simp only [comp_apply]
      linarith [norm_nonneg (F^[n] z)]
    · rw [comp_apply, pow_succ']
      exact hle.trans (by rw [mul_assoc]; gcongr)

lemma majorant {F : ℂ → ℂ} {M r : ℝ} (hm : 0 < M)
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) r,
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ 3 / 5 * ‖z‖ ∧ ‖2 * F z - z‖ ≤ M * ‖z‖ ^ 2)
    (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
    dist (2 ^ (n + 1) * F^[n+1] z) (2 ^ n * F^[n] z) ≤
      (2 * (3 / 5) ^ 2 : ℝ) ^ n * (M * r ^ 2) := by
  obtain ⟨h, h', _⟩ := iterateGerm (F := F) (r := r)
    (fun u hu => ⟨(hb u hu).1, (hb u hu).2.1⟩) z hz n
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hle := h'.trans (mul_le_mul_of_nonneg_left hz.le (by positivity))
  rw [dist_eq_norm, iterate_succ_apply', pow_succ, mul_assoc, ← mul_sub, norm_mul, norm_pow]
  calc
    _ ≤ (2 : ℝ)^n * (M * ((3 / 5)^n * r) ^ 2) := by
      have hq := (hb _ h).2.2
      norm_num
      exact hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) hm.le)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul, mul_pow]; ring

lemma scaledDeriv {F : ℂ → ℂ} (hz : F 0 = 0) (hd : HasDerivAt F (1 / 2) 0)
    (n : ℕ) : HasDerivAt (fun z => (2 : ℂ)^n * F^[n] z) 1 0 := by
  have h : ∀ k : ℕ, HasDerivAt F^[k] ((1 / 2 : ℂ)^k) 0 := by
    intro k
    induction k with
    | zero => simpa using hasDerivAt_id (0 : ℂ)
    | succ k ih =>
      rw [iterate_succ, pow_succ]
      have d : HasDerivAt F^[k] ((1 / 2 : ℂ)^k) (F 0) := by rw [hz]; exact ih
      exact d.comp 0 hd
  have h' := (h n).const_mul ((2 : ℂ)^n)
  rwa [← mul_pow, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_pow] at h'

lemma localLinear {F : ℂ → ℂ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) (1/4),
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ 3 / 5 * ‖z‖ ∧ ‖2 * F z - z‖ ≤ 1 * ‖z‖ ^ 2)
    (hz : F 0 = 0) (hd : HasDerivAt F (1 / 2) 0) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ K 0 = 0 ∧ HasDerivAt K 1 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), K (F z) = K z / 2 := by
  let M := (1 : ℝ)
  let r := (1 / 4 : ℝ)
  have hm : 0 < M := by norm_num [M]
  have hr : 0 < r := by norm_num [r]
  let U := Metric.ball (0 : ℂ) r
  let S : ℕ → ℂ → ℂ := fun n z => 2^n * F^[n] z
  have h0 : (0 : ℂ) ∈ U := Metric.mem_ball_self hr
  have hi := iterateGerm (F := F) (r := r) (fun u hu => ⟨(hb u hu).1, (hb u hu).2.1⟩)
  have hs : ∀ n, DifferentiableOn ℂ (S n) U := by
    intro n z h
    exact ((hi z h n).2.2.const_mul _).differentiableWithinAt
  have hsum := (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 2 * (3 / 5)^2 by norm_num)
    (by norm_num)).mul_right (M * r ^ 2)
  let V := fun n : ℕ => fun z => S (n+1) z - S n z
  let K := fun z => (∑' n, V n z) + S 0 z
  have hk : TendstoUniformlyOn S K atTop U := by
    have hu := tendstoUniformlyOn_tsum_nat (f := V) (s := U) hsum
      (fun n z hz => by rw [show V n z = S (n+1) z - S n z by rfl, ← dist_eq_norm]
                        exact majorant hm hb n z hz)
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn z hz
    have e : ∑ i ∈ Finset.range n, V i z = S n z - S 0 z :=
      Finset.sum_range_sub (fun i => S i z) n
    have h := hn z hz
    rw [e, dist_eq_norm] at h
    rw [dist_eq_norm]
    dsimp only [K]
    convert h using 2 <;> abel
  have hl := hk.tendstoLocallyUniformlyOn
  have op : IsOpen U := Metric.isOpen_ball
  have diff : DifferentiableOn ℂ K U := hl.differentiableOn (Eventually.of_forall hs) op
  have a := diff.analyticAt (op.mem_nhds h0)
  have der : deriv K 0 = 1 := by
    have hlim := (hl.deriv (Eventually.of_forall hs) op).tendsto_at h0
    apply tendsto_nhds_unique hlim
    change Tendsto (fun n : ℕ => deriv (S n) 0) atTop (𝓝 1)
    rw [show (fun n : ℕ => deriv (S n) 0) = fun _ => 1 from funext fun n => (scaledDeriv hz hd n).deriv]
    exact
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
  have eq : ∀ z ∈ U, K (F z) = K z / 2 := by
    intro z h
    have h' : F z ∈ U := (hi z h 1).1
    have eqn : (fun n : ℕ => S n (F z)) = fun n : ℕ => S (n+1) z / 2 := by
      funext n
      simp only [S, iterate_succ_apply, pow_succ]
      ring
    apply tendsto_nhds_unique (hk.tendsto_at h')
    rw [eqn]
    exact ((hk.tendsto_at h).comp (tendsto_add_atTop_nat 1)).div_const 2
  have e := eq 0 h0
  rw [hz] at e
  have zK : K 0 = 0 := by linear_combination 2 * e
  exact ⟨K, a, zK, der ▸ a.differentiableAt.hasDerivAt, (op.eventually_mem h0).mono eq⟩

lemma seedExists :
    ∃ K : ℝ → ℝ, AnalyticAt ℝ K 0 ∧ K 0 = 0 ∧ HasDerivAt K 1 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℝ), K (Real.log (1 + z / 2)) = K z / 2 := by
  let F : ℂ → ℂ := fun z => Complex.log (1 + z / 2)
  have sl : (1 + (0 : ℂ) / 2) ∈ Complex.slitPlane := by simp
  have d : HasDerivAt F (1 / 2) 0 := by
    have p := ((hasDerivAt_id' (0 : ℂ)).div_const 2).const_add 1
    have e := (Complex.hasDerivAt_log sl).comp (0 : ℂ) p
    simpa [F, Function.comp_def] using e
  obtain ⟨K, ha, hz, hd, he⟩ := localLinear (F := F) logBounds (by simp [F]) d
  let k : ℝ → ℝ := fun z => (K z).re
  have ak : AnalyticAt ℝ k 0 := by
    apply AnalyticAt.re_ofReal (f := K)
    simpa using ha
  have hd' : HasDerivAt K 1 ((0 : ℝ) : ℂ) := by simpa using hd
  have dk : HasDerivAt k 1 0 := by simpa [k] using hd'.real_of_complex
  refine ⟨k, ak, by simp [k, hz], dk, ?_⟩
  have t : Tendsto (fun z : ℝ => (z : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ))
  filter_upwards [t.eventually he, Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with z h h'
  have hp : 0 < 1 + z / 2 := by linarith [show (-1 : ℝ) < z from h']
  have e : ((Real.log (1 + z / 2) : ℝ) : ℂ) = F z := by
    rw [Complex.ofReal_log hp.le]
    push_cast
    rfl
  dsimp [k]
  rw [e, h]
  simp [div_eq_mul_inv]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_o_minimal.main := by
  intro hi hu hq
  obtain ⟨K, hk, hz, hd, eq⟩ := seedExists
  obtain ⟨L, ha, he⟩ := localLog hk hz hd eq
  let A : ℝ → ℝ := fun t => L (3 + t ^ 2)
  have hA : AnalyticOnNhd ℝ A univ := by
    intro t _
    have a : AnalyticAt ℝ (fun z : ℝ => 3 + z ^ 2) t :=
      analyticAt_const.add (analyticAt_id.pow 2)
    exact (ha (3 + t ^ 2) (by linarith [sq_nonneg t])).1.comp_of_eq a rfl
  obtain ⟨D, h, hG, hC⟩ := hq A hA (hu A hA (hi L ha he))
  have hc : ContinuousOn L (Ioi 2) :=
    fun x hx => (ha x hx).1.continuousAt.continuousWithinAt
  have hm : StrictMonoOn L (Ioi 2) :=
    strictMonoOn_of_deriv_pos (convex_Ioi _) hc (fun x hx => (ha x (interior_subset hx)).2)
  obtain ⟨f, hf, hdom⟩ := witness hm hc he
  exact ⟨D, f, h, unary hC, inverseGraph h hG hf, hdom⟩

end OMA.R_wp_o_minimal_R1
