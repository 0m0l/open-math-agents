import OMAStatements.S_mo_312375
import Mathlib

-- Credit: @seionwon

namespace OMA.P_mo_312375
open Filter OMA.S_mo_312375
noncomputable section

variable {S : Type*} [Fintype S]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype S] [IsStrictOrderedRing K] in
private lemma extend_mono {f g : S → K} (h : ∀ x, f x ≤ g x) (p : Option S) :
    extend f p ≤ extend g p := by cases p <;> simp [extend, h]

omit [Fintype S] in
private lemma mean_mono (t : S → Bool → Option S) {f g : S → K} (h : ∀ x, f x ≤ g x) (x : S) :
    mean t f x ≤ mean t g x :=
  div_le_div_of_nonneg_right (add_le_add (extend_mono h _) (extend_mono h _)) (by norm_num)

omit [Fintype S] [LinearOrder K] [IsStrictOrderedRing K] in
private lemma extend_sub (f g : S → K) (p : Option S) :
    extend (fun s => f s - g s) p = extend f p - extend g p := by cases p <;> simp [extend]

omit [Fintype S] in
private lemma mean_sub (t : S → Bool → Option S) (f g : S → K) (s : S) :
    mean t (fun x => f x - g x) s = mean t f s - mean t g s := by
  simp only [mean, extend_sub]
  ring

/-- A positive subsolution cannot attain its maximum: among the maximizers
take the crossing furthest to the right. Its right choice is strictly worse. -/
private lemma max_principle (t : S → Bool → Option S) (height : S → ℝ)
    (up : ∀ s u, t s true = some u → height s < height u)
    (f : S → K) (hf : ∀ s, f s ≤ mean t f s) (startState : S) : f startState ≤ 0 := by
  classical
  by_contra! hpos
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image f ⟨startState, Finset.mem_univ _⟩
  have maxf (u) : f u ≤ f a := ha u (Finset.mem_univ _)
  have pos : 0 < f a := hpos.trans_le (maxf _)
  let peak := Finset.univ.filter fun u => f u = f a
  have hmem : a ∈ peak := by simp [peak]
  obtain ⟨b,hb,ht⟩ := peak.exists_max_image height ⟨a,hmem⟩
  have beq : f b = f a := (Finset.mem_filter.mp hb).2
  have bound (p : Option S) : extend f p ≤ f a := by
    cases p with
    | none => exact pos.le
    | some v => exact maxf v
  have strict : extend f (t b true) < f a := by
    cases h : t b true with
    | none => exact pos
    | some u =>
      apply lt_of_le_of_ne (maxf u)
      intro heq
      have hu : u ∈ peak := by simp [peak,heq]
      exact (not_lt_of_ge (ht u hu)) (up b u h)
  have h := hf b
  unfold mean at h
  rw [beq] at h
  linarith [bound (t b false)]

private lemma rising_table {n : ℕ} (a : Lines n) (s u : Inc n)
    (h : table a s true = some u) : abscissa a s < abscissa a u := by
  classical
  simp only [table] at h
  split at h
  next hs =>
    obtain rfl := Option.some.inj h
    exact (Finset.mem_filter.mp ((Finset.exists_min_image _ _ hs).choose_spec.1)).2.2
  next => contradiction

private lemma rising_avoid {n : ℕ} (a : Lines n) (v s u : Inc n)
    (h : avoid (table a) v s true = some u) : abscissa a s < abscissa a u := by
  unfold avoid at h
  cases he : table a s true with
  | none => simp [he] at h
  | some w =>
    rw [he] at h
    simp only [Option.bind_some] at h
    split at h
    · contradiction
    · obtain rfl := Option.some.inj h
      exact rising_table a s w he

private lemma mean_cast {n : ℕ} (t : Table n) (f : Inc n → ℚ) (s : Inc n) :
    ((mean t f s : ℚ) : ℝ) = mean t (fun x => (f x : ℝ)) s := by
  cases h : t s false <;> cases j : t s true <;> simp [mean,h,j,extend]

omit [Fintype S] [LinearOrder K] [IsStrictOrderedRing K] in
private lemma mean_zero (t : S → Bool → Option S) (s : S) :
    mean t (fun _ => (0 : K)) s = 0 := by
  cases h : t s false <;> cases j : t s true <;> simp [mean,h,j,extend]

private lemma extend_sum {n : ℕ} (p : Option (Inc n)) (f : Inc n → ℚ) :
    (∑ j, extend (fun u => if u = j then (1:ℚ) else 0) p * f j) = extend f p := by
  classical
  cases p with
  | none => simp [extend]
  | some v => simp [extend, ite_mul]

private lemma transitions_apply {n : ℕ} (t : Table n) (f : Inc n → ℚ) (s : Inc n) :
    (transitions t).mulVec f s = mean t f s := by
  classical
  unfold Matrix.mulVec dotProduct transitions mean
  simp_rw [show ∀ a b c : ℚ, (a+b)/2*c = (a*c+b*c)/2 by intros; ring]
  rw [← Finset.sum_div, Finset.sum_add_distrib, extend_sum, extend_sum]

private lemma system_apply {n : ℕ} (t : Table n) (f : Inc n → ℚ) (s : Inc n) :
    (1 - transitions t).mulVec f s = f s - mean t f s := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, transitions_apply]

private lemma system_unit {n : ℕ} (t : Table n) (height : Inc n → ℝ)
    (up : ∀ s u, t s true = some u → height s < height u) : IsUnit (1 - transitions t) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g h
  have leq (f g : Inc n → ℚ) (h : (1-transitions t).mulVec f = (1-transitions t).mulVec g)
      (s : Inc n) : f s ≤ g s := by
    have cmp : ∀ j, f j - g j ≤ mean t (fun x => f x-g x) j := by
      intro j
      have e := congrFun h j
      simp only [system_apply] at e
      rw [mean_sub]
      linarith
    exact sub_nonpos.mp (max_principle t height up _ cmp s)
  exact funext fun s => le_antisymm (leq f g h s) (leq g f h.symm s)

private lemma solve_eq {n : ℕ} (t : Table n) (height : Inc n → ℝ)
    (up : ∀ s u, t s true = some u → height s < height u)
    (r : Inc n → ℚ) (s : Inc n) : solve t r s = r s + mean t (solve t r) s := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (system_unit t height up)
  have eqn : (1-transitions t).mulVec (solve t r) = r := by
    rw [solve, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
  have he := congrFun eqn s
  rw [system_apply] at he
  linarith

private lemma solve_eq_real {n : ℕ} (t : Table n) (height : Inc n → ℝ)
    (up : ∀ s u, t s true = some u → height s < height u)
    (r : Inc n → ℚ) (s : Inc n) :
    (solve t r s : ℝ) = (r s : ℝ) + mean t (fun x => (solve t r x : ℝ)) s := by
  rw [← mean_cast, ← Rat.cast_add, ← solve_eq t height up]

private lemma fixed_compare (t : S → Bool → Option S) (height : S → ℝ)
    (up : ∀ s u, t s true = some u → height s < height u)
    (f g : S → K) (h : ∀ x, f x - mean t f x ≤ g x - mean t g x) (s : S) :
    f s ≤ g s := by
  apply sub_nonpos.mp
  apply max_principle t height up (fun x => f x - g x) _ s
  intro j
  rw [mean_sub]
  linarith [h j]

private lemma rational_nonneg {n : ℕ} (t : Table n) (height : Inc n → ℝ)
    (up : ∀ s u, t s true = some u → height s < height u)
    (r : Inc n → ℚ) (hr : ∀ s, 0 ≤ r s) (s : Inc n) : 0 ≤ solve t r s := by
  apply fixed_compare t height up (fun _ => 0) (solve t r) _ s
  intro j
  rw [mean_zero]
  linarith [solve_eq t height up r j, hr j]

private lemma iter_nonneg {n} (t : Table n) (r : Inc n → ℚ) (hr : ∀ j, 0 ≤ r j) :
    ∀ k s, 0 ≤ iterate t r k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    have hm := mean_mono (K := ℝ) t (f := fun _ => 0) ih s
    rw [mean_zero] at hm
    exact add_nonneg (by exact_mod_cast hr s) hm

private lemma iter_mono {n} (t : Table n) (r : Inc n → ℚ) (hr : ∀ j, 0 ≤ r j)
    (s : Inc n) : Monotone (fun k => iterate t r k s) := by
  apply monotone_nat_of_le_succ
  suffices ∀ k j, iterate t r k j ≤ iterate t r (k+1) j from fun k => this k s
  intro k
  induction k with
  | zero => exact iter_nonneg t r hr 1
  | succ k ih => exact fun j => add_le_add le_rfl (mean_mono t ih j)

private lemma extend_lim {n} (fs : ℕ → Inc n → ℝ) (g : Inc n → ℝ)
    (h : ∀ j, Tendsto (fun k => fs k j) atTop (nhds (g j))) (p : Option (Inc n)) :
    Tendsto (fun k => extend (fs k) p) atTop (nhds (extend g p)) := by
  cases p with
  | none => exact tendsto_const_nhds
  | some s => exact h s

private lemma iter_limit {n} (t : Table n) (height : Inc n → ℝ)
    (up : ∀ s u, t s true = some u → height s < height u)
    (r : Inc n → ℚ) (hr : ∀ j, 0 ≤ r j) (s : Inc n) :
    Tendsto (fun k => iterate t r k s) atTop (nhds (solve t r s : ℝ)) := by
  let z := fun j => (solve t r j : ℝ)
  have hz (j) : z j = (r j:ℝ) + mean t z j := solve_eq_real t height up r j
  have bounded : ∀ k j, iterate t r k j ≤ z j := by
    intro k
    induction k with
    | zero =>
      intro j
      change (0 : ℝ) ≤ (solve t r j : ℝ)
      exact_mod_cast rational_nonneg t height up r hr j
    | succ k ih =>
      intro j
      calc iterate t r (k+1) j ≤ (r j:ℝ) + mean t z j := add_le_add le_rfl (mean_mono t ih j)
        _ = z j := (hz j).symm
  let g := fun j => ⨆ k, iterate t r k j
  have converges (j) : Tendsto (fun k => iterate t r k j) atTop (nhds (g j)) :=
    tendsto_atTop_ciSup (iter_mono t r hr j) ⟨z j,by rintro _ ⟨k,rfl⟩; exact bounded k j⟩
  have balance (j) : g j = (r j : ℝ) + mean t g j := by
    have m := ((extend_lim _ _ converges (t j false)).add
      (extend_lim _ _ converges (t j true))).div_const (2:ℝ)
    have p : Tendsto (fun k => iterate t r (k+1) j) atTop
        (nhds ((r j:ℝ) + mean t g j)) := tendsto_const_nhds.add m
    exact tendsto_nhds_unique ((converges j).comp (tendsto_add_atTop_nat 1)) p
  have h₁ : g s ≤ z s := fixed_compare t height up g z (fun j => by linarith [balance j, hz j]) s
  have h₂ : z s ≤ g s := fixed_compare t height up z g (fun j => by linarith [balance j, hz j]) s
  change Tendsto _ _ (nhds (z s))
  rw [← le_antisymm h₁ h₂]
  exact converges s

private lemma start_cast {n} (v : Inc n) (f : Inc n → ℚ) :
    ((start v f : ℚ) : ℝ) = start v (fun x => (f x : ℝ)) := by
  simp [start]

private lemma start_lim {n} (t : Table n) (height : Inc n → ℝ)
    (up : ∀ s u, t s true = some u → height s < height u)
    (r : Inc n → ℚ) (hr : ∀ j, 0 ≤ r j) (v : Inc n) :
    Tendsto (fun k => start v (iterate t r k)) atTop (nhds ((start v (solve t r) : ℚ) : ℝ)) := by
  rw [start_cast]
  exact ((iter_limit t height up r hr v).add (iter_limit t height up r hr (flip v))).div_const _

private lemma hit_nonneg {n} (t : Table n) (v j : Inc n) : 0 ≤ hitReward t v j := by
  calc 0 = mean t (fun _ => (0:ℚ)) j := (mean_zero _ _).symm
    _ ≤ _ := mean_mono t (fun k => by split <;> norm_num) j

private lemma start_sup {n} (t : Table n) (height : Inc n → ℝ)
    (up : ∀ s u, t s true = some u → height s < height u)
    (r : Inc n → ℚ) (hr : ∀ j, 0 ≤ r j) (v : Inc n) :
    (⨆ k, start v (iterate t r k)) = ((start v (solve t r) : ℚ) : ℝ) := by
  have hm : Monotone (fun k => start v (iterate t r k)) := by
    intro x y h
    exact div_le_div_of_nonneg_right (add_le_add (iter_mono _ _ hr _ h) (iter_mono _ _ hr _ h)) (by norm_num)
  have lim := start_lim t height up r hr v
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hm (by
    refine ⟨((start v (solve t r) : ℚ) : ℝ),?_⟩
    rintro _ ⟨k,rfl⟩
    exact ge_of_tendsto lim (eventually_atTop.2 ⟨k,fun j hj => hm hj⟩))) lim

private lemma simple_family (n : ℕ) : ∃ a : Lines n, Simple a := by
  let a : Lines n := ⟨fun i => (i.val : ℝ), fun i => (i.val : ℝ)^2⟩
  have inj (i j : Fin n) (e : (i.val : ℝ) = (j.val : ℝ)) : i = j :=
    Fin.ext (by exact_mod_cast e)
  have form (s : Inc n) : abscissa a s = -((s.1.1.val : ℝ) + s.1.2.val) := by
    have ne : (s.1.1.val : ℝ) ≠ s.1.2.val := fun e => s.2 (inj _ _ e)
    change ((s.1.2.val : ℝ)^2 - (s.1.1.val : ℝ)^2)/_ = _
    apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
    ring
  refine ⟨a,fun _ _ h => inj _ _ h,?_⟩
  intro s t h e
  rw [form, form, h] at e
  apply Subtype.ext
  apply Prod.ext h
  apply inj
  linarith

private lemma possible_of {n} (a : Lines n) (ha : Simple a) : table a ∈ possible n := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,rfl⟩

private lemma realize {n} (t : Table n) (ht : t ∈ possible n) : ∃ a : Lines n, Simple a ∧ table a = t := by
  classical
  exact (Finset.mem_filter.mp ht).2

private lemma winners_exist (n : ℕ) (hn : 2 ≤ n) :
    (returnWinners n).Nonempty ∧ (escapeWinners n).Nonempty := by
  classical
  obtain ⟨a,ha⟩ := simple_family n
  have pool : (possible n).Nonempty := ⟨_,possible_of a ha⟩
  let s₀ : Inc n := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by intro e; have := congrArg Fin.val e; simp at this⟩
  have live : (Finset.univ : Finset (Inc n)).Nonempty := ⟨s₀,Finset.mem_univ _⟩
  constructor
  · let pairs := possible n ×ˢ (Finset.univ : Finset (Inc n))
    obtain ⟨p,hp,hm⟩ := pairs.exists_max_image (fun x => returnQ x.1 x.2)
        (show pairs.Nonempty from ⟨(table a,s₀),Finset.mem_product.mpr ⟨possible_of a ha,Finset.mem_univ _⟩⟩)
    refine ⟨p,Finset.mem_filter.mpr ⟨hp,?_⟩⟩
    intro t ht v
    exact hm (t,v) (Finset.mem_product.mpr ⟨ht,Finset.mem_univ _⟩)
  · let pick (t : Table n) := (Finset.univ.exists_max_image (exitQ t) live).choose
    have top (t : Table n) (s : Inc n) : exitQ t s ≤ exitQ t (pick t) :=
      (Finset.univ.exists_max_image (exitQ t) live).choose_spec.2 s (Finset.mem_univ _)
    obtain ⟨t,ht,hbest⟩ := (possible n).exists_min_image (fun u => exitQ u (pick u)) pool
    refine ⟨t,Finset.mem_filter.mpr ⟨ht,?_⟩⟩
    intro u hu v
    exact ⟨pick u,(top t v).trans (hbest u hu)⟩

private lemma exit_sup {n} (a : Lines n) (v : Inc n) :
    (⨆ k, exitAt a v k) = (exitQ (table a) v : ℝ) :=
  start_sup (table a) (abscissa a) (rising_table a) (fun _ => 1) (by intro; norm_num) v

private lemma return_sup {n} (a : Lines n) (v : Inc n) :
    (⨆ k, returnAt a v k) = (returnQ (table a) v : ℝ) :=
  start_sup (avoid (table a) v) (abscissa a) (rising_avoid a v) _ (hit_nonneg _ v) v

theorem classification : ∀ (n : ℕ), 2 ≤ n →
    (returnWinners n).Nonempty ∧ (escapeWinners n).Nonempty ∧
    ∀ a : Lines n, Simple a →
    (∀ v : Inc n,
      Tendsto (exitAt a v) atTop (nhds (exitQ (table a) v : ℝ)) ∧
      Tendsto (returnAt a v) atTop (nhds (returnQ (table a) v : ℝ))) ∧
    (∀ v : Inc n, (table a, v) ∈ returnWinners n ↔
      ∀ b : Lines n, Simple b → ∀ w : Inc n,
        (⨆ k, returnAt b w k) ≤ ⨆ k, returnAt a v k) ∧
    (table a ∈ escapeWinners n ↔
      ∀ b : Lines n, Simple b → ∀ v : Inc n, ∃ w : Inc n,
        (⨆ k, exitAt a v k) ≤ ⨆ k, exitAt b w k) := by
  classical
  intro n hn
  obtain ⟨hret,hex⟩ := winners_exist n hn
  refine ⟨hret,hex,?_⟩
  intro a ha
  refine ⟨?_,?_,?_⟩
  · intro v
    exact ⟨start_lim (table a) (abscissa a) (rising_table a) (fun _ => 1) (by intro; norm_num) v,
      start_lim (avoid (table a) v) (abscissa a) (rising_avoid a v) _ (hit_nonneg _ v) v⟩
  · intro v
    constructor
    · intro hx b hb w
      have c := (Finset.mem_filter.mp hx).2 (table b) (possible_of b hb) w
      rw [return_sup,return_sup]
      exact_mod_cast c
    · intro hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨possible_of a ha,Finset.mem_univ _⟩,?_⟩
      intro t ht w
      obtain ⟨b,hb,rfl⟩ := realize t ht
      have c := hx b hb w
      rw [return_sup,return_sup] at c
      exact_mod_cast c
  · constructor
    · intro hx b hb v
      obtain ⟨w,c⟩ := (Finset.mem_filter.mp hx).2 (table b) (possible_of b hb) v
      refine ⟨w,?_⟩
      rw [exit_sup,exit_sup]
      exact_mod_cast c
    · intro hx
      refine Finset.mem_filter.mpr ⟨possible_of a ha,?_⟩
      intro t ht v
      obtain ⟨b,hb,rfl⟩ := realize t ht
      obtain ⟨w,c⟩ := hx b hb v
      refine ⟨w,?_⟩
      rw [exit_sup,exit_sup] at c
      exact_mod_cast c
end
end OMA.P_mo_312375

theorem OMA.solution : type_of% @OMA.S_mo_312375.main :=
  OMA.P_mo_312375.classification
