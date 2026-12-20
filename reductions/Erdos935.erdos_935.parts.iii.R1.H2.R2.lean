import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1

-- Reduction Erdos935.erdos_935.parts.iii.R1.H2.R2 of step Erdos935.erdos_935.parts.iii.R1.H2
-- Credit: @NotAnonymous33
-- Parent reduction by @Oceanswave.
namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2

open Filter
open scoped Classical

/- Write t=n+1 as b*z^2 and t^2-1 as d*y^2 with b,d squarefree.
The first two hypotheses are classical theorems, not used as axioms.
References to Cohn and to Bennett and Walsh are Theorems 1.1 and 1.2 in
M. A. Bennett and G. Walsh, The Diophantine equation b²X⁴ - dY² = 1.
The last two hypotheses ask for bounds on the discriminants and labels
of the indicated first solutions. No bound on the height of a Pell
solution is required in either of them. -/

/-- Cohn's theorem on square coordinates, stated via the first positive
solution and its square in the Pell group. -/
def H1 : Prop :=
  ∀ d t y : ℕ, 1 < d → Squarefree d → 0 < y → t^2 = 1 + d*y^2 → IsSquare t →
    ∃ u v : ℕ, 0 < v ∧ u^2 = 1 + d*v^2 ∧
      (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a) ∧
      ((t = u ∧ y = v) ∨ (t+1 = 2*u^2 ∧ y = 2*u*v))

/-- Bennett-Walsh. The index of the solution must be the first index
at which b divides the first coordinate. -/
def H2 : Prop :=
  ∀ b d t z y : ℕ, 1 < b → Squarefree b → 1 < d → Squarefree d →
    0 < z → 0 < y → t = b*z^2 → t^2 = 1 + d*y^2 →
    ∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → b ∣ a → t ≤ a

/-- Square centers. Test only the fundamental solution, using v even
when the square coordinate arises on doubling. -/
def H3 : Prop :=
  ∀ L : ℕ, ∃ C : ℕ, ∀ d u v : ℕ, 1 < d → Squarefree d →
    0 < v → u^2 = 1 + d*v^2 →
    (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a) →
    (IsSquare u ∨ IsSquare (2*u^2-1)) →
    (∀ p : ℕ, p.Prime → p ∣ d → L < p → p ∣ v) → d ≤ C

/-- Nonsquare centers. Bound the labels of exceptional first hits.
For each b and d there is at most one first coordinate to inspect. -/
def H4 : Prop :=
  ∀ L : ℕ, ∃ C : ℕ, ∀ b d t z y : ℕ, 1 < b → Squarefree b → 1 < d → Squarefree d →
    0 < z → 0 < y → t = b*z^2 → t^2 = 1 + d*y^2 →
    (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → b ∣ a → t ≤ a) →
    (∀ p : ℕ, p.Prime → p ∣ b → L < p → p ∣ z) →
    (∀ p : ℕ, p.Prime → p ∣ d → L < p → p ∣ y) → b ≤ C ∧ d ≤ C

lemma simple_le {p m : ℕ} (hm : 0 < m) (e : m.factorization p = 1) :
    p * Erdos367.B 2 m ≤ m := by
  let S := m.factorization.support.filter fun i => 2 ≤ m.factorization i
  have hp : p ∈ m.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
  have h : p ∉ S := fun t => (by have := (Finset.mem_filter.mp t).2; omega)
  have sub : insert p S ⊆ m.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finset.insert_subset hp (Finset.filter_subset _ _)
  have a := Finset.prod_dvd_prod_of_subset _ _ (fun i => i ^ m.factorization i) sub
  rw [Finset.prod_insert h,e,pow_one,← Nat.prod_primeFactors_pow_factorization hm.ne'] at a
  exact Nat.le_of_dvd hm a

lemma forced {p m a w c k : ℕ} (hp : p.Prime) (ha : Squarefree a) (dvd : p ∣ a)
    (hc : ¬p ∣ c) (eq : m = a * (w^2*c)) (hm : 0 < m)
    (bad : m < k * Erdos367.B 2 m) (large : k < p) : p ∣ w := by
  by_contra miss
  have h : ¬p ∣ w^2*c := fun e =>
    (hp.dvd_mul.mp e).elim (fun t => miss (hp.dvd_of_dvd_pow t)) hc
  have an : a ≠ 0 := by intro e; rw [eq,e,zero_mul] at hm; omega
  have cn : w^2*c ≠ 0 := fun e => h (e.symm ▸ dvd_zero p)
  have e : m.factorization p = 1 := by
    rw [eq,Nat.factorization_mul an cn,Finsupp.add_apply,
      Nat.factorization_eq_one_of_squarefree ha hp dvd,
      Nat.factorization_eq_zero_of_not_dvd h,Nat.add_zero]
  exact bad.not_ge ((Nat.mul_le_mul_right _ large.le).trans (simple_le hm e))

lemma avoid {p t z : ℕ} (hp : p.Prime) (e : t^2 = 1 + z) (hz : p ∣ z) : ¬p ∣ t := by
  intro h
  have s := dvd_pow h (by decide : 2 ≠ 0)
  rw [e] at s
  exact hp.not_dvd_one ((Nat.dvd_add_left hz).mp s)

lemma height (C : ℕ) : ∃ M : ℕ, ∀ b d u v : ℕ, b ≤ C → d ≤ C →
    0 < v → u^2 = 1+d*v^2 → b ∣ u →
    (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → b ∣ a → u ≤ a) → u ≤ M := by
  let T (b d : ℕ) := {a : ℕ | ∃ w : ℕ, 0 < w ∧ a^2 = 1+d*w^2 ∧ b ∣ a}
  let F (b d : ℕ) := sInf (T b d)
  let A := Finset.range (C+1)
  refine ⟨A.sup (fun b => A.sup (F b)),?_⟩
  intro b d u v hb hd hv e dv first
  have mem : u ∈ T b d := ⟨v,hv,e,dv⟩
  have hmin : F b d ∈ T b d := Nat.sInf_mem ⟨u,mem⟩
  obtain ⟨w,hw,ew,dw⟩ := hmin
  exact (first _ _ hw ew dw).trans
    ((Finset.le_sup (f:=F b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
      (Finset.le_sup (f:=fun i => A.sup (F i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))))

lemma integer_core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k * Erdos367.B 2 (n*(n+1)*(n+2)) ≤ n^3 := by
  intro k hk
  obtain ⟨A,sa⟩ := h3 (6*k)
  obtain ⟨B,sb⟩ := h4 (6*k)
  obtain ⟨M,lim⟩ := height (1+A+B)
  refine ⟨2*M^2+M+1,?_⟩
  intro n lower
  have hn : 1 ≤ n := by omega
  let t := n+1
  let m := n*(n+1)*(n+2)
  have pos : 0 < m := by unfold m; positivity
  have ub : m ≤ 6*n^3 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (le_refl n) (show n+1 ≤ 2*n by omega))
      (show n+2 ≤ 3*n by omega)
    exact h.trans_eq (by ring)
  change k * Erdos367.B 2 m ≤ n^3
  by_contra! bad
  have fail : m < 6*k*Erdos367.B 2 m :=
    (lt_of_le_of_lt ub (Nat.mul_lt_mul_of_pos_left bad (by decide : 0 < 6))).trans_eq
      (Nat.mul_assoc 6 k _).symm
  obtain ⟨b,z,hb,hz,bz,sfb⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < t by unfold t; omega)
  obtain ⟨d,y,hd,hy,dy,sfd⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n*(n+2) by positivity)
  have center : t = b*z^2 := bz.symm.trans (Nat.mul_comm _ _)
  have prod : d*y^2 = n*(n+2) := (Nat.mul_comm _ _).trans dy
  have eq : t^2 = 1+d*y^2 := by rw [prod]; unfold t; ring
  have d2 : 1 < d := by
    by_contra! small
    rw [show d=1 by omega,one_mul] at prod
    have a : n < y := by
      by_contra! le
      nlinarith [Nat.pow_le_pow_left le 2]
    have h := Nat.pow_le_pow_left (show n+1 ≤ y by omega) 2
    nlinarith
  have mm : m = t*(d*y^2) := by rw [prod]; unfold m t; ring
  have outside (p : ℕ) (hp : p.Prime) (dv : p ∣ d) (big : 6*k < p) : p ∣ y := by
    have e : m = d*(y^2*t) := by rw [mm]; ring
    exact forced hp sfd dv (avoid hp eq (dvd_mul_of_dvd_left dv _)) e pos fail big
  by_cases unit : b = 1
  · have ts : IsSquare t := ⟨z,by rw [center,unit,one_mul,pow_two]⟩
    obtain ⟨u,v,hv,uv,mn,h⟩ := h1 d t y d2 sfd hy eq ts
    have isq : IsSquare u ∨ IsSquare (2*u^2-1) := by
      rcases h with ⟨a,_⟩ | ⟨a,_⟩
      · exact Or.inl (a ▸ ts)
      · rw [← a,Nat.add_sub_cancel]
        exact Or.inr ts
    have localv (p : ℕ) (hp : p.Prime) (dv : p ∣ d) (big : 6*k < p) : p ∣ v := by
      have yy := outside p hp dv big
      rcases h with ⟨_,rfl⟩ | ⟨_,e⟩
      · exact yy
      · rw [e] at yy
        apply (hp.dvd_mul.mp yy).resolve_left
        intro hprod
        have p2 : ¬p ∣ 2 := fun e => (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) e)
        exact avoid hp uv (dvd_mul_of_dvd_left dv _) ((hp.dvd_mul.mp hprod).resolve_left p2)
    have dd := sa d u v d2 sfd hv uv mn isq localv
    have um := lim 1 d u v (by omega) (by omega) hv uv (one_dvd _) (fun a w l e _ => mn a w l e)
    have := Nat.pow_le_pow_left um 2
    unfold t at h
    omega
  · have inner (p : ℕ) (hp : p.Prime) (dv : p ∣ b) (big : 6*k < p) : p ∣ z := by
      have nd : ¬p ∣ d*y^2 := fun e =>
        avoid hp eq e (center.symm ▸ dvd_mul_of_dvd_left dv (z^2))
      have e : m = b*(z^2*(d*y^2)) := by rw [mm,center]; ring
      exact forced hp sfb dv nd e pos fail big
    have b2 : 1 < b := by omega
    have first := h2 b d t z y b2 sfb d2 sfd hz hy center eq
    obtain ⟨bb,dd⟩ := sb b d t z y b2 sfb d2 sfd hz hy center eq first inner outside
    have tt := lim b d t y (by omega) (by omega) hy eq ⟨z^2,center⟩ first
    unfold t at tt
    omega

-- Final passage to the real limit adapted from @PhantasticUniverse.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos935.erdos_935.parts.iii.R1.H2.R1.H1.lean#L10-L31 (via LTS Wiki)
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos935_erdos_935_parts_iii_R1.H2 := by
  intro h1 h2 h3 h4
  have bounds := integer_core h1 h2 h3 h4
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := (div_pos one_pos hε).trans hk
  have hprecision : 1 / (k:ℝ) < ε := by
    apply (div_lt_iff₀ hkpos).mpr
    linarith [(div_lt_iff₀ hε).mp hk]
  obtain ⟨N, hN⟩ := bounds k (by exact_mod_cast hkpos)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnpos : 0 < n := (le_max_right N 1).trans hn
  have hp : (∏ m ∈ Finset.Icc n (n+2), m) = n*(n+1)*(n+2) := by
    rw [show n+2 = (n+1)+1 by omega,
        Finset.prod_Icc_succ_top (a := n) (b := n+1) (by omega),
        Finset.prod_Icc_succ_top (a := n) (b := n) (by omega)]
    simp
  have hreal : (k : ℝ) * (Erdos367.B 2 (n*(n+1)*(n+2)) : ℝ) ≤ (n:ℝ)^3 := by
    exact_mod_cast hN n ((le_max_left N 1).trans hn)
  rw [hp, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hprecision
  exact (div_le_div_iff₀ (by positivity) hkpos).mpr (by linarith)

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2
