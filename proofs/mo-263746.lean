import OMAStatements.S_mo_263746
import Mathlib

namespace OMA.MO263746

open OMA.S_mo_263746

open OMA.S_mo_263746

def ofFieldD (α : Type) [Field α] [DecidableEq α] : DiscreteField α where
  zero := 0
  one := 1
  add a b := a + b
  neg a := -a
  mul a b := a * b
  inv a := a⁻¹
  decEq := inferInstance
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel _ ha := mul_inv_cancel₀ ha
  inv_zero := inv_zero

theorem partA (K : Type) (F : DiscreteField K) (sys : BundleEndSystem K F)
    (hst : IsSlopeStable sys.bundle) :
    (∀ f : sys.EndE, ∃ c : K, f = sys.smulEnd c sys.idEnd) ∧
    (∀ Φ₁ Φ₂ : sys.HiggsSpace, HiggsGaugeEquiv sys Φ₁ Φ₂ ↔ Φ₁ = Φ₂) := by
  have h1 : ∀ f : sys.EndE, ∃ c : K, f = sys.smulEnd c sys.idEnd := by
    intro f
    obtain ⟨c, hc⟩ := sys.hasEigenvalue f
    refine ⟨c, ?_⟩
    rcases sys.endTrichotomy (sys.subEnd f (sys.smulEnd c sys.idEnd)) with
      h | h | ⟨S₁, S₂, hrk, hdeg⟩
    · exact (sys.sub_zero_iff _ _).mp h
    · exact absurd h hc
    · exfalso
      have a1 := hst S₁
      have a2 := hst S₂
      unfold slopeLt at a1 a2
      have hrk' : ((sys.bundle.subInv S₁).rk : Int) + ((sys.bundle.subInv S₂).rk : Int) =
          (sys.bundle.inv.rk : Int) := by
        exact_mod_cast hrk
      have hpos : (0 : Int) < (sys.bundle.inv.rk : Int) := by
        exact_mod_cast sys.bundle.inv.rk_pos
      have h3 := mul_nonneg (sub_nonneg.mpr hdeg) hpos.le
      rw [← hrk'] at a1 a2 h3
      nlinarith [h3, a1, a2]
  refine ⟨h1, ?_⟩
  intro Φ₁ Φ₂
  constructor
  · rintro ⟨g, hg, hgΦ⟩
    obtain ⟨c, rfl⟩ := h1 g
    rw [sys.conj_scalar c hg Φ₁] at hgΦ
    exact hgΦ
  · intro h
    exact ⟨sys.smulEnd F.one sys.idEnd, sys.one_isIso,
      (sys.conj_scalar F.one sys.one_isIso Φ₁).trans h⟩

theorem partB (K : Type) (F : DiscreteField K) (N : Nat) (Φ₀ : Fin N → K)
    (h : ∃ i : Fin N, Φ₀ i ≠ F.zero) :
    ¬ ∃ Φ_R : Fin N → LaurentSeries K F, (∀ i, IsRegular (Φ_R i)) ∧
      (∀ i, LSEq (Φ_R i) (lsShift (-1) (lsConst F (Φ₀ i)))) := by
  rintro ⟨ΦR, hreg, heq⟩
  obtain ⟨i, hi⟩ := h
  have h1 := hreg i (-1) (by omega)
  have h2 := heq i (-1)
  rw [h1] at h2
  apply hi
  have h3 : (lsShift (-1) (lsConst F (Φ₀ i))).coeff (-1) = Φ₀ i := by
    show (if ((-1 : Int) - (-1)) = 0 then Φ₀ i else F.zero) = Φ₀ i
    exact if_pos (by omega)
  rw [h3] at h2
  exact h2.symm

theorem partE1 (E : FilteredBundle) (hg : Nat.gcd E.inv.rk E.inv.deg.natAbs = 1) :
    IsSlopeSemistable E ↔ IsSlopeStable E := by
  constructor
  · intro h S
    have h1 := h S
    unfold slopeLe at h1
    unfold slopeLt
    rcases lt_or_eq_of_le h1 with h2 | h2
    · exact h2
    · exfalso
      have h3 : (E.inv.rk : Int) ∣ E.inv.deg * ((E.subInv S).rk : Int) :=
        ⟨(E.subInv S).deg, by rw [← h2]; ring⟩
      have hco : IsCoprime (E.inv.rk : Int) E.inv.deg := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
        exact hg
      have h4 : (E.inv.rk : Int) ∣ ((E.subInv S).rk : Int) := hco.dvd_of_dvd_mul_left h3
      have h5 : E.inv.rk ∣ (E.subInv S).rk := by exact_mod_cast h4
      have h6 := Nat.le_of_dvd (E.subInv S).rk_pos h5
      have h7 := E.sub_rk_lt S
      omega
  · intro h S
    exact le_of_lt (h S)

theorem partE2 (m : Nat) (k : Int) (hm : 0 < m) : ∃ E : FilteredBundle,
    E.inv.rk = 2 * m ∧ E.inv.deg = 2 * k ∧ IsSlopeSemistable E ∧ ¬ IsSlopeStable E := by
  refine ⟨⟨⟨2 * m, 2 * k, by omega⟩, Unit, fun _ => ⟨m, k, hm⟩, fun _ => by
    show m < 2 * m
    omega⟩, rfl, rfl, ?_, ?_⟩
  · intro S
    show k * ((2 * m : Nat) : Int) ≤ 2 * k * (m : Int)
    push_cast
    nlinarith
  · intro h
    have h2 : k * ((2 * m : Nat) : Int) < 2 * k * (m : Int) := h ()
    push_cast at h2
    nlinarith

theorem partE3 (K : Type) (F : DiscreteField K) :
    ∃ H : SplitRank2Higgs K F, DestabilizedByL1 H ∧ ¬ IsL1HiggsInvariant H := by
  refine ⟨⟨1, 0, fun _ _ => F.one⟩, ?_, ?_⟩
  · show ((1 : Int) + 0) * ((1 : Nat) : Int) < 1 * ((2 : Nat) : Int)
    norm_num
  · intro h
    exact F.zero_ne_one h.symm

theorem partG1 (K : Type) (F : DiscreteField K) (N : Nat) (Φ₀ : Fin N → K)
    (h : ∃ i : Fin N, Φ₀ i ≠ F.zero) :
    ∃ q : ProjHiggsPoint N K F,
      ProjShiftEquiv (affineOrbitPoint F Φ₀) q ∧ IsProjRegular q ∧ LimitAtInfinity q := by
  obtain ⟨i, hi⟩ := h
  have e1 : ∀ j : Fin N, (lsShift 1 (lsShift (-1) (lsConst F (Φ₀ j)))).coeff 0 = Φ₀ j := by
    intro j
    show (if ((0 : Int) - 1 - (-1)) = 0 then Φ₀ j else F.zero) = Φ₀ j
    exact if_pos (by omega)
  have hw : (lsShift 1 (lsShift (-1) (lsConst F (Φ₀ i)))).coeff 0 ≠ F.zero :=
    fun h0 => hi ((e1 i).symm.trans h0)
  refine ⟨⟨lsShift 1 (lsConst F F.one), fun j => lsShift 1 (lsShift (-1) (lsConst F (Φ₀ j))), 0,
    Or.inr ⟨i, hw⟩⟩, ⟨1, fun n => rfl, fun j n => rfl⟩, ⟨?_, ?_, Or.inr ⟨i, hw⟩⟩, ?_⟩
  · intro n hn
    show (if n - 1 = 0 then F.one else F.zero) = F.zero
    exact if_neg (by omega)
  · intro j n hn
    show (if n - 1 - (-1) = 0 then Φ₀ j else F.zero) = F.zero
    exact if_neg (by omega)
  · show (if (0 : Int) - 1 = 0 then F.one else F.zero) = F.zero
    exact if_neg (by omega)

def nzAt {N : Nat} {K : Type} {F : DiscreteField K} (p : ProjHiggsPoint N K F) (d : Int) : Prop :=
  p.lam.coeff d ≠ F.zero ∨ ∃ i : Fin N, (p.phi i).coeff d ≠ F.zero

theorem partG2 (K : Type) (F : DiscreteField K) (N : Nat) (p : ProjHiggsPoint N K F) :
    ∃ q : ProjHiggsPoint N K F, ProjShiftEquiv p q ∧ IsProjRegular q := by
  have hex : ∃ d, nzAt p d := ⟨p.witDeg, p.wit_nonzero⟩
  have hbd : ∃ b : Int, ∀ d, nzAt p d → b ≤ d := by
    obtain ⟨m, hm⟩ := (Set.finite_range (fun i : Fin N => (p.phi i).minDeg)).bddBelow
    refine ⟨min p.lam.minDeg m, ?_⟩
    intro d hd
    by_contra hlt
    have hlt' : d < min p.lam.minDeg m := not_le.mp hlt
    rcases hd with h1 | ⟨i, h1⟩
    · exact h1 (p.lam.vanish_below d (lt_of_lt_of_le hlt' (min_le_left _ _)))
    · exact h1 ((p.phi i).vanish_below d
        (lt_of_lt_of_le hlt' ((min_le_right _ _).trans (hm (Set.mem_range_self i)))))
  obtain ⟨d0, hd0, hmin⟩ := Int.exists_least_of_bdd hbd hex
  have e0 : ∀ f : LaurentSeries K F, (lsShift (-d0) f).coeff 0 = f.coeff d0 := by
    intro f
    show f.coeff (0 - (-d0)) = f.coeff d0
    rw [show (0 : Int) - (-d0) = d0 by omega]
  have hw : (lsShift (-d0) p.lam).coeff 0 ≠ F.zero ∨
      ∃ i : Fin N, (lsShift (-d0) (p.phi i)).coeff 0 ≠ F.zero := by
    rcases hd0 with h1 | ⟨i, h1⟩
    · left
      rw [e0]
      exact h1
    · right
      refine ⟨i, ?_⟩
      rw [e0]
      exact h1
  have hr1 : ∀ n : Int, n < 0 → (lsShift (-d0) p.lam).coeff n = F.zero := by
    intro n hn
    by_contra hne
    have h5 := hmin (n - (-d0)) (Or.inl hne)
    omega
  have hr2 : ∀ (i : Fin N) (n : Int), n < 0 → (lsShift (-d0) (p.phi i)).coeff n = F.zero := by
    intro i n hn
    by_contra hne
    have h5 := hmin (n - (-d0)) (Or.inr ⟨i, hne⟩)
    omega
  exact ⟨⟨lsShift (-d0) p.lam, fun i => lsShift (-d0) (p.phi i), 0, hw⟩,
    ⟨-d0, fun n => rfl, fun i n => rfl⟩, hr1, hr2, hw⟩

structure FK where
  K : Type
  F : DiscreteField K

noncomputable instance instFieldFK (X : FK) : Field X.K :=
  @Field.ofMinimalAxioms X.K ⟨X.F.add⟩ ⟨X.F.mul⟩ ⟨X.F.neg⟩ ⟨X.F.inv⟩ ⟨X.F.zero⟩ ⟨X.F.one⟩
    X.F.add_assoc X.F.zero_add X.F.add_left_neg X.F.mul_assoc X.F.mul_comm X.F.one_mul
    X.F.mul_inv_cancel X.F.inv_zero X.F.left_distrib ⟨X.F.zero, X.F.one, X.F.zero_ne_one⟩

theorem ffs_eq (X : FK) : ∀ (n : Nat) (f : Fin n → X.K), fieldFinSum X.F n f = ∑ i, f i := by
  intro n
  induction n with
  | zero =>
    intro f
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

theorem fpow_eq (X : FK) (t : X.K) : ∀ n : Nat, fieldPow X.F t n = t ^ n := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ', ← ih]
    rfl

theorem of_mul (X : FK) (r : Nat) (A B : Mat r X.K) :
    Matrix.of (matMulK X.F A B) = Matrix.of A * Matrix.of B := by
  ext i j
  show fieldFinSum X.F r (fun k => A i k * B k j) = ∑ k, A i k * B k j
  exact ffs_eq X r _

theorem of_one (X : FK) (r : Nat) :
    Matrix.of (matIdK X.F r) = (1 : Matrix (Fin r) (Fin r) X.K) := by
  ext i j
  rw [Matrix.one_apply]
  rfl

theorem of_pow (X : FK) (r : Nat) (A : Mat r X.K) :
    ∀ m : Nat, Matrix.of (matPowK X.F A m) = (Matrix.of A) ^ m := by
  intro m
  induction m with
  | zero =>
    rw [pow_zero]
    exact of_one X r
  | succ m ih =>
    rw [pow_succ', ← ih]
    exact of_mul X r A (matPowK X.F A m)

theorem hit_eq (X : FK) (r : Nat) (Φ : Mat r X.K) (m : Fin r) :
    hitchinMap X.F r Φ m = Matrix.trace ((Matrix.of Φ) ^ (m.val + 1)) := by
  rw [← of_pow]
  exact ffs_eq X r _

theorem partD (X : FK) (r : Nat) (hr : 0 < r) :
    (∀ (Φ G Ginv : Mat r X.K),
      matMulK X.F G Ginv = matIdK X.F r →
      matMulK X.F Ginv G = matIdK X.F r →
      ∀ m : Fin r, hitchinMap X.F r (matMulK X.F (matMulK X.F G Φ) Ginv) m =
        hitchinMap X.F r Φ m) ∧
    (∀ (t : X.K) (Φ : Mat r X.K) (m : Fin r),
      hitchinMap X.F r (matSmulK X.F t Φ) m =
        X.F.mul (fieldPow X.F t (m.val + 1)) (hitchinMap X.F r Φ m)) ∧
    (hitchinMap X.F r (matE00 X.F r) ⟨0, hr⟩ = X.F.one ∧
      hitchinMap X.F r (matZeroK X.F r) ⟨0, hr⟩ = X.F.zero) ∧
    ¬ GlobalFunctionRigidity (Mat r X.K)
        (fun f => f = fun Φ => hitchinMap X.F r Φ ⟨0, hr⟩) := by
  have e1 : hitchinMap X.F r (matE00 X.F r) ⟨0, hr⟩ = 1 := by
    rw [hit_eq]
    show Matrix.trace ((Matrix.of (matE00 X.F r)) ^ (0 + 1)) = 1
    rw [zero_add, pow_one]
    show ∑ i : Fin r, (if i.val = 0 ∧ i.val = 0 then X.F.one else X.F.zero) = 1
    rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
    · exact if_pos ⟨rfl, rfl⟩
    · intro i _ hi
      exact if_neg (fun h => hi (Fin.ext h.1))
    · intro h
      exact absurd (Finset.mem_univ _) h
  have e2 : hitchinMap X.F r (matZeroK X.F r) ⟨0, hr⟩ = 0 := by
    rw [hit_eq]
    show Matrix.trace ((0 : Matrix (Fin r) (Fin r) X.K) ^ (0 + 1)) = 0
    rw [zero_add, pow_one, Matrix.trace_zero]
  refine ⟨?_, ?_, ⟨e1, e2⟩, ?_⟩
  · intro Φ G Ginv h1 h2 m
    have g1 : Matrix.of G * Matrix.of Ginv = 1 := by rw [← of_mul, h1, of_one]
    have g2 : Matrix.of Ginv * Matrix.of G = 1 := by rw [← of_mul, h2, of_one]
    have hc : ∀ n : Nat, (Matrix.of G * Matrix.of Φ * Matrix.of Ginv) ^ n =
        Matrix.of G * (Matrix.of Φ) ^ n * Matrix.of Ginv := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, mul_one, g1]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        calc Matrix.of G * Matrix.of Φ ^ n * Matrix.of Ginv *
              (Matrix.of G * Matrix.of Φ * Matrix.of Ginv)
            = Matrix.of G * Matrix.of Φ ^ n * (Matrix.of Ginv * Matrix.of G) * Matrix.of Φ *
              Matrix.of Ginv := by simp only [mul_assoc]
          _ = Matrix.of G * (Matrix.of Φ ^ n * Matrix.of Φ) * Matrix.of Ginv := by
              rw [g2, mul_one]
              simp only [mul_assoc]
    rw [hit_eq, hit_eq, of_mul, of_mul, hc, Matrix.trace_mul_cycle, g2, one_mul]
  · intro t Φ m
    have hs : Matrix.of (matSmulK X.F t Φ) = t • Matrix.of Φ := by
      ext i j
      rfl
    rw [hit_eq, hit_eq, fpow_eq, hs, smul_pow, Matrix.trace_smul]
    rfl
  · intro h
    have h3 : hitchinMap X.F r (matE00 X.F r) ⟨0, hr⟩ =
        hitchinMap X.F r (matZeroK X.F r) ⟨0, hr⟩ := h _ rfl _ _
    rw [e1, e2] at h3
    exact one_ne_zero h3

theorem conv_range (X : FK) (f g : LaurentSeries X.K X.F) (a n : Int) : ∀ m : Nat,
    lsConvSum f g a n m =
      ∑ j ∈ Finset.range m, f.coeff (a + (j : Int)) * g.coeff (n - (a + (j : Int))) := by
  intro m
  induction m with
  | zero =>
    rw [Finset.sum_range_zero]
    rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem term_zero (X : FK) (f g : LaurentSeries X.K X.F) (n i : Int)
    (h : i < f.minDeg ∨ n - g.minDeg < i) : f.coeff i * g.coeff (n - i) = 0 := by
  rcases h with h | h
  · rw [show f.coeff i = 0 from f.vanish_below i h, zero_mul]
  · rw [show g.coeff (n - i) = 0 from g.vanish_below (n - i) (by omega), mul_zero]

theorem mul_coeff (X : FK) (f g : LaurentSeries X.K X.F) (n A B : Int) (hA : A ≤ f.minDeg)
    (hB : n - g.minDeg ≤ B) :
    (lsMul f g).coeff n = ∑ i ∈ Finset.Icc A B, f.coeff i * g.coeff (n - i) := by
  by_cases hn : n < f.minDeg + g.minDeg
  · have h0 : (lsMul f g).coeff n = 0 := by
      show (if n < f.minDeg + g.minDeg then X.F.zero
        else lsConvSum f g f.minDeg n ((n - f.minDeg - g.minDeg).toNat + 1)) = 0
      exact if_pos hn
    rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply term_zero
    omega
  · have h1 : (lsMul f g).coeff n =
        ∑ j ∈ Finset.range ((n - f.minDeg - g.minDeg).toNat + 1),
          f.coeff (f.minDeg + (j : Int)) * g.coeff (n - (f.minDeg + (j : Int))) := by
      rw [← conv_range]
      show (if n < f.minDeg + g.minDeg then X.F.zero
        else lsConvSum f g f.minDeg n ((n - f.minDeg - g.minDeg).toNat + 1)) = _
      exact if_neg hn
    have h2 : ∑ j ∈ Finset.range ((n - f.minDeg - g.minDeg).toNat + 1),
          f.coeff (f.minDeg + (j : Int)) * g.coeff (n - (f.minDeg + (j : Int))) =
        ∑ i ∈ Finset.Icc f.minDeg (n - g.minDeg), f.coeff i * g.coeff (n - i) := by
      apply Finset.sum_nbij' (fun j : Nat => f.minDeg + (j : Int))
        (fun i : Int => (i - f.minDeg).toNat)
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [Finset.mem_range]
        omega
      · intro j _
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      · intro j _
        rfl
    rw [h1, h2]
    apply Finset.sum_subset
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro i _ hi
      apply term_zero
      rw [Finset.mem_Icc] at hi
      omega

theorem mul_congr' (X : FK) (f f' g g' : LaurentSeries X.K X.F) (hf : LSEq f f')
    (hg : LSEq g g') : LSEq (lsMul f g) (lsMul f' g') := by
  intro n
  rw [mul_coeff X f g n (min f.minDeg f'.minDeg) (max (n - g.minDeg) (n - g'.minDeg))
      (min_le_left _ _) (le_max_left _ _),
    mul_coeff X f' g' n (min f.minDeg f'.minDeg) (max (n - g.minDeg) (n - g'.minDeg))
      (min_le_right _ _) (le_max_right _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf i, hg (n - i)]

theorem mul_comm'' (X : FK) (f g : LaurentSeries X.K X.F) : LSEq (lsMul f g) (lsMul g f) := by
  intro n
  rw [mul_coeff X f g n f.minDeg (n - g.minDeg) le_rfl le_rfl,
    mul_coeff X g f n g.minDeg (n - f.minDeg) le_rfl le_rfl]
  apply Finset.sum_nbij' (fun i : Int => n - i) (fun i : Int => n - i)
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i _
    omega
  · intro i _
    omega
  · intro i _
    rw [show n - (n - i) = i by omega, mul_comm]

theorem mul_shift (X : FK) (f g : LaurentSeries X.K X.F) (n : Int) :
    (lsMul (lsShift (-1) f) g).coeff n = (lsMul f g).coeff (n + 1) := by
  rw [mul_coeff X (lsShift (-1) f) g n (f.minDeg + (-1)) (n - g.minDeg) le_rfl le_rfl,
    mul_coeff X f g (n + 1) f.minDeg (n + 1 - g.minDeg) le_rfl le_rfl]
  apply Finset.sum_nbij' (fun i : Int => i + 1) (fun i : Int => i - 1)
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i _
    omega
  · intro i _
    omega
  · intro i _
    show f.coeff (i - (-1)) * g.coeff (n - i) = f.coeff (i + 1) * g.coeff (n + 1 - (i + 1))
    rw [show i - (-1) = i + 1 by omega, show n + 1 - (i + 1) = n - i by omega]

theorem mul_uinv (X : FK) (f : LaurentSeries X.K X.F) (c : X.K) (n : Int) :
    (lsMul f (lsShift (-1) (lsConst X.F c))).coeff n = f.coeff (n + 1) * c := by
  have hB : n - (lsShift (-1) (lsConst X.F c)).minDeg ≤ n + 1 := by
    show n - ((0 : Int) + (-1)) ≤ n + 1
    omega
  rw [mul_coeff X f (lsShift (-1) (lsConst X.F c)) n (min f.minDeg (n + 1)) (n + 1)
    (min_le_left _ _) hB]
  rw [Finset.sum_eq_single (n + 1)]
  · congr 1
    show (if n - (n + 1) - (-1) = 0 then c else X.F.zero) = c
    exact if_pos (by omega)
  · intro i _ hi
    have h0 : (lsShift (-1) (lsConst X.F c)).coeff (n - i) = 0 := by
      show (if n - i - (-1) = 0 then c else X.F.zero) = 0
      exact if_neg (by omega)
    rw [h0, mul_zero]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_Icc]
    exact ⟨min_le_right _ _, le_rfl⟩

theorem mul_zero_left (X : FK) (f g : LaurentSeries X.K X.F) (hf : ∀ n, f.coeff n = 0)
    (n : Int) : (lsMul f g).coeff n = 0 := by
  rw [mul_coeff X f g n f.minDeg (n - g.minDeg) le_rfl le_rfl]
  apply Finset.sum_eq_zero
  intro i _
  rw [hf, zero_mul]

theorem lfs_coeff (X : FK) : ∀ (r : Nat) (fs : Fin r → LaurentSeries X.K X.F) (n : Int),
    (lsFinSum X.F r fs).coeff n = ∑ k, (fs k).coeff n := by
  intro r
  induction r with
  | zero =>
    intro fs n
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  | succ r ih =>
    intro fs n
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

theorem partC (X : FK) (r : Nat) (hr : 0 < r) :
    ¬ ∃ (Φ_R G Ginv : Mat r (LaurentSeries X.K X.F)),
        MatRegular Φ_R ∧
        MatLSEq (matMulLS X.F G Ginv) (matIdLS X.F r) ∧
        MatLSEq (matMulLS X.F Ginv G) (matIdLS X.F r) ∧
        MatLSEq Φ_R (matMulLS X.F (matMulLS X.F G (matUInvScale X.F (matE00 X.F r))) Ginv) := by
  rintro ⟨ΦR, G, Ginv, hreg, _, h2, h3⟩
  have hGU : ∀ (i k : Fin r) (m : Int),
      (matMulLS X.F G (matUInvScale X.F (matE00 X.F r)) i k).coeff m =
        if k.val = 0 then (G i ⟨0, hr⟩).coeff (m + 1) else 0 := by
    intro i k m
    show (lsFinSum X.F r (fun j => lsMul (G i j)
      (lsShift (-1) (lsConst X.F (matE00 X.F r j k))))).coeff m = _
    rw [lfs_coeff]
    simp only [mul_uinv]
    by_cases hk : k.val = 0
    · rw [if_pos hk, Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
      · have h5 : matE00 X.F r ⟨0, hr⟩ k = 1 := by
          show (if (0 : Nat) = 0 ∧ k.val = 0 then X.F.one else X.F.zero) = 1
          exact if_pos ⟨rfl, hk⟩
        rw [h5, mul_one]
      · intro j _ hj
        have h5 : matE00 X.F r j k = 0 := by
          show (if j.val = 0 ∧ k.val = 0 then X.F.one else X.F.zero) = 0
          exact if_neg (fun h => hj (Fin.ext h.1))
        rw [h5, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro j _
      have h5 : matE00 X.F r j k = 0 := by
        show (if j.val = 0 ∧ k.val = 0 then X.F.one else X.F.zero) = 0
        exact if_neg (fun h => hk h.2)
      rw [h5, mul_zero]
  have hd : ∀ i : Fin r, (ΦR i i).coeff (-1) =
      (lsMul (Ginv ⟨0, hr⟩ i) (G i ⟨0, hr⟩)).coeff 0 := by
    intro i
    rw [h3 i i (-1)]
    show (lsFinSum X.F r (fun k => lsMul
      (matMulLS X.F G (matUInvScale X.F (matE00 X.F r)) i k) (Ginv k i))).coeff (-1) = _
    rw [lfs_coeff, Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
    · exact calc
        (lsMul (matMulLS X.F G (matUInvScale X.F (matE00 X.F r)) i ⟨0, hr⟩)
            (Ginv ⟨0, hr⟩ i)).coeff (-1)
            = (lsMul (lsShift (-1) (G i ⟨0, hr⟩)) (Ginv ⟨0, hr⟩ i)).coeff (-1) :=
              mul_congr' X _ _ _ _ (fun m => by
                rw [hGU, if_pos rfl]
                show _ = (G i ⟨0, hr⟩).coeff (m - (-1))
                rw [show m - (-1) = m + 1 by omega]) (fun m => rfl) (-1)
        _ = (lsMul (G i ⟨0, hr⟩) (Ginv ⟨0, hr⟩ i)).coeff 0 := mul_shift X _ _ (-1)
        _ = (lsMul (Ginv ⟨0, hr⟩ i) (G i ⟨0, hr⟩)).coeff 0 := mul_comm'' X _ _ 0
    · intro k _ hk
      apply mul_zero_left
      intro m
      rw [hGU, if_neg (fun h => hk (Fin.ext h))]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsum : ∑ i : Fin r, (ΦR i i).coeff (-1) = 1 := by
    rw [Finset.sum_congr rfl (fun i _ => hd i)]
    have h4 := h2 ⟨0, hr⟩ ⟨0, hr⟩ 0
    have e1 : (matMulLS X.F Ginv G ⟨0, hr⟩ ⟨0, hr⟩).coeff 0 =
        ∑ i : Fin r, (lsMul (Ginv ⟨0, hr⟩ i) (G i ⟨0, hr⟩)).coeff 0 := lfs_coeff X r _ 0
    have e2 : (matIdLS X.F r ⟨0, hr⟩ ⟨0, hr⟩).coeff 0 = 1 := by
      show (if (⟨0, hr⟩ : Fin r) = ⟨0, hr⟩ then lsConst X.F X.F.one else lsZero X.F).coeff 0 = 1
      rw [if_pos rfl]
      show (if (0 : Int) = 0 then X.F.one else X.F.zero) = 1
      exact if_pos rfl
    rw [← e1, h4, e2]
  have hzero : ∑ i : Fin r, (ΦR i i).coeff (-1) = 0 :=
    Finset.sum_eq_zero (fun i _ => hreg i i (-1) (by omega))
  rw [hzero] at hsum
  exact zero_ne_one hsum

theorem main' : 
    (∃ (K : Type), Nonempty (DiscreteField K)) ∧
    ∀ (K : Type) (F : DiscreteField K),
      (∀ (sys : BundleEndSystem K F), IsSlopeStable sys.bundle →
        (∀ f : sys.EndE, ∃ c : K, f = sys.smulEnd c sys.idEnd) ∧
        (∀ Φ₁ Φ₂ : sys.HiggsSpace, HiggsGaugeEquiv sys Φ₁ Φ₂ ↔ Φ₁ = Φ₂)) ∧
      (∀ (N : Nat) (Φ₀ : Fin N → K), (∃ i : Fin N, Φ₀ i ≠ F.zero) →
        ¬ ∃ Φ_R : Fin N → LaurentSeries K F,
            (∀ i, IsRegular (Φ_R i)) ∧
            (∀ i, LSEq (Φ_R i) (lsShift (-1) (lsConst F (Φ₀ i))))) ∧
      (∀ (r : Nat), 0 < r →
        ¬ ∃ (Φ_R G Ginv : Mat r (LaurentSeries K F)),
            MatRegular Φ_R ∧
            MatLSEq (matMulLS F G Ginv) (matIdLS F r) ∧
            MatLSEq (matMulLS F Ginv G) (matIdLS F r) ∧
            MatLSEq Φ_R (matMulLS F (matMulLS F G (matUInvScale F (matE00 F r))) Ginv)) ∧
      (∀ (r : Nat) (hr : 0 < r),
        (∀ (Φ G Ginv : Mat r K),
          matMulK F G Ginv = matIdK F r →
          matMulK F Ginv G = matIdK F r →
          ∀ m : Fin r, hitchinMap F r (matMulK F (matMulK F G Φ) Ginv) m = hitchinMap F r Φ m) ∧
        (∀ (t : K) (Φ : Mat r K) (m : Fin r),
          hitchinMap F r (matSmulK F t Φ) m = F.mul (fieldPow F t (m.val + 1)) (hitchinMap F r Φ m)) ∧
        (hitchinMap F r (matE00 F r) ⟨0, hr⟩ = F.one ∧
          hitchinMap F r (matZeroK F r) ⟨0, hr⟩ = F.zero) ∧
        ¬ GlobalFunctionRigidity (Mat r K)
            (fun f => f = fun Φ => hitchinMap F r Φ ⟨0, hr⟩)) ∧
      ((∀ E : FilteredBundle, Nat.gcd E.inv.rk E.inv.deg.natAbs = 1 →
          (IsSlopeSemistable E ↔ IsSlopeStable E)) ∧
       (∀ (m : Nat) (k : Int), 0 < m →
          ∃ E : FilteredBundle,
            E.inv.rk = 2 * m ∧ E.inv.deg = 2 * k ∧
            IsSlopeSemistable E ∧ ¬ IsSlopeStable E) ∧
       (∃ H : SplitRank2Higgs K F, DestabilizedByL1 H ∧ ¬ IsL1HiggsInvariant H)) ∧
      ((∀ (N : Nat) (Φ₀ : Fin N → K), (∃ i : Fin N, Φ₀ i ≠ F.zero) →
          ∃ q : ProjHiggsPoint N K F,
            ProjShiftEquiv (affineOrbitPoint F Φ₀) q ∧
            IsProjRegular q ∧
            LimitAtInfinity q) ∧
       (∀ (N : Nat) (p : ProjHiggsPoint N K F),
          ∃ q : ProjHiggsPoint N K F,
            ProjShiftEquiv p q ∧ IsProjRegular q))
    := by
  refine ⟨⟨ℚ, ⟨ofFieldD ℚ⟩⟩, ?_⟩
  intro K F
  exact ⟨fun sys hst => partA K F sys hst, fun N Φ₀ h => partB K F N Φ₀ h,
    fun r hr => partC ⟨K, F⟩ r hr, fun r hr => partD ⟨K, F⟩ r hr,
    ⟨fun E hg => partE1 E hg, fun m k hm => partE2 m k hm, partE3 K F⟩,
    fun N Φ₀ h => partG1 K F N Φ₀ h, fun N p => partG2 K F N p⟩

end OMA.MO263746

theorem OMA.solution : type_of% @OMA.S_mo_263746.main := by
  exact OMA.MO263746.main'
