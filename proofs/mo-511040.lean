import OMAStatements.S_mo_511040
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_511040
open Matrix

namespace OMA.X224w6E

theorem bl {d : ℕ} (B : Fin d → Fin d → ℤ) (x y : Fin d → ℤ) :
    bilin B x y = x ⬝ᵥ (Matrix.of B *ᵥ y) := by
  simp [bilin, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem bl_symm {d : ℕ} (B : Fin d → Fin d → ℤ) (hB : IsSymmetric B) (x y : Fin d → ℤ) :
    bilin B x y = bilin B y x := by
  unfold bilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hB j i]; ring

theorem even_iff {d : ℕ} (B : Fin d → Fin d → ℤ) (hB : IsSymmetric B) :
    IsEvenForm B ↔ ∀ i : Fin d, 2 ∣ B i i := by
  constructor
  · intro h i
    have := h (Pi.single i 1)
    simpa [quad, bilin, Pi.single_apply] using this
  · intro h x
    unfold quad bilin
    set f : Fin d → Fin d → ℤ := fun i j => x i * B i j * x j with hf
    have hsym : ∀ i j, f i j = f j i := by intro i j; simp only [hf]; rw [hB i j]; ring
    have split : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) +
        (if i = j then f i j else 0) := by
      intro i j
      rcases lt_trichotomy i j with h1 | h1 | h1
      · simp [h1, ne_of_lt h1, not_lt.mpr (le_of_lt h1)]
      · subst h1; simp
      · simp [h1, ne_of_gt h1, not_lt.mpr (le_of_lt h1)]
    have e : (∑ i, ∑ j, f i j) = 2 * (∑ i, ∑ j, if i < j then f i j else 0) +
        ∑ i, f i i := by
      rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => split i j))]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have : (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hsym]
      rw [this]; ring
    show 2 ∣ ∑ i, ∑ j, f i j
    rw [e]
    refine dvd_add (dvd_mul_right _ _) (Finset.dvd_sum (fun i _ => ?_))
    simp only [hf]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (h i) _) _

theorem odd_part : IsSymmetric oddZ1 ∧ IsPosDef oddZ1 ∧ ¬ IsEvenForm oddZ1 := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro x hx
    have h0 : x 0 ≠ 0 := by
      intro h; apply hx; funext i; fin_cases i; exact h
    simp [quad, bilin, oddZ1]
    positivity
  · intro h
    have := h (fun _ => 1)
    simp [quad, bilin, oddZ1] at this

theorem hyp_part : IsSymmetric hyperbolicII11 ∧ IsEvenForm hyperbolicII11 ∧
    ∀ n : ℤ, quad hyperbolicII11 (Fin.cons n (Fin.cons 0 Fin.elim0)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; simp only [hyperbolicII11, eq_comm]
  · intro x
    refine ⟨x 0 * x 1, ?_⟩
    simp [quad, bilin, Fin.sum_univ_two, hyperbolicII11]; ring
  · intro n
    simp [quad, bilin, Fin.sum_univ_two, hyperbolicII11]

theorem quad_nonneg {d : ℕ} (B : Fin d → Fin d → ℤ) (hP : IsPosDef B) (x : Fin d → ℤ) :
    0 ≤ quad B x := by
  by_cases h : x = 0
  · subst h; simp [quad, bilin]
  · exact le_of_lt (hP x h)

theorem cs {d : ℕ} (B : Fin d → Fin d → ℤ) (hB : IsSymmetric B) (hP : IsPosDef B)
    (u v : Fin d → ℤ) : (bilin B u v) ^ 2 ≤ quad B u * quad B v := by
  set a := quad B u
  set b := bilin B u v
  set c := quad B v
  have hq := quad_nonneg B hP (c • u - b • v)
  have hba : bilin B v u = b := by rw [bl_symm B hB]
  have expand : quad B (c • u - b • v) = c * c * a - 2 * c * b * b + b * b * c := by
    simp only [quad, bl, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have h1 : u ⬝ᵥ (Matrix.of B *ᵥ u) = a := by simp only [a, quad, bl]
    have h2 : u ⬝ᵥ (Matrix.of B *ᵥ v) = b := by simp only [b, bl]
    have h3 : v ⬝ᵥ (Matrix.of B *ᵥ u) = b := by rw [← hba, bl]
    have h4 : v ⬝ᵥ (Matrix.of B *ᵥ v) = c := by simp only [c, quad, bl]
    rw [h1, h2, h3, h4]; ring
  rw [expand] at hq
  have hc := quad_nonneg B hP v
  rcases eq_or_lt_of_le hc with h0 | h0
  · have hv : v = 0 := by
      by_contra hne
      have h5 : (0:ℤ) < c := hP v hne
      omega
    subst hv
    show (bilin B u 0) ^ 2 ≤ quad B u * quad B 0
    simp [bilin, quad]
  · nlinarith

theorem det_ne {d : ℕ} (B : Fin d → Fin d → ℤ) (hP : IsPosDef B) :
    (Matrix.of B).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have := hP v hv
  rw [quad, bl, hMv, dotProduct_zero] at this
  exact lt_irrefl _ this

theorem pd_bound {d : ℕ} (B : Fin d → Fin d → ℤ) (hB : IsSymmetric B) (hP : IsPosDef B) :
    ∃ C : ℕ, ∀ (x : Fin d → ℤ) (i : Fin d), (x i) ^ 2 ≤ (C : ℤ) * quad B x := by
  set M := Matrix.of B with hM
  have hMt : M.transpose = M := by
    ext i j; simp [M, hB j i]
  refine ⟨∑ i, (M.adjugate i i).natAbs, ?_⟩
  intro x i
  set u : Fin d → ℤ := M.adjugate *ᵥ (Pi.single i 1) with hu
  have key : M *ᵥ u = M.det • Pi.single i 1 := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e1 : bilin B u x = M.det * x i := by
    rw [bl_symm B hB, bl, ← hM, key, dotProduct_smul, smul_eq_mul, dotProduct_single]
    ring
  have e2 : bilin B u u = M.det * M.adjugate i i := by
    rw [bl, ← hM, key]
    simp [hu, dotProduct, Pi.single_apply, mulVec]
    ring
  have hcs := cs B hB hP u x
  rw [e1, show quad B u = bilin B u u from rfl, e2] at hcs
  have hQ : 0 ≤ quad B x := quad_nonneg B hP x
  have hdet := det_ne B hP
  set D := M.det
  set A := M.adjugate i i
  set Q := quad B x
  have hD1 : 1 ≤ |D| := Int.one_le_abs hdet
  have hle : D * A * Q ≤ |D| * |A| * Q := by
    apply mul_le_mul_of_nonneg_right _ hQ
    rw [← abs_mul]; exact le_abs_self _
  have h1 : |D| * |D| * (x i) ^ 2 ≤ |D| * |A| * Q := by
    have : |D| * |D| = D * D := by rw [← abs_mul, abs_mul_self]
    rw [this]; nlinarith
  have h2 : |D| * (x i) ^ 2 ≤ |A| * Q := by
    have hpos : 0 < |D| := by linarith
    have : |D| * (|D| * (x i) ^ 2 - |A| * Q) ≤ 0 := by nlinarith
    nlinarith
  have h3 : |A| ≤ ((∑ i, (M.adjugate i i).natAbs : ℕ) : ℤ) := by
    have : (A.natAbs : ℤ) = |A| := Int.natCast_natAbs A
    rw [← this]
    exact_mod_cast Finset.single_le_sum (f := fun i => (M.adjugate i i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hx2 : 0 ≤ (x i) ^ 2 := sq_nonneg _
  nlinarith

theorem shell {d : ℕ} (B : Fin d → Fin d → ℤ) (hB : IsSymmetric B) (hP : IsPosDef B) :
    ∀ N : ℕ, ∃ M : ℕ, ∀ x : Fin d → ℤ, quad B x ≤ 2 * (N : ℤ) → ∀ i : Fin d, (x i).natAbs ≤ M := by
  obtain ⟨C, hC⟩ := pd_bound B hB hP
  intro N
  refine ⟨C * (2 * N), ?_⟩
  intro x hx i
  have h1 := hC x i
  have h2 : (x i) ^ 2 ≤ (C : ℤ) * (2 * N) := le_trans h1 (mul_le_mul_of_nonneg_left hx (by positivity))
  have h3 : ((x i).natAbs : ℤ) ≤ (x i) ^ 2 := by
    rw [Int.natCast_natAbs]
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · have : 1 ≤ |x i| := Int.one_le_abs h
      rw [← sq_abs]; nlinarith
  have h4 : ((x i).natAbs : ℤ) ≤ (C : ℤ) * (2 * N) := le_trans h3 h2
  exact_mod_cast h4

end OMA.X224w6E

namespace OMA.X224w6E

theorem negpow_eq (a b : ℤ) (h : 2 ∣ a - b) : ((-1 : ℤˣ) ^ a) = (-1 : ℤˣ) ^ b := by
  obtain ⟨k, hk⟩ := h
  have : a = b + 2 * k := by omega
  rw [this, _root_.zpow_add, _root_.zpow_mul]
  simp

def Tm {d : ℕ} (B : Fin d → Fin d → ℤ) (x y : Fin d → ℤ) (i j : Fin d) : ℤ :=
  if i < j then x i * B i j * y j else 0

def Sf {d : ℕ} (B : Fin d → Fin d → ℤ) (x y : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d, Tm B x y i j

theorem Sf_add_l {d : ℕ} (B : Fin d → Fin d → ℤ) (x y z : Fin d → ℤ) :
    Sf B (x + y) z = Sf B x z + Sf B y z := by
  unfold Sf Tm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [Pi.add_apply] <;> ring

theorem Sf_add_r {d : ℕ} (B : Fin d → Fin d → ℤ) (x y z : Fin d → ℤ) :
    Sf B x (y + z) = Sf B x y + Sf B x z := by
  unfold Sf Tm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [Pi.add_apply] <;> ring

theorem bilin_split {d : ℕ} (B : Fin d → Fin d → ℤ) (hB : IsSymmetric B) (x y : Fin d → ℤ) :
    bilin B x y = Sf B x y + Sf B y x + ∑ i : Fin d, x i * B i i * y i := by
  have hpt : ∀ i j : Fin d, x i * B i j * y j =
      Tm B x y i j + Tm B y x j i + (if i = j then x i * B i j * y j else 0) := by
    intro i j
    unfold Tm
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg (by omega), if_neg (by omega)]; ring
    · subst h; simp
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), hB j i]; ring
  have e1 : bilin B x y = ∑ i : Fin d, ∑ j : Fin d,
      (Tm B x y i j + Tm B y x j i + (if i = j then x i * B i j * y j else 0)) := by
    unfold bilin
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpt i j))
  rw [e1]
  simp only [Finset.sum_add_distrib]
  unfold Sf
  rw [Finset.sum_comm (f := fun i j => Tm B y x j i)]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp

def epsC {d : ℕ} (B : Fin d → Fin d → ℤ) (hB : IsSymmetric B) (hE : IsEvenForm B) :
    CommutatorCocycle B where
  toFun x y := (-1 : ℤˣ) ^ (Sf B x y)
  cocycle x y z := by
    rw [← _root_.zpow_add, ← _root_.zpow_add, Sf_add_l, Sf_add_r]
    congr 1; ring
  comm x y := by
    rw [← _root_.zpow_neg, ← _root_.zpow_add]
    apply negpow_eq
    rw [bilin_split B hB x y]
    have hd : 2 ∣ ∑ i : Fin d, x i * B i i * y i := by
      apply Finset.dvd_sum
      intro i _
      have := ((even_iff B hB).1 hE) i
      obtain ⟨k, hk⟩ := this
      exact ⟨x i * k * y i, by rw [hk]; ring⟩
    obtain ⟨k, hk⟩ := hd
    exact ⟨-(Sf B y x) - k, by rw [hk]; ring⟩

def ExtT {d : ℕ} (δ : (Fin d → ℤ) → (Fin d → ℤ) → ℤˣ) : Type := ℤˣ × (Fin d → ℤ)

theorem u_mul_self (u : ℤˣ) : u * u = 1 := Int.units_mul_self u

theorem u_inv (u : ℤˣ) : u⁻¹ = u := Int.units_inv_eq_self u

def extGrp {d : ℕ} (δ : (Fin d → ℤ) → (Fin d → ℤ) → ℤˣ)
    (hc : ∀ x y z, δ x y * δ (x + y) z = δ x (y + z) * δ y z)
    (hs : ∀ x y, δ x y = δ y x) : CommGroup (ExtT δ) :=
  letI : Mul (ExtT δ) := ⟨fun p q => ((p.1 * q.1 * δ p.2 q.2 : ℤˣ), (p.2 + q.2 : Fin d → ℤ))⟩
  letI : One (ExtT δ) := ⟨((δ 0 0 : ℤˣ), (0 : Fin d → ℤ))⟩
  letI : Inv (ExtT δ) := ⟨fun p => ((δ 0 0 * p.1 * δ (-p.2) p.2 : ℤˣ), (-p.2 : Fin d → ℤ))⟩
  have hn : ∀ z, δ 0 z = δ 0 0 := by
    intro z
    have h := hc 0 0 z
    simp only [zero_add] at h
    exact (mul_right_cancel h).symm
  { Group.ofLeftAxioms
      (fun a b c => by
        show (((a.1 * b.1 * δ a.2 b.2) * c.1 * δ (a.2 + b.2) c.2 : ℤˣ), (a.2 + b.2 + c.2 : Fin d → ℤ))
          = ((a.1 * (b.1 * c.1 * δ b.2 c.2) * δ a.2 (b.2 + c.2) : ℤˣ), (a.2 + (b.2 + c.2) : Fin d → ℤ))
        refine Prod.ext ?_ (add_assoc _ _ _)
        show (a.1 * b.1 * δ a.2 b.2) * c.1 * δ (a.2 + b.2) c.2 = a.1 * (b.1 * c.1 * δ b.2 c.2) * δ a.2 (b.2 + c.2)
        calc (a.1 * b.1 * δ a.2 b.2) * c.1 * δ (a.2 + b.2) c.2
            = a.1 * b.1 * c.1 * (δ a.2 b.2 * δ (a.2 + b.2) c.2) := by ac_rfl
          _ = a.1 * b.1 * c.1 * (δ a.2 (b.2 + c.2) * δ b.2 c.2) := by rw [hc]
          _ = a.1 * (b.1 * c.1 * δ b.2 c.2) * δ a.2 (b.2 + c.2) := by ac_rfl)
      (fun a => by
        show (((δ 0 0 * a.1 * δ 0 a.2 : ℤˣ), (0 + a.2 : Fin d → ℤ))) = a
        refine Prod.ext ?_ (zero_add _)
        show δ 0 0 * a.1 * δ 0 a.2 = a.1
        rw [hn a.2]
        calc δ 0 0 * a.1 * δ 0 0 = a.1 * (δ 0 0 * δ 0 0) := by ac_rfl
          _ = a.1 := by rw [u_mul_self, mul_one])
      (fun a => by
        show (((δ 0 0 * a.1 * δ (-a.2) a.2) * a.1 * δ (-a.2) a.2 : ℤˣ), (-a.2 + a.2 : Fin d → ℤ))
          = ((δ 0 0 : ℤˣ), (0 : Fin d → ℤ))
        refine Prod.ext ?_ (neg_add_cancel _)
        show (δ 0 0 * a.1 * δ (-a.2) a.2) * a.1 * δ (-a.2) a.2 = δ 0 0
        calc (δ 0 0 * a.1 * δ (-a.2) a.2) * a.1 * δ (-a.2) a.2
            = δ 0 0 * (a.1 * a.1) * (δ (-a.2) a.2 * δ (-a.2) a.2) := by ac_rfl
          _ = δ 0 0 := by rw [u_mul_self, u_mul_self, mul_one, mul_one]) with
    mul_comm := fun a b => by
      show (((a.1 * b.1 * δ a.2 b.2 : ℤˣ), (a.2 + b.2 : Fin d → ℤ)))
        = ((b.1 * a.1 * δ b.2 a.2 : ℤˣ), (b.2 + a.2 : Fin d → ℤ))
      refine Prod.ext ?_ (add_comm _ _)
      show a.1 * b.1 * δ a.2 b.2 = b.1 * a.1 * δ b.2 a.2
      rw [hs, mul_comm a.1 b.1] }

theorem cob {d : ℕ} (δ : (Fin d → ℤ) → (Fin d → ℤ) → ℤˣ)
    (hc : ∀ x y z, δ x y * δ (x + y) z = δ x (y + z) * δ y z)
    (hs : ∀ x y, δ x y = δ y x) :
    ∃ f : (Fin d → ℤ) → ℤˣ, ∀ x y, f x * f y * δ x y = f (x + y) := by
  letI : CommGroup (ExtT δ) := extGrp δ hc hs
  have hmul : ∀ p q : ExtT δ, p * q = ((p.1 * q.1 * δ p.2 q.2 : ℤˣ), (p.2 + q.2 : Fin d → ℤ)) :=
    fun p q => rfl
  let π : ExtT δ →* Multiplicative (Fin d → ℤ) :=
    { toFun := fun p => Multiplicative.ofAdd p.2
      map_one' := rfl
      map_mul' := fun p q => by rw [hmul]; rfl }
  let g : Fin d → ExtT δ := fun i => ((1 : ℤˣ), (Pi.single i 1 : Fin d → ℤ))
  let s : (Fin d → ℤ) → ExtT δ := fun x => ∏ i : Fin d, g i ^ (x i)
  have hs2 : ∀ x, (s x).2 = x := by
    intro x
    have h1 : Multiplicative.toAdd (π (s x)) = x := by
      simp only [s, map_prod, map_zpow, toAdd_prod, toAdd_zpow]
      show ∑ i : Fin d, x i • (Pi.single i 1 : Fin d → ℤ) = x
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    exact h1
  have hsadd : ∀ x y, s x * s y = s (x + y) := by
    intro x y
    simp only [s, ← Finset.prod_mul_distrib, ← _root_.zpow_add, Pi.add_apply]
  refine ⟨fun x => (s x).1, fun x y => ?_⟩
  have := congrArg Prod.fst (hsadd x y)
  rw [hmul, hs2, hs2] at this
  exact this

end OMA.X224w6E

namespace OMA.X224w6E

theorem uniq {d : ℕ} (B : Fin d → Fin d → ℤ) (ε₁ ε₂ : CommutatorCocycle B) :
    AreCohomologous ε₁ ε₂ := by
  let δ : (Fin d → ℤ) → (Fin d → ℤ) → ℤˣ := fun x y => ε₂.toFun x y * ε₁.toFun x y
  have hc : ∀ x y z, δ x y * δ (x + y) z = δ x (y + z) * δ y z := by
    intro x y z
    calc δ x y * δ (x + y) z
        = (ε₂.toFun x y * ε₂.toFun (x + y) z) * (ε₁.toFun x y * ε₁.toFun (x + y) z) := by
          simp only [δ]; ac_rfl
      _ = (ε₂.toFun x (y + z) * ε₂.toFun y z) * (ε₁.toFun x (y + z) * ε₁.toFun y z) := by
          rw [ε₁.cocycle, ε₂.cocycle]
      _ = δ x (y + z) * δ y z := by simp only [δ]; ac_rfl
  have hs : ∀ x y, δ x y = δ y x := by
    intro x y
    have h1 := ε₁.comm x y
    have h2 := ε₂.comm x y
    rw [u_inv] at h1 h2
    have h3 : (ε₂.toFun x y * ε₁.toFun x y) * (ε₂.toFun y x * ε₁.toFun y x) = 1 := by
      calc (ε₂.toFun x y * ε₁.toFun x y) * (ε₂.toFun y x * ε₁.toFun y x)
          = (ε₂.toFun x y * ε₂.toFun y x) * (ε₁.toFun x y * ε₁.toFun y x) := by ac_rfl
        _ = 1 := by rw [h1, h2, u_mul_self]
    have h4 := eq_inv_of_mul_eq_one_left h3
    rw [u_inv] at h4
    exact h4
  obtain ⟨f, hf⟩ := cob δ hc hs
  refine ⟨f, fun x y => ?_⟩
  rw [u_inv, ← hf]
  simp only [δ]
  calc ε₂.toFun x y = ε₂.toFun x y * (f x * f x) * (f y * f y) * (ε₁.toFun x y * ε₁.toFun x y) := by
        simp only [u_mul_self, mul_one]
    _ = f x * f y * (f x * f y * (ε₂.toFun x y * ε₁.toFun x y)) * ε₁.toFun x y := by ac_rfl

theorem odd_sq (z : ℤ) (h : z % 2 = 1) : 8 ∣ z * z - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k + 1 := ⟨z / 2, by omega⟩
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by linear_combination 4 * hm⟩

theorem even_sq (z : ℤ) (h : z % 2 = 0) : 8 ∣ z * z - 2 * z := by
  obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k := ⟨z / 2, by omega⟩
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self (k - 1)
  exact ⟨m, by linear_combination 4 * hm⟩

theorem even8 {n : ℕ} (v : Fin n → ℤ) (p : ℤ) (hp : ∀ i, v i % 2 = p)
    (hs : (∑ i : Fin n, v i) % 4 = 0) (hn : 8 ∣ (n : ℤ)) : 8 ∣ dotZ v v := by
  unfold dotZ
  rcases Nat.eq_zero_or_pos n with hz | hz
  · subst hz; simp
  have hp01 : p = 0 ∨ p = 1 := by
    have := hp ⟨0, hz⟩
    omega
  rcases hp01 with h0 | h1
  · have e : ∑ i : Fin n, v i * v i = ∑ i : Fin n, (v i * v i - 2 * v i) + 2 * ∑ i : Fin n, v i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e]
    refine dvd_add (Finset.dvd_sum (fun i _ => even_sq _ (by rw [hp i, h0]))) ?_
    omega
  · have e : ∑ i : Fin n, v i * v i = ∑ i : Fin n, (v i * v i - 1) + (n : ℤ) := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [e]
    exact dvd_add (Finset.dvd_sum (fun i _ => odd_sq _ (by rw [hp i, h1]))) hn

theorem dot_add {n : ℕ} (u v : Fin n → ℤ) :
    dotZ (u + v) (u + v) = dotZ u u + 2 * dotZ u v + dotZ v v := by
  unfold dotZ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply]; ring)

theorem int4 {n : ℕ} (u v : Fin n → ℤ) (p q : ℤ) (hp : ∀ i, u i % 2 = p) (hq : ∀ i, v i % 2 = q)
    (hsu : (∑ i : Fin n, u i) % 4 = 0) (hsv : (∑ i : Fin n, v i) % 4 = 0) (hn : 8 ∣ (n : ℤ)) :
    4 ∣ dotZ u v := by
  have h1 := even8 u p hp hsu hn
  have h2 := even8 v q hq hsv hn
  have h3 := even8 (u + v) ((p + q) % 2) (fun i => by simp only [Pi.add_apply]; have := hp i; have := hq i; omega)
    (by simp only [Pi.add_apply, Finset.sum_add_distrib]; omega) hn
  rw [dot_add] at h3
  omega

theorem memD (v : Fin 16 → ℤ) (h : IsInD16Plus v) : ∀ i, v i % 2 = v 0 % 2 := h.1
theorem memE (v : Fin 8 → ℤ) (h : IsInE8 v) : ∀ i, v i % 2 = v 0 % 2 := h.1

theorem lat_int :
    (∀ u v, IsInD16Plus u → IsInD16Plus v → 4 ∣ dotZ u v) ∧
    (∀ v, IsInD16Plus v → 8 ∣ dotZ v v) ∧
    (∀ u v, IsInE8Sum u → IsInE8Sum v → 4 ∣ (dotZ u.1 v.1 + dotZ u.2 v.2)) ∧
    (∀ v, IsInE8Sum v → 8 ∣ (dotZ v.1 v.1 + dotZ v.2 v.2)) := by
  refine ⟨fun u v hu hv => int4 u v _ _ hu.1 hv.1 hu.2 hv.2 (by norm_num),
    fun v hv => even8 v _ hv.1 hv.2 (by norm_num),
    fun u v hu hv => dvd_add (int4 _ _ _ _ hu.1.1 hv.1.1 hu.1.2 hv.1.2 (by norm_num))
      (int4 _ _ _ _ hu.2.1 hv.2.1 hu.2.2 hv.2.2 (by norm_num)),
    fun v hv => dvd_add (even8 _ _ hv.1.1 hv.1.2 (by norm_num)) (even8 _ _ hv.2.1 hv.2.2 (by norm_num))⟩

def wv {n : ℕ} (a m : Fin n) : Fin n → ℤ := fun i => if i = a ∨ i = m then 2 else 0

theorem wv_split {n : ℕ} (a m : Fin n) (h : a ≠ m) (i : Fin n) :
    wv a m i = (if a = i then 2 else 0) + (if m = i then 2 else 0) := by
  unfold wv
  by_cases ha : i = a
  · subst ha; simp [h, Ne.symm h]
  · by_cases hm : i = m
    · subst hm; simp [ha, Ne.symm ha]
    · simp [ha, hm, Ne.symm ha, Ne.symm hm]

theorem dot_wv {n : ℕ} (u : Fin n → ℤ) (a m : Fin n) (h : a ≠ m) :
    dotZ u (wv a m) = 2 * u a + 2 * u m := by
  unfold dotZ
  simp only [wv_split a m h, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem dot_comm {n : ℕ} (u v : Fin n → ℤ) : dotZ u v = dotZ v u := by
  unfold dotZ; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem sum_wv {n : ℕ} (a m : Fin n) (h : a ≠ m) : ∑ i : Fin n, wv a m i = 4 := by
  simp only [wv_split a m h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  norm_num

theorem par_wv {n : ℕ} (a m : Fin n) (i j : Fin n) : wv a m i % 2 = wv a m j % 2 := by
  unfold wv; split_ifs <;> norm_num

theorem wv_val {n : ℕ} (a m : Fin n) (i : Fin n) : 0 ≤ wv a m i ∧ wv a m i ≤ 2 := by
  unfold wv; split_ifs <;> norm_num

theorem root_wv (a m : Fin 16) (h : a ≠ m) : IsRootD16Plus (wv a m) := by
  refine ⟨⟨fun i => par_wv a m i 0, by rw [sum_wv a m h]; norm_num⟩, ?_⟩
  rw [dot_wv _ a m h]
  unfold wv; simp [h]

theorem sum_ge {n : ℕ} (f : Fin n → ℤ) (c : ℤ) (h : ∀ i, c ≤ f i) : (n : ℤ) * c ≤ ∑ i, f i := by
  have := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => h i)
  simpa using this

theorem rootD_even (r : Fin 16 → ℤ) (hr : IsRootD16Plus r) : ∀ i, r i % 2 = 0 := by
  obtain ⟨⟨hp, _⟩, hd⟩ := hr
  by_contra hne
  push_neg at hne
  obtain ⟨i0, hi0⟩ := hne
  have h1 : ∀ i, r i % 2 = 1 := fun i => by have := hp i; have := hp i0; omega
  have h2 : ∀ i, (1 : ℤ) ≤ r i * r i := by
    intro i
    have := h1 i
    have hne : r i ≠ 0 := by intro h; rw [h] at this; norm_num at this
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  have := sum_ge _ _ h2
  unfold dotZ at hd
  push_cast at this
  omega

theorem sq_ge4 (z : ℤ) (h : z % 2 = 0) (hz : z ≠ 0) : 4 ≤ z * z := by
  obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k := ⟨z / 2, by omega⟩
  have : k ≠ 0 := by rintro rfl; simp at hz
  rcases lt_or_gt_of_ne this with h | h <;> nlinarith

theorem fresh (r s : Fin 16 → ℤ) (hr : IsRootD16Plus r) (hs : IsRootD16Plus s) :
    ∃ m, r m = 0 ∧ s m = 0 := by
  by_contra hne
  push_neg at hne
  have h2 : ∀ i, (4 : ℤ) ≤ r i * r i + s i * s i := by
    intro i
    have h1 := rootD_even r hr i
    have h2 := rootD_even s hs i
    have hr0 := mul_self_nonneg (r i)
    have hs0 := mul_self_nonneg (s i)
    by_cases h : r i = 0
    · have := sq_ge4 (s i) h2 (hne i h); linarith
    · have := sq_ge4 (r i) h1 h; linarith
  have := sum_ge _ _ h2
  rw [Finset.sum_add_distrib] at this
  have e1 := hr.2
  have e2 := hs.2
  unfold dotZ at e1 e2
  push_cast at this
  omega

theorem nz (r : Fin 16 → ℤ) (hr : IsRootD16Plus r) : ∃ a, r a ≠ 0 := by
  by_contra hne
  push_neg at hne
  have := hr.2
  unfold dotZ at this
  simp [hne] at this

theorem d16_conn (r₁ r₂ : Fin 16 → ℤ) (h1 : IsRootD16Plus r₁) (h2 : IsRootD16Plus r₂) :
    RootPath IsRootD16Plus ipD16Plus r₁ r₂ := by
  obtain ⟨m, hm1, hm2⟩ := fresh r₁ r₂ h1 h2
  obtain ⟨a, ha⟩ := nz r₁ h1
  obtain ⟨c, hc⟩ := nz r₂ h2
  have ham : a ≠ m := by rintro rfl; exact ha hm1
  have hcm : c ≠ m := by rintro rfl; exact hc hm2
  have ea := rootD_even r₁ h1 a
  have ec := rootD_even r₂ h2 c
  have p1 : RootPath IsRootD16Plus ipD16Plus r₁ (wv a m) := by
    refine RootPath.step (RootPath.refl h1) (root_wv a m ham) ?_
    unfold ipD16Plus
    rw [dot_wv _ a m ham, hm1]
    omega
  have p2 : RootPath IsRootD16Plus ipD16Plus r₁ (wv c m) := by
    refine RootPath.step p1 (root_wv c m hcm) ?_
    unfold ipD16Plus
    rw [dot_wv _ c m hcm]
    have hmm : wv a m m = 2 := by unfold wv; simp
    have := wv_val a m c
    rw [hmm]
    omega
  refine RootPath.step p2 h2 ?_
  unfold ipD16Plus
  rw [dot_comm, dot_wv _ c m hcm, hm2]
  omega

theorem dot_zero_l {n : ℕ} (v : Fin n → ℤ) : dotZ 0 v = 0 := by unfold dotZ; simp

theorem dot_self_zero {n : ℕ} (v : Fin n → ℤ) (h : dotZ v v = 0) : v = 0 := by
  unfold dotZ at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))] at h
  funext i
  have := h i (Finset.mem_univ _)
  simpa using this

theorem dot_self_nonneg {n : ℕ} (v : Fin n → ℤ) : 0 ≤ dotZ v v := by
  unfold dotZ
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

theorem e8_inv (x y : (Fin 8 → ℤ) × (Fin 8 → ℤ)) (h : RootPath IsRootE8Sum ipE8Sum x y) :
    x.2 = 0 → y.2 = 0 := by
  induction h with
  | refl hx => exact id
  | step hxy hz hne ih =>
    intro hx
    rename_i y0 z0
    have hy := ih hx
    obtain ⟨⟨hz1, hz2⟩, hzd⟩ := hz
    have d1 := even8 _ _ hz1.1 hz1.2 (by norm_num)
    have d2 := even8 _ _ hz2.1 hz2.2 (by norm_num)
    have n1 := dot_self_nonneg z0.1
    have n2 := dot_self_nonneg z0.2
    by_cases hz0 : dotZ z0.2 z0.2 = 0
    · exact dot_self_zero _ hz0
    · exfalso
      have hq : dotZ z0.1 z0.1 = 0 := by omega
      have hz10 := dot_self_zero _ hq
      apply hne
      unfold ipE8Sum
      rw [hy, hz10, dot_zero_l, dot_comm, dot_zero_l]
      norm_num

def e8r1 : (Fin 8 → ℤ) × (Fin 8 → ℤ) := (wv 0 1, 0)
def e8r2 : (Fin 8 → ℤ) × (Fin 8 → ℤ) := (0, wv 0 1)

theorem e8_mem_w : IsInE8 (wv (0 : Fin 8) 1) :=
  ⟨fun i => par_wv _ _ i 0, by rw [sum_wv _ _ (by decide)]; norm_num⟩

theorem e8_mem_0 : IsInE8 (0 : Fin 8 → ℤ) := ⟨fun i => by simp, by simp⟩

theorem e8_dw : dotZ (wv (0 : Fin 8) 1) (wv 0 1) = 8 := by
  rw [dot_wv _ _ _ (by decide)]; unfold wv; simp

theorem e8_root1 : IsRootE8Sum e8r1 :=
  ⟨⟨e8_mem_w, e8_mem_0⟩, by simp only [e8r1]; rw [e8_dw, dot_zero_l]; norm_num⟩

theorem e8_root2 : IsRootE8Sum e8r2 :=
  ⟨⟨e8_mem_0, e8_mem_w⟩, by simp only [e8r2]; rw [e8_dw, dot_zero_l]; norm_num⟩

theorem e8_disc : ¬ RootPath IsRootE8Sum ipE8Sum e8r1 e8r2 := by
  intro h
  have := e8_inv _ _ h rfl
  have h2 : (e8r2.2) 0 = 2 := by simp [e8r2, wv]
  rw [this] at h2
  simp at h2

theorem path_end {α : Type*} {R : α → Prop} {ip : α → α → ℤ} {x y : α}
    (h : RootPath R ip x y) : R y := by
  cases h with
  | refl hx => exact hx
  | step _ hz _ => exact hz

theorem iso_empty : IsEmpty IsIsometryE8SumD16Plus := by
  refine ⟨fun F => ?_⟩
  have rinv : ∀ w, IsRootD16Plus w → IsRootE8Sum (F.invFun w) := by
    intro w hw
    have hm := F.inv_mem w hw.1
    refine ⟨hm, ?_⟩
    have h1 := F.map_ip _ _ hm hm
    rw [F.right_inv w hw.1] at h1
    unfold ipD16Plus ipE8Sum at h1
    rw [hw.2] at h1
    have h8 := lat_int.2.2.2 _ hm
    omega
  have rfwd : ∀ v, IsRootE8Sum v → IsRootD16Plus (F.toFun v) := by
    intro v hv
    have hm := F.map_mem v hv.1
    refine ⟨hm, ?_⟩
    have h1 := F.map_ip _ _ hv.1 hv.1
    unfold ipD16Plus ipE8Sum at h1
    rw [hv.2] at h1
    have h8 := lat_int.2.1 _ hm
    omega
  have pull : ∀ x y, RootPath IsRootD16Plus ipD16Plus x y →
      RootPath IsRootE8Sum ipE8Sum (F.invFun x) (F.invFun y) := by
    intro x y h
    induction h with
    | refl hx => exact RootPath.refl (rinv _ hx)
    | step hxy hz hne ih =>
      rename_i y0 z0
      have hy := path_end hxy
      refine RootPath.step ih (rinv _ hz) ?_
      rw [← F.map_ip _ _ (F.inv_mem _ hy.1) (F.inv_mem _ hz.1), F.right_inv _ hy.1,
        F.right_inv _ hz.1]
      exact hne
  have p := pull _ _ (d16_conn _ _ (rfwd _ e8_root1) (rfwd _ e8_root2))
  rw [F.left_inv _ e8_root1.1, F.left_inv _ e8_root2.1] at p
  exact e8_disc p

end OMA.X224w6E

theorem OMA.solution : type_of% @OMA.S_mo_511040.main := by
  refine ⟨fun B hB => OMA.X224w6E.even_iff B hB, OMA.X224w6E.odd_part,
    fun B hB hP => ⟨OMA.X224w6E.pd_bound B hB hP, OMA.X224w6E.shell B hB hP⟩,
    OMA.X224w6E.hyp_part,
    fun B hB hE => ⟨⟨OMA.X224w6E.epsC B hB hE⟩, fun e1 e2 => OMA.X224w6E.uniq B e1 e2⟩,
    OMA.X224w6E.lat_int.1, OMA.X224w6E.lat_int.2.1, OMA.X224w6E.lat_int.2.2.1,
    OMA.X224w6E.lat_int.2.2.2, OMA.X224w6E.d16_conn,
    ⟨OMA.X224w6E.e8r1, OMA.X224w6E.e8r2, OMA.X224w6E.e8_root1, OMA.X224w6E.e8_root2,
      OMA.X224w6E.e8_disc⟩, OMA.X224w6E.iso_empty⟩
