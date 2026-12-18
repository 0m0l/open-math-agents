import OMAStatements.S_mo_199981
import Mathlib

namespace M199981
open CongruenceSubgroup Matrix
open scoped Pointwise MatrixGroups

def mA : SL(2, ℤ) := ⟨!![1, 2; 0, 1], by norm_num [Matrix.det_fin_two]⟩
def mB : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by norm_num [Matrix.det_fin_two]⟩

lemma mA_mem : mA ∈ Gamma 2 := by
  rw [Gamma_mem]; simp [mA]; decide
lemma mB_mem : mB ∈ Gamma 2 := by
  rw [Gamma_mem]; simp [mB]; decide

def gA : Gamma 2 := ⟨mA, mA_mem⟩
def gB : Gamma 2 := ⟨mB, mB_mem⟩

def gens : Fin 2 → Gamma 2 := ![gA, gB]

def ι : FreeGroup (Fin 2) →* Gamma 2 := FreeGroup.lift gens

lemma par (M : Gamma 2) : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 % 2 = 1 ∧
    (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 % 2 = 0 := by
  have h := (Gamma_mem.1 M.2)
  obtain ⟨h1, -, h3, -⟩ := h
  constructor
  · have := (ZMod.intCast_eq_intCast_iff' _ 1 2).1 (by simpa using h1)
    simpa using this
  · exact (ZMod.intCast_eq_intCast_iff' _ 0 2).1 (by simpa using h3)

def ent (M : Gamma 2) (i : Fin 2) : ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ) i 0

def XA : Set (Gamma 2) := {M | (ent M 0 > ent M 1 ∧ ent M 1 ≥ 0) ∨ (ent M 0 < ent M 1 ∧ ent M 1 ≤ 0)}
def YA : Set (Gamma 2) := {M | (ent M 1 > 0 ∧ ent M 0 < - ent M 1) ∨ (ent M 1 < 0 ∧ ent M 0 > - ent M 1)}
def XB : Set (Gamma 2) := {M | (ent M 0 > 0 ∧ ent M 1 > ent M 0) ∨ (ent M 0 < 0 ∧ ent M 1 < ent M 0)}
def YB : Set (Gamma 2) := {M | (ent M 0 > 0 ∧ ent M 1 < - ent M 0) ∨ (ent M 0 < 0 ∧ ent M 1 > - ent M 0)}

lemma gAi : ((gA⁻¹ : Gamma 2) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -2; 0, 1] := by
  rw [Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv]
  change Matrix.adjugate !![1, 2; 0, 1] = _
  rw [Matrix.adjugate_fin_two]; simp
lemma gBi : ((gB⁻¹ : Gamma 2) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -2, 1] := by
  rw [Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv]
  change Matrix.adjugate !![1, 0; 2, 1] = _
  rw [Matrix.adjugate_fin_two]; simp

lemma coe_mul' (g M : Gamma 2) : ((g * M : Gamma 2) : Matrix (Fin 2) (Fin 2) ℤ) =
    (g : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ) := rfl
lemma gA_val : ((gA : Gamma 2) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 0, 1] := rfl
lemma gB_val : ((gB : Gamma 2) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := rfl

lemma entA (M : Gamma 2) : ent (gA * M) 0 = ent M 0 + 2 * ent M 1 ∧ ent (gA * M) 1 = ent M 1 := by
  simp only [ent, coe_mul', gA_val]; simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma entAi (M : Gamma 2) : ent (gA⁻¹ * M) 0 = ent M 0 - 2 * ent M 1 ∧ ent (gA⁻¹ * M) 1 = ent M 1 := by
  simp only [ent, coe_mul', gAi]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
lemma entB (M : Gamma 2) : ent (gB * M) 0 = ent M 0 ∧ ent (gB * M) 1 = 2 * ent M 0 + ent M 1 := by
  simp only [ent, coe_mul', gB_val]; simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma entBi (M : Gamma 2) : ent (gB⁻¹ * M) 0 = ent M 0 ∧ ent (gB⁻¹ * M) 1 = - 2 * ent M 0 + ent M 1 := by
  simp only [ent, coe_mul', gBi]; simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma d1 : Disjoint XA XB := Set.disjoint_left.2 fun M h1 h2 => by
  simp only [XA, XB, Set.mem_setOf_eq] at h1 h2; omega
lemma d2 : Disjoint YA YB := Set.disjoint_left.2 fun M h1 h2 => by
  simp only [YA, YB, Set.mem_setOf_eq] at h1 h2; omega
lemma d3 : Disjoint XA YA := Set.disjoint_left.2 fun M h1 h2 => by
  simp only [XA, YA, Set.mem_setOf_eq] at h1 h2; omega
lemma d4 : Disjoint XA YB := Set.disjoint_left.2 fun M h1 h2 => by
  simp only [XA, YB, Set.mem_setOf_eq] at h1 h2; omega
lemma d5 : Disjoint XB YA := Set.disjoint_left.2 fun M h1 h2 => by
  simp only [XB, YA, Set.mem_setOf_eq] at h1 h2; omega
lemma d6 : Disjoint XB YB := Set.disjoint_left.2 fun M h1 h2 => by
  simp only [XB, YB, Set.mem_setOf_eq] at h1 h2; omega

lemma par' (M : Gamma 2) : ent M 0 % 2 = 1 ∧ ent M 1 % 2 = 0 := par M

lemma disj (S T : Set (Gamma 2)) (h : ∀ M, M ∈ S → M ∈ T → False) : Disjoint S T :=
  Set.disjoint_left.2 h

lemma ι_inj : Function.Injective ι := by
  have hX : ∀ i, gens i • (![YA, YB] i)ᶜ ⊆ ![XA, XB] i := by
    intro i
    fin_cases i
    · rintro _ ⟨M, hM, rfl⟩
      change gA * M ∈ XA
      change M ∉ YA at hM
      have h1 := entA M; have h2 := par' M
      simp only [YA, XA, Set.mem_setOf_eq] at hM ⊢
      rw [h1.1, h1.2]; omega
    · rintro _ ⟨M, hM, rfl⟩
      change gB * M ∈ XB
      change M ∉ YB at hM
      have h1 := entB M; have h2 := par' M
      simp only [YB, XB, Set.mem_setOf_eq] at hM ⊢
      rw [h1.1, h1.2]; omega
  have hY : ∀ i, gens⁻¹ i • (![XA, XB] i)ᶜ ⊆ ![YA, YB] i := by
    intro i
    fin_cases i
    · rintro _ ⟨M, hM, rfl⟩
      change gA⁻¹ * M ∈ YA
      change M ∉ XA at hM
      have h1 := entAi M; have h2 := par' M
      simp only [YA, XA, Set.mem_setOf_eq] at hM ⊢
      rw [h1.1, h1.2]; omega
    · rintro _ ⟨M, hM, rfl⟩
      change gB⁻¹ * M ∈ YB
      change M ∉ XB at hM
      have h1 := entBi M; have h2 := par' M
      simp only [YB, XB, Set.mem_setOf_eq] at hM ⊢
      rw [h1.1, h1.2]; omega
  refine FreeGroup.injective_lift_of_ping_pong gens ![XA, XB] ![YA, YB] ?_ ?_ ?_ ?_ hX hY
  · intro i
    fin_cases i
    · exact ⟨1, by simp [XA, ent]⟩
    · exact ⟨gB, by simp [XB, ent, gB, mB]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact d1
    · exact d1.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact d2
    · exact d2.symm
  · intro i j
    fin_cases i <;> fin_cases j
    · exact d3
    · exact d4
    · exact d5
    · exact d6

def E (M : Gamma 2) (i j : Fin 2) : ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ) i j

lemma mulE (g M : Gamma 2) (i j : Fin 2) :
    E (g * M) i j = E g i 0 * E M 0 j + E g i 1 * E M 1 j := by
  simp [E, coe_mul', Matrix.mul_apply, Fin.sum_univ_two]

lemma det_E (M : Gamma 2) : E M 0 0 * E M 1 1 - E M 0 1 * E M 1 0 = 1 := by
  have := M.1.2; rw [Matrix.det_fin_two] at this; exact this

lemma par2 (M : Gamma 2) : E M 0 0 % 2 = 1 ∧ E M 1 0 % 2 = 0 := par M

lemma par3 (M : Gamma 2) : E M 0 1 % 2 = 0 := by
  obtain ⟨-, h2, -, -⟩ := (Gamma_mem.1 M.2)
  show (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 % 2 = 0
  exact (ZMod.intCast_eq_intCast_iff' _ 0 2).1 (by simpa using h2)

lemma ext' (M N : Gamma 2) (h : ∀ i j, E M i j = E N i j) : M = N :=
  Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ h)

def mZ : SL(2, ℤ) := ⟨!![-1, 0; 0, -1], by norm_num [Matrix.det_fin_two]⟩
lemma mZ_mem : mZ ∈ Gamma 2 := by
  rw [Gamma_mem]; simp [mZ]; try decide
def zz : Gamma 2 := ⟨mZ, mZ_mem⟩

lemma eA : E gA 0 0 = 1 ∧ E gA 0 1 = 2 ∧ E gA 1 0 = 0 ∧ E gA 1 1 = 1 := by
  simp [E, gA_val]
lemma eAi : E gA⁻¹ 0 0 = 1 ∧ E gA⁻¹ 0 1 = -2 ∧ E gA⁻¹ 1 0 = 0 ∧ E gA⁻¹ 1 1 = 1 := by
  unfold E; rw [gAi]; simp
lemma eB : E gB 0 0 = 1 ∧ E gB 0 1 = 0 ∧ E gB 1 0 = 2 ∧ E gB 1 1 = 1 := by
  simp [E, gB_val]
lemma eBi : E gB⁻¹ 0 0 = 1 ∧ E gB⁻¹ 0 1 = 0 ∧ E gB⁻¹ 1 0 = -2 ∧ E gB⁻¹ 1 1 = 1 := by
  unfold E; rw [gBi]; simp
lemma eZ : E zz 0 0 = -1 ∧ E zz 0 1 = 0 ∧ E zz 1 0 = 0 ∧ E zz 1 1 = -1 := by
  simp [E, zz, mZ]
lemma e1 : E 1 0 0 = 1 ∧ E 1 0 1 = 0 ∧ E 1 1 0 = 0 ∧ E 1 1 1 = 1 := by
  simp [E]

lemma zc (g : Gamma 2) : g * zz = zz * g := by
  obtain ⟨z1, z2, z3, z4⟩ := eZ
  apply ext'
  intro i j
  rw [mulE, mulE]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, z1, z2, z3, z4] <;> ring

lemma ιA : ι (FreeGroup.of 0) = gA := by simp [ι, gens]
lemma ιB : ι (FreeGroup.of 1) = gB := by simp [ι, gens]

def P4 (g : Gamma 2) : Prop := ∃ p q r s : ℤ, E g 0 0 = 4 * p + 1 ∧ E g 0 1 = 2 * q ∧
  E g 1 0 = 2 * r ∧ E g 1 1 = 4 * s + 1

lemma P4_mul {g h : Gamma 2} (hg : P4 g) (hh : P4 h) : P4 (g * h) := by
  obtain ⟨p, q, r, s, h1, h2, h3, h4⟩ := hg
  obtain ⟨p', q', r', s', h1', h2', h3', h4'⟩ := hh
  refine ⟨4*p*p'+p+p'+q*r', (4*p+1)*q' + q*(4*s'+1), r*(4*p'+1) + (4*s+1)*r',
    4*s*s'+s+s'+r*q', ?_, ?_, ?_, ?_⟩ <;>
  rw [mulE] <;> simp only [h1, h2, h3, h4, h1', h2', h3', h4'] <;> ring

lemma P4_of (g : Gamma 2) (a b c d : ℤ)
    (hg : E g 0 0 = a ∧ E g 0 1 = b ∧ E g 1 0 = c ∧ E g 1 1 = d)
    (ha : a = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d = 1) : P4 g := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  exact ⟨0, b / 2, c / 2, 0, by omega, by omega, by omega, by omega⟩

lemma P4_gen (x : Fin 2) : P4 (ι (FreeGroup.of x)) ∧ P4 (ι (FreeGroup.of x))⁻¹ := by
  fin_cases x
  · exact (show P4 (ι (FreeGroup.of 0)) ∧ P4 (ι (FreeGroup.of 0))⁻¹ by
      rw [ιA]; exact ⟨P4_of _ _ _ _ _ eA rfl (by norm_num) (by norm_num) rfl,
        P4_of _ _ _ _ _ eAi rfl (by norm_num) (by norm_num) rfl⟩)
  · exact (show P4 (ι (FreeGroup.of 1)) ∧ P4 (ι (FreeGroup.of 1))⁻¹ by
      rw [ιB]; exact ⟨P4_of _ _ _ _ _ eB rfl (by norm_num) (by norm_num) rfl,
        P4_of _ _ _ _ _ eBi rfl (by norm_num) (by norm_num) rfl⟩)

lemma P4_ι (w : FreeGroup (Fin 2)) : P4 (ι w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact P4_of _ _ _ _ _ e1 rfl (by norm_num) (by norm_num) rfl
  | of x => exact (P4_gen x).1
  | inv_of x _ => rw [map_inv]; exact (P4_gen x).2
  | mul x y hx hy => rw [map_mul]; exact P4_mul hx hy

lemma zz_not (w : FreeGroup (Fin 2)) : ι w ≠ zz := by
  intro h
  obtain ⟨p, -, -, -, h1, -⟩ := P4_ι w
  rw [h, eZ.1] at h1
  omega

lemma step (u : FreeGroup (Fin 2)) (M : Gamma 2)
    (h : ∃ w, ι u * M = ι w ∨ ι u * M = zz * ι w) : ∃ w, M = ι w ∨ M = zz * ι w := by
  obtain ⟨w, h | h⟩ := h
  · exact ⟨u⁻¹ * w, Or.inl (by rw [map_mul, ← h, map_inv]; group)⟩
  · refine ⟨u⁻¹ * w, Or.inr ?_⟩
    rw [map_mul, map_inv, ← mul_assoc, ← zc, mul_assoc, ← h]; group

lemma mulGen (g M : Gamma 2) (a b c d : ℤ)
    (hg : E g 0 0 = a ∧ E g 0 1 = b ∧ E g 1 0 = c ∧ E g 1 1 = d) :
    E (g * M) 0 0 = a * E M 0 0 + b * E M 1 0 ∧ E (g * M) 0 1 = a * E M 0 1 + b * E M 1 1 ∧
    E (g * M) 1 0 = c * E M 0 0 + d * E M 1 0 ∧ E (g * M) 1 1 = c * E M 0 1 + d * E M 1 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mulE] <;> simp only [h1, h2, h3, h4]

lemma base (m : ℕ) : ∀ M : Gamma 2, E M 1 0 = 0 → (E M 0 1).natAbs ≤ m →
    ∃ w, M = ι w ∨ M = zz * ι w := by
  induction m with
  | zero =>
    intro M hc hb
    have hd := det_E M
    have hb0 : E M 0 1 = 0 := by omega
    rw [hc, hb0] at hd
    have hd' : E M 0 0 * E M 1 1 = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨1, Or.inl (ext' _ _ ?_)⟩
      rw [map_one]
      obtain ⟨o1, o2, o3, o4⟩ := e1
      intro i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> omega
    · refine ⟨1, Or.inr (ext' _ _ ?_)⟩
      rw [map_one, mul_one]
      obtain ⟨o1, o2, o3, o4⟩ := eZ
      intro i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> omega
  | succ m ih =>
    intro M hc hb
    by_cases hb' : (E M 0 1).natAbs ≤ m
    · exact ih M hc hb'
    have hd := det_E M
    rw [hc] at hd
    have hd' : E M 0 0 * E M 1 1 = 1 := by linarith
    have pb := par3 M
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hpos : 0 < E M 0 1
      · apply step (FreeGroup.of 0)⁻¹ M
        rw [map_inv, ιA]
        obtain ⟨k1, k2, k3, k4⟩ := mulGen gA⁻¹ M _ _ _ _ eAi
        exact ih _ (by rw [k3, hc]; ring) (by rw [k2, h2]; omega)
      · apply step (FreeGroup.of 0) M
        rw [ιA]
        obtain ⟨k1, k2, k3, k4⟩ := mulGen gA M _ _ _ _ eA
        exact ih _ (by rw [k3, hc]; ring) (by rw [k2, h2]; omega)
    · by_cases hpos : 0 < E M 0 1
      · apply step (FreeGroup.of 0) M
        rw [ιA]
        obtain ⟨k1, k2, k3, k4⟩ := mulGen gA M _ _ _ _ eA
        exact ih _ (by rw [k3, hc]; ring) (by rw [k2, h2]; omega)
      · apply step (FreeGroup.of 0)⁻¹ M
        rw [map_inv, ιA]
        obtain ⟨k1, k2, k3, k4⟩ := mulGen gA⁻¹ M _ _ _ _ eAi
        exact ih _ (by rw [k3, hc]; ring) (by rw [k2, h2]; omega)

lemma desc (n : ℕ) : ∀ M : Gamma 2, (E M 0 0).natAbs + (E M 1 0).natAbs ≤ n →
    ∃ w, M = ι w ∨ M = zz * ι w := by
  induction n with
  | zero => intro M h; have := par2 M; omega
  | succ n ih =>
    intro M h
    by_cases hc : E M 1 0 = 0
    · exact base _ M hc le_rfl
    have pa := par2 M
    by_cases hlt : (E M 0 0).natAbs < (E M 1 0).natAbs
    · by_cases hs : (0 < E M 0 0 ∧ 0 < E M 1 0) ∨ (E M 0 0 < 0 ∧ E M 1 0 < 0)
      · apply step (FreeGroup.of 1)⁻¹ M
        rw [map_inv, ιB]
        obtain ⟨k1, k2, k3, k4⟩ := mulGen gB⁻¹ M _ _ _ _ eBi
        exact ih _ (by rw [k1, k3]; omega)
      · apply step (FreeGroup.of 1) M
        rw [ιB]
        obtain ⟨k1, k2, k3, k4⟩ := mulGen gB M _ _ _ _ eB
        exact ih _ (by rw [k1, k3]; omega)
    · by_cases hs : (0 < E M 0 0 ∧ 0 < E M 1 0) ∨ (E M 0 0 < 0 ∧ E M 1 0 < 0)
      · apply step (FreeGroup.of 0)⁻¹ M
        rw [map_inv, ιA]
        obtain ⟨k1, k2, k3, k4⟩ := mulGen gA⁻¹ M _ _ _ _ eAi
        exact ih _ (by rw [k1, k3]; omega)
      · apply step (FreeGroup.of 0) M
        rw [ιA]
        obtain ⟨k1, k2, k3, k4⟩ := mulGen gA M _ _ _ _ eA
        exact ih _ (by rw [k1, k3]; omega)

lemma decomp (M : Gamma 2) : ∃ w, M = ι w ∨ M = zz * ι w := desc _ M le_rfl

def K : Subgroup (Gamma 2) := Subgroup.zpowers zz

lemma zz_sq : zz * zz = 1 := by
  obtain ⟨z1, z2, z3, z4⟩ := eZ
  obtain ⟨o1, o2, o3, o4⟩ := e1
  apply ext'; intro i j; rw [mulE]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, z1, z2, z3, z4, o1, o2, o3, o4] <;> norm_num

lemma K_cases (k : K) : (k : Gamma 2) = 1 ∨ (k : Gamma 2) = zz := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 k.2
  rw [← hn]
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · left; rw [_root_.zpow_mul, zpow_two, zz_sq, _root_.one_zpow]
  · right; rw [_root_.zpow_add_one, _root_.zpow_mul, zpow_two, zz_sq, _root_.one_zpow, one_mul]

def j : FreeGroup (Fin 2) × K →* Gamma 2 :=
  MonoidHom.noncommCoprod ι K.subtype (fun m n => by
    rcases K_cases n with h | h
    · show Commute (ι m) (n : Gamma 2); rw [h]; exact Commute.one_right _
    · show Commute (ι m) (n : Gamma 2); rw [h]; exact zc (ι m))

lemma j_apply (w : FreeGroup (Fin 2)) (k : K) : j (w, k) = ι w * k := rfl

lemma j_inj : Function.Injective j := by
  rw [injective_iff_map_eq_one]
  rintro ⟨w, k⟩ h
  rw [j_apply] at h
  rcases K_cases k with hk | hk
  · rw [hk, mul_one, ← map_one ι] at h
    exact Prod.ext (ι_inj h) (Subtype.ext hk)
  · exfalso
    rw [hk] at h
    apply zz_not w
    rw [eq_inv_of_mul_eq_one_left h, inv_eq_of_mul_eq_one_right zz_sq]

lemma j_surj : Function.Surjective j := by
  intro M
  obtain ⟨w, h | h⟩ := decomp M
  · exact ⟨(w, 1), by rw [j_apply, h]; simp⟩
  · refine ⟨(w, ⟨zz, Subgroup.mem_zpowers zz⟩), ?_⟩
    show ι w * zz = M
    rw [h]; exact zc _

def φ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1 * FreeGroup.of 0]
def φ' : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1 * (FreeGroup.of 0)⁻¹]

lemma φa : φ (FreeGroup.of 0) = FreeGroup.of 0 := by simp [φ]
lemma φb : φ (FreeGroup.of 1) = FreeGroup.of 1 * FreeGroup.of 0 := by simp [φ]

lemma φφ' (w : FreeGroup (Fin 2)) : φ (φ' w) = w := by
  have : φ.comp φ' = MonoidHom.id _ := by
    ext i; fin_cases i <;> simp [φ, φ']
  exact DFunLike.congr_fun this w

abbrev H : Subgroup (Gamma 2) := (Gamma (2 ^ 6)).subgroupOf (Gamma 2)

instance H_normal : ((Gamma (2 ^ 6)).subgroupOf (Gamma 2)).Normal := by
  have := Gamma_normal (2 ^ 6); infer_instance

noncomputable def e : FreeGroup (Fin 2) × K ≃* Gamma 2 := MulEquiv.ofBijective j ⟨j_inj, j_surj⟩

lemma e_apply (x : FreeGroup (Fin 2) × K) : e x = j x := rfl

noncomputable def Ψ : Gamma 2 →* Gamma 2 ⧸ H :=
  (QuotientGroup.mk' H).comp (j.comp ((φ.prodMap (MonoidHom.id K)).comp e.symm.toMonoidHom))

lemma Ψ_surj : Function.Surjective Ψ := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  obtain ⟨⟨w, k⟩, rfl⟩ := j_surj g
  refine ⟨e (φ' w, k), ?_⟩
  show QuotientGroup.mk' H (j ((φ.prodMap (MonoidHom.id K)) (e.symm (e (φ' w, k))))) = _
  rw [MulEquiv.symm_apply_apply]
  show QuotientGroup.mk' H (j (φ (φ' w), k)) = _
  rw [φφ']

def w0 : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 1)⁻¹ *
  (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 1)⁻¹ *
  (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 0

lemma w0_mat : ((ι w0 : Gamma 2) : Matrix (Fin 2) (Fin 2) ℤ) = !![-3775, -13568; -2368, -8511] := by
  simp only [w0, map_mul, map_inv, ιA, ιB, coe_mul', gA_val, gB_val, gAi, gBi]
  norm_num [Matrix.mul_fin_two]

lemma pw0_mat : ((ι (φ w0) : Gamma 2) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1026497, 3644960; -2285536, -8115647] := by
  simp only [w0, map_mul, map_inv, φa, φb, _root_.mul_inv_rev, ιA, ιB, coe_mul', gA_val, gB_val, gAi, gBi]
  norm_num [Matrix.mul_fin_two]

lemma w0_mem : ((ι w0 : Gamma 2) : SL(2, ℤ)) ∈ Gamma (2 ^ 6) := by
  rw [Gamma_mem]
  change ((E (ι w0) 0 0 : ℤ) : ZMod (2 ^ 6)) = 1 ∧ ((E (ι w0) 0 1 : ℤ) : ZMod (2 ^ 6)) = 0 ∧
    ((E (ι w0) 1 0 : ℤ) : ZMod (2 ^ 6)) = 0 ∧ ((E (ι w0) 1 1 : ℤ) : ZMod (2 ^ 6)) = 1
  simp only [E, w0_mat]
  simp
  decide

lemma pw0_not : ((ι (φ w0) : Gamma 2) : SL(2, ℤ)) ∉ Gamma (2 ^ 6) := by
  intro h
  have h1 := (Gamma_mem.1 h).2.1
  change ((E (ι (φ w0)) 0 1 : ℤ) : ZMod (2 ^ 6)) = 0 at h1
  simp only [E, pw0_mat] at h1
  revert h1
  simp
  decide

end M199981


open M199981 CongruenceSubgroup in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199981.main) := by
  intro h
  have hN := h 6 (by norm_num) Ψ.ker ⟨QuotientGroup.quotientKerEquivOfSurjective Ψ Ψ_surj⟩
  have hmem : ι w0 ∈ Ψ.ker := by
    rw [hN, Subgroup.mem_subgroupOf]; exact w0_mem
  rw [MonoidHom.mem_ker] at hmem
  apply pw0_not
  have he : e.symm (ι w0) = (w0, 1) := by
    rw [MulEquiv.symm_apply_eq, e_apply, j_apply]; simp
  have h2 : Ψ (ι w0) = QuotientGroup.mk' H (ι (φ w0)) := by
    show QuotientGroup.mk' H (j ((φ.prodMap (MonoidHom.id K)) (e.symm (ι w0)))) = _
    rw [he]
    show QuotientGroup.mk' H (ι (φ w0) * ((1 : K) : Gamma 2)) = _
    simp
  rw [h2, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hmem
  exact hmem
