import OMAStatements.S_mo_450568
import Mathlib

namespace M450568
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

noncomputable def e : FreeGroup (Fin 2) × K ≃* Gamma 2 := MulEquiv.ofBijective j ⟨j_inj, j_surj⟩

lemma e_apply (x : FreeGroup (Fin 2) × K) : e x = j x := rfl

lemma e_ι (w : FreeGroup (Fin 2)) : e.symm (ι w) = (w, 1) := by
  rw [MulEquiv.symm_apply_eq, e_apply, j_apply]; simp


abbrev Ent (g : Gamma 2) (a b c d : ℤ) : Prop :=
  E g 0 0 = a ∧ E g 0 1 = b ∧ E g 1 0 = c ∧ E g 1 1 = d

lemma entOf (g : Gamma 2) : Ent g (E g 0 0) (E g 0 1) (E g 1 0) (E g 1 1) := ⟨rfl, rfl, rfl, rfl⟩

lemma entC {g : Gamma 2} {a b c d a' b' c' d' : ℤ} (h : Ent g a b c d)
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') : Ent g a' b' c' d' := by
  subst ha hb hc hd; exact h

lemma mulG {g M : Gamma 2} {a b c d a' b' c' d' : ℤ} (hg : Ent g a b c d)
    (hM : Ent M a' b' c' d') :
    Ent (g * M) (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  obtain ⟨h5, h6, h7, h8⟩ := hM
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mulE] <;> simp only [h1, h2, h3, h4, h5, h6, h7, h8]

lemma invG {g : Gamma 2} {a b c d : ℤ} (hg : Ent g a b c d) : Ent g⁻¹ d (-b) (-c) a := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  have key : ((g⁻¹ : Gamma 2) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.adjugate ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv]
  have e00 : E g⁻¹ 0 0 = E g 1 1 := by simp only [E, key, Matrix.adjugate_fin_two]; simp
  have e01 : E g⁻¹ 0 1 = - E g 0 1 := by simp only [E, key, Matrix.adjugate_fin_two]; simp
  have e10 : E g⁻¹ 1 0 = - E g 1 0 := by simp only [E, key, Matrix.adjugate_fin_two]; simp
  have e11 : E g⁻¹ 1 1 = E g 0 0 := by simp only [E, key, Matrix.adjugate_fin_two]; simp
  exact ⟨by rw [e00, h4], by rw [e01, h2], by rw [e10, h3], by rw [e11, h1]⟩

lemma entExt {g g' : Gamma 2} {a b c d : ℤ} (h : Ent g a b c d) (h' : Ent g' a b c d) :
    g = g' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  apply ext'
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> omega

lemma entDet {g : Gamma 2} {a b c d : ℤ} (h : Ent g a b c d) : a * d - b * c = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := det_E g
  rw [h1, h2, h3, h4] at this
  exact this

lemma powE {g : Gamma 2} {p q r : ℤ} (hpqr : p * p + q * r = 0)
    (hg : Ent g (1 + p) q r (1 - p)) (n : ℤ) :
    Ent (g ^ n) (1 + n * p) (n * q) (n * r) (1 - n * p) := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact entC e1 (by ring) (by ring) (by ring) (by ring)
  | succ i ih =>
    rw [_root_.zpow_add_one]
    exact entC (mulG ih hg) (by linear_combination (i : ℤ) * hpqr) (by ring) (by ring)
      (by linear_combination (i : ℤ) * hpqr)
  | pred i ih =>
    rw [_root_.zpow_sub_one]
    exact entC (mulG ih (invG hg)) (by linear_combination (i : ℤ) * hpqr) (by ring) (by ring)
      (by linear_combination (i : ℤ) * hpqr)

lemma conj_tr (P X : Gamma 2) :
    E (P * X * P⁻¹) 0 0 + E (P * X * P⁻¹) 1 1 = E X 0 0 + E X 1 1 := by
  obtain ⟨h1, -, -, h4⟩ := mulG (mulG (entOf P) (entOf X)) (invG (entOf P))
  rw [h1, h4]
  linear_combination (E X 0 0 + E X 1 1) * det_E P

lemma conjA {g : Gamma 2} {a b c d : ℤ} (h : Ent g a b c d) :
    Ent (gA * g * gA⁻¹) (a + 2 * c) (b + 2 * d - 2 * a - 4 * c) c (d - 2 * c) :=
  entC (mulG (mulG eA h) eAi) (by ring) (by ring) (by ring) (by ring)

lemma conjAi {g : Gamma 2} {a b c d : ℤ} (h : Ent g a b c d) :
    Ent (gA⁻¹ * g * gA) (a - 2 * c) (b - 2 * d + 2 * a - 4 * c) c (d + 2 * c) :=
  entC (mulG (mulG eAi h) eA) (by ring) (by ring) (by ring) (by ring)

lemma conjB {g : Gamma 2} {a b c d : ℤ} (h : Ent g a b c d) :
    Ent (gB * g * gB⁻¹) (a - 2 * b) b (c + 2 * a - 4 * b - 2 * d) (d + 2 * b) :=
  entC (mulG (mulG eB h) eBi) (by ring) (by ring) (by ring) (by ring)

lemma conjBi {g : Gamma 2} {a b c d : ℤ} (h : Ent g a b c d) :
    Ent (gB⁻¹ * g * gB) (a + 2 * b) b (c - 2 * a - 4 * b + 2 * d) (d - 2 * b) :=
  entC (mulG (mulG eBi h) eB) (by ring) (by ring) (by ring) (by ring)

lemma gam_iff (N : ℕ) (γ : SL(2, ℤ)) : γ ∈ Gamma N ↔
    ((N : ℤ) ∣ γ 0 0 - 1 ∧ (N : ℤ) ∣ γ 0 1 ∧ (N : ℤ) ∣ γ 1 0 ∧ (N : ℤ) ∣ γ 1 1 - 1) := by
  rw [Gamma_mem]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero]

lemma h12 : Gamma 12 ≤ Gamma 2 := by
  intro γ hγ
  rw [gam_iff] at hγ ⊢
  obtain ⟨a, b, c, d⟩ := hγ
  simp only [Nat.cast_ofNat] at a b c d ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma gam12 (g : Gamma 2) (h : (g : SL(2, ℤ)) ∈ Gamma 12) :
    (12 : ℤ) ∣ E g 0 0 - 1 ∧ (12 : ℤ) ∣ E g 0 1 ∧ (12 : ℤ) ∣ E g 1 0 := by
  obtain ⟨h1, h2, h3, -⟩ := (gam_iff 12 _).1 h
  exact ⟨h1, h2, h3⟩

lemma mem12 {g : Gamma 2} {a b c d : ℤ} (h : Ent g a b c d) (ha : (12 : ℤ) ∣ a - 1)
    (hb : (12 : ℤ) ∣ b) (hc : (12 : ℤ) ∣ c) (hd : (12 : ℤ) ∣ d - 1) :
    (g : SL(2, ℤ)) ∈ Gamma 12 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [gam_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((12 : ℕ) : ℤ) ∣ E g 0 0 - 1
    rw [h1]; exact_mod_cast ha
  · change ((12 : ℕ) : ℤ) ∣ E g 0 1
    rw [h2]; exact_mod_cast hb
  · change ((12 : ℕ) : ℤ) ∣ E g 1 0
    rw [h3]; exact_mod_cast hc
  · change ((12 : ℕ) : ℤ) ∣ E g 1 1 - 1
    rw [h4]; exact_mod_cast hd

lemma tr_of_nil (σ : SL(2, ℤ)) (h : IsNilpotent ((σ : Matrix (Fin 2) (Fin 2) ℤ) - 1)) :
    (σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 2 := by
  have h1 := (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero
  rw [Matrix.trace_fin_two] at h1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h1
  linarith

lemma nil_of_tr (g : Gamma 2) (htr : E g 0 0 + E g 1 1 = 2) :
    IsNilpotent (((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) - 1) := by
  refine ⟨2, ?_⟩
  have hd := det_E g
  simp only [E] at htr hd
  ext i j
  fin_cases i <;> fin_cases j
  · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * htr - hd
  · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1) * htr
  · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) * htr
  · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1) * htr - hd


abbrev Y := (ℤ × ℤ) × ℤ

def M3 : Equiv.Perm (ℤ × ℤ) where
  toFun z := (-z.2, z.1 - z.2)
  invFun z := (z.2 - z.1, -z.1)
  left_inv z := Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  right_inv z := Prod.ext (by dsimp only; ring) (by dsimp only; ring)

lemma M3_apply (z : ℤ × ℤ) : M3 z = (-z.2, z.1 - z.2) := rfl

def β0 : Equiv.Perm (ℤ × ℤ) where
  toFun z := (z.2 - z.1 + 1, -z.1)
  invFun z := (-z.2, z.1 - 1 - z.2)
  left_inv z := Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  right_inv z := Prod.ext (by dsimp only; ring) (by dsimp only; ring)

lemma β0_apply (z : ℤ × ℤ) : β0 z = (z.2 - z.1 + 1, -z.1) := rfl

lemma β0_inv_apply (z : ℤ × ℤ) : β0⁻¹ z = (-z.2, z.1 - 1 - z.2) := rfl

lemma M3_cube : M3 ^ 3 = 1 := by
  rw [pow_three']
  apply Equiv.ext
  intro z
  show M3 (M3 (M3 z)) = z
  refine Prod.ext ?_ ?_ <;> simp only [M3_apply] <;> ring

lemma β0_cube : β0 ^ 3 = 1 := by
  rw [pow_three']
  apply Equiv.ext
  intro z
  show β0 (β0 (β0 z)) = z
  refine Prod.ext ?_ ?_ <;> simp only [β0_apply] <;> ring

lemma T_cube : (M3 * β0⁻¹) ^ 3 = 1 := by
  rw [pow_three']
  apply Equiv.ext
  intro z
  show M3 (β0⁻¹ (M3 (β0⁻¹ (M3 (β0⁻¹ z))))) = z
  refine Prod.ext ?_ ?_ <;> simp only [M3_apply, β0_inv_apply] <;> ring

lemma T2_cube : ((M3 * β0⁻¹) ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, T_cube, one_pow]

lemma MB (z : ℤ × ℤ) : (M3 * β0) z = (z.1, z.2 + 1) := by
  show M3 (β0 z) = _
  refine Prod.ext ?_ ?_ <;> simp only [M3_apply, β0_apply] <;> ring

def skew (τ : Equiv.Perm (ℤ × ℤ)) (c : ℤ × ℤ → ℤ) : Equiv.Perm Y where
  toFun p := (τ p.1, p.2 + c p.1)
  invFun p := (τ.symm p.1, p.2 - c (τ.symm p.1))
  left_inv p := by
    obtain ⟨z, s⟩ := p
    simp
  right_inv p := by
    obtain ⟨z, s⟩ := p
    simp

def ind (z : ℤ × ℤ) : ℤ := if z = (1, 0) then 1 else 0

def alA : Equiv.Perm Y := skew M3 ind

def alB : Equiv.Perm Y := skew β0 (fun _ => 0)

def PH (p : Equiv.Perm Y × Equiv.Perm (ℤ × ℤ)) : Prop :=
  ∃ c : ℤ × ℤ → ℤ, (Function.support c).Finite ∧ ∀ z s, p.1 (z, s) = (p.2 z, s + c z)

lemma PH_one : PH 1 :=
  ⟨fun _ => 0, Set.finite_empty.subset (fun _ hz => (hz rfl).elim), fun z s => by simp⟩

lemma PH_mul {p q : Equiv.Perm Y × Equiv.Perm (ℤ × ℤ)} (hp : PH p) (hq : PH q) :
    PH (p * q) := by
  obtain ⟨c1, f1, h1⟩ := hp
  obtain ⟨c2, f2, h2⟩ := hq
  refine ⟨fun z => c2 z + c1 (q.2 z),
    (f2.union (f1.preimage q.2.injective.injOn)).subset ?_, fun z s => ?_⟩
  · intro z hz
    by_contra hcon
    simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, ne_eq,
      not_not] at hcon
    exact hz (by simp only [hcon.1, hcon.2, add_zero])
  · simp only [Prod.fst_mul, Prod.snd_mul, Equiv.Perm.mul_apply, h2, h1, add_assoc]

lemma PH_inv {p : Equiv.Perm Y × Equiv.Perm (ℤ × ℤ)} (hp : PH p) : PH p⁻¹ := by
  obtain ⟨c, f, h⟩ := hp
  refine ⟨fun z => -c (p.2⁻¹ z), (f.preimage p.2⁻¹.injective.injOn).subset ?_, fun z s => ?_⟩
  · intro z hz
    simp only [Function.mem_support, ne_eq, neg_eq_zero] at hz
    exact hz
  · rw [Prod.fst_inv, Prod.snd_inv, Equiv.Perm.inv_eq_iff_eq, h]
    simp

lemma genA : PH (alA, M3) := by
  refine ⟨ind, (Set.finite_singleton ((1 : ℤ), (0 : ℤ))).subset ?_, fun z s => rfl⟩
  intro z hz
  simp only [Set.mem_singleton_iff]
  by_contra hne
  apply hz
  simp [ind, hne]

lemma genB : PH (alB, β0) :=
  ⟨fun _ => 0, Set.finite_empty.subset (fun _ hz => (hz rfl).elim), fun _ _ => rfl⟩

def Φ' : FreeGroup (Fin 2) →* Equiv.Perm Y × Equiv.Perm (ℤ × ℤ) :=
  FreeGroup.lift ![(alA, M3), (alB, β0)]

def Φ : FreeGroup (Fin 2) →* Equiv.Perm Y := (MonoidHom.fst _ _).comp Φ'

def Φ0 : FreeGroup (Fin 2) →* Equiv.Perm (ℤ × ℤ) := (MonoidHom.snd _ _).comp Φ'

lemma Φ'A : Φ' (FreeGroup.of 0) = (alA, M3) := by simp [Φ', FreeGroup.lift_apply_of]

lemma Φ'B : Φ' (FreeGroup.of 1) = (alB, β0) := by simp [Φ', FreeGroup.lift_apply_of]

lemma Φ0A : Φ0 (FreeGroup.of 0) = M3 := by simp [Φ0, Φ'A]

lemma Φ0B : Φ0 (FreeGroup.of 1) = β0 := by simp [Φ0, Φ'B]

lemma ΦA : Φ (FreeGroup.of 0) = alA := by simp [Φ, Φ'A]

lemma Φ'_mem (w : FreeGroup (Fin 2)) : PH (Φ' w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact PH_one
  | of x =>
    fin_cases x
    · show PH (Φ' (FreeGroup.of 0)); rw [Φ'A]; exact genA
    · show PH (Φ' (FreeGroup.of 1)); rw [Φ'B]; exact genB
  | inv_of x hx => rw [map_inv]; exact PH_inv hx
  | mul x y hx hy => rw [map_mul]; exact PH_mul hx hy

def FixT (T : Set (ℤ × ℤ)) : Subgroup (Equiv.Perm Y) where
  carrier := {σ | ∀ y : Y, y.1 ∉ T → σ y = y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb y hy
    show a (b y) = y
    rw [hb y hy, ha y hy]
  inv_mem' := by
    intro a ha y hy
    show a⁻¹ y = y
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (ha y hy).symm

lemma FixT_mono {T T' : Set (ℤ × ℤ)} (h : T ⊆ T') : FixT T ≤ FixT T' :=
  fun _ hσ y hy => hσ y (fun h' => hy (h h'))

def FS : Subgroup (Equiv.Perm Y) where
  carrier := {σ | ∃ T : Set (ℤ × ℤ), T.Finite ∧ σ ∈ FixT T}
  one_mem' := ⟨∅, Set.finite_empty, (FixT ∅).one_mem⟩
  mul_mem' := by
    rintro a b ⟨T1, f1, h1⟩ ⟨T2, f2, h2⟩
    exact ⟨T1 ∪ T2, f1.union f2, (FixT (T1 ∪ T2)).mul_mem
      (FixT_mono Set.subset_union_left h1) (FixT_mono Set.subset_union_right h2)⟩
  inv_mem' := by
    rintro a ⟨T, f, h⟩
    exact ⟨T, f, (FixT T).inv_mem h⟩

lemma Φ_FS (w : FreeGroup (Fin 2)) (hw1 : Φ0 w = 1) : Φ w ∈ FS := by
  obtain ⟨c, hc, hcw⟩ := Φ'_mem w
  refine ⟨Function.support c, hc, ?_⟩
  rintro ⟨z, s⟩ hy
  have h0 : c z = 0 := by
    by_contra hne
    exact hy hne
  have h2 : (Φ' w).2 = 1 := hw1
  show (Φ' w).1 (z, s) = (z, s)
  rw [hcw, h0, add_zero, h2, Equiv.Perm.one_apply]


def Good (g : Gamma 2) : Prop := ∃ w : FreeGroup (Fin 2), ι w = g ∧ Φ0 w = 1

lemma good_conj (t : FreeGroup (Fin 2)) {g : Gamma 2} (h : Good (ι t * g * (ι t)⁻¹)) :
    Good g := by
  obtain ⟨w, hw, hw1⟩ := h
  refine ⟨t⁻¹ * w * t, ?_, ?_⟩
  · rw [map_mul, map_mul, hw, map_inv]; group
  · rw [map_mul, map_mul, hw1, map_inv, mul_one, inv_mul_cancel]

lemma good_A {g : Gamma 2} (h : Good (gA * g * gA⁻¹)) : Good g :=
  good_conj (FreeGroup.of 0) (by rw [ιA]; exact h)

lemma good_Ai {g : Gamma 2} (h : Good (gA⁻¹ * g * gA)) : Good g :=
  good_conj (FreeGroup.of 0)⁻¹ (by rw [map_inv, ιA, inv_inv]; exact h)

lemma good_B {g : Gamma 2} (h : Good (gB * g * gB⁻¹)) : Good g :=
  good_conj (FreeGroup.of 1) (by rw [ιB]; exact h)

lemma good_Bi {g : Gamma 2} (h : Good (gB⁻¹ * g * gB)) : Good g :=
  good_conj (FreeGroup.of 1)⁻¹ (by rw [map_inv, ιB, inv_inv]; exact h)

lemma zpow3 {G : Type*} [Group G] {X : G} (h : X ^ 3 = 1) (k : ℤ) : X ^ ((3 : ℤ) * k) = 1 := by
  rw [_root_.zpow_mul, zpow_ofNat, h, _root_.one_zpow]

lemma eA0 : Ent gA (1 + 0) 2 0 (1 - 0) := entC eA (by norm_num) rfl rfl (by norm_num)

lemma eB0 : Ent gB (1 + 0) 0 2 (1 - 0) := entC eB (by norm_num) rfl rfl (by norm_num)

lemma eT : Ent ((gA * gB⁻¹) ^ 2) (1 + 4) (-4) 4 (1 - 4) := by
  rw [pow_two]
  exact entC (mulG (mulG eA eBi) (mulG eA eBi)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

lemma goodA {g : Gamma 2} {m : ℤ} (h : Ent g 1 (12 * m) 0 1) : Good g := by
  refine ⟨FreeGroup.of 0 ^ ((3 : ℤ) * (2 * m)), ?_, ?_⟩
  · rw [map_zpow, ιA]
    exact entExt (entC (powE (by norm_num) eA0 ((3 : ℤ) * (2 * m))) (by ring) (by ring)
      (by ring) (by ring)) h
  · rw [map_zpow, Φ0A]
    exact zpow3 M3_cube _

lemma goodB {g : Gamma 2} {m : ℤ} (h : Ent g 1 0 (12 * m) 1) : Good g := by
  refine ⟨FreeGroup.of 1 ^ ((3 : ℤ) * (2 * m)), ?_, ?_⟩
  · rw [map_zpow, ιB]
    exact entExt (entC (powE (by norm_num) eB0 ((3 : ℤ) * (2 * m))) (by ring) (by ring)
      (by ring) (by ring)) h
  · rw [map_zpow, Φ0B]
    exact zpow3 β0_cube _

lemma good11 {g : Gamma 2} {j : ℤ} (h : Ent g (1 - 12 * j) (12 * j) (-(12 * j)) (1 + 12 * j)) :
    Good g := by
  refine ⟨((FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ^ 2) ^ ((3 : ℤ) * (-j)), ?_, ?_⟩
  · rw [map_zpow, map_pow, map_mul, map_inv, ιA, ιB]
    exact entExt (entC (powE (by norm_num) eT ((3 : ℤ) * (-j))) (by ring) (by ring)
      (by ring) (by ring)) h
  · rw [map_zpow, map_pow, map_mul, map_inv, Φ0A, Φ0B]
    exact zpow3 T2_cube _

lemma base_c0 {g : Gamma 2} {x b : ℤ} (hg : Ent g (1 + x) b 0 (1 - x)) (hb : (12 : ℤ) ∣ b) :
    Good g := by
  have hd := entDet hg
  have hx0 : x = 0 := mul_self_eq_zero.1 (by linear_combination -hd)
  obtain ⟨m, rfl⟩ := hb
  exact goodA (m := m) (entC hg (by simp [hx0]) rfl rfl (by simp [hx0]))

lemma base_b0 {g : Gamma 2} {x c : ℤ} (hg : Ent g (1 + x) 0 c (1 - x)) (hc : (12 : ℤ) ∣ c) :
    Good g := by
  have hd := entDet hg
  have hx0 : x = 0 := mul_self_eq_zero.1 (by linear_combination -hd)
  obtain ⟨m, rfl⟩ := hc
  exact goodB (m := m) (entC hg (by simp [hx0]) rfl rfl (by simp [hx0]))

lemma red {B C X : ℤ} (h : X * X + B * C = 0) (hB : 0 < B) (hC : C < 0) (hBC : -C < B)
    (hX : X < 0) : -B < B + 4 * X - 4 * C ∧ B + 4 * X - 4 * C < B := by
  constructor
  · by_contra hcon
    rw [not_lt] at hcon
    have h1 : 0 ≤ (-(B + 2 * X - 2 * C)) * (B - 2 * C - 2 * X) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_pos hB hB, sq_nonneg C]
  · by_contra hcon
    rw [not_lt] at hcon
    have h1 : 0 ≤ (X - C) * (-X - C) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < (-C) * (B + C) := mul_pos (by linarith) (by linarith)
    nlinarith

lemma desc12 (n : ℕ) : ∀ (g : Gamma 2) (x b c : ℤ), Ent g (1 + x) b c (1 - x) → (12 : ℤ) ∣ x →
    (12 : ℤ) ∣ b → (12 : ℤ) ∣ c → b.natAbs + c.natAbs ≤ n → Good g := by
  induction n with
  | zero =>
    intro g x b c hg _ hb hc hn
    have hc0 : c = 0 := by omega
    subst hc0
    exact base_c0 hg hb
  | succ n ih =>
    intro g x b c hg hx hb hc hn
    have hd := entDet hg
    have key : x * x + b * c = 0 := by linear_combination -hd
    by_cases hc0 : c = 0
    · subst hc0; exact base_c0 hg hb
    by_cases hb0 : b = 0
    · subst hb0; exact base_b0 hg hc
    have hx0 : x ≠ 0 := by
      rintro rfl
      have h0 : b * c = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact hb0 h0
      · exact hc0 h0
    have hbc : b * c < 0 := by
      have : 0 < x * x := mul_self_pos.2 hx0
      linarith
    rcases lt_trichotomy b.natAbs c.natAbs with hlt | heq | hgt
    · rcases lt_or_gt_of_ne hc0 with hcn | hcp
      · have hbp : 0 < b := by nlinarith
        rcases lt_or_gt_of_ne hx0 with hxn | hxp
        · have hr := red (B := -c) (C := -b) (X := x) (by linear_combination key) (by omega)
            (by omega) (by omega) hxn
          apply good_Bi
          exact ih _ (x + 2 * b) b (c - 4 * x - 4 * b)
            (entC (conjBi hg) (by ring) rfl (by ring) (by ring)) (by omega) hb (by omega)
            (by omega)
        · have hr := red (B := -c) (C := -b) (X := -x) (by linear_combination key) (by omega)
            (by omega) (by omega) (by omega)
          apply good_B
          exact ih _ (x - 2 * b) b (c + 4 * x - 4 * b)
            (entC (conjB hg) (by ring) rfl (by ring) (by ring)) (by omega) hb (by omega)
            (by omega)
      · have hbn : b < 0 := by nlinarith
        rcases lt_or_gt_of_ne hx0 with hxn | hxp
        · have hr := red (B := c) (C := b) (X := x) (by linear_combination key) hcp hbn
            (by omega) hxn
          apply good_B
          exact ih _ (x - 2 * b) b (c + 4 * x - 4 * b)
            (entC (conjB hg) (by ring) rfl (by ring) (by ring)) (by omega) hb (by omega)
            (by omega)
        · have hr := red (B := c) (C := b) (X := -x) (by linear_combination key) hcp hbn
            (by omega) (by omega)
          apply good_Bi
          exact ih _ (x + 2 * b) b (c - 4 * x - 4 * b)
            (entC (conjBi hg) (by ring) rfl (by ring) (by ring)) (by omega) hb (by omega)
            (by omega)
    · obtain ⟨j, rfl⟩ := hb
      have hcb : c = -(12 * j) := by
        rcases Int.natAbs_eq_natAbs_iff.1 heq with h | h
        · exfalso
          rw [← h] at hbc
          nlinarith [mul_self_nonneg (12 * j)]
        · linarith
      subst hcb
      rcases mul_self_eq_mul_self_iff.1
          (show x * x = 12 * j * (12 * j) by linear_combination key) with hxb | hxb
      · subst hxb
        apply good_A
        exact good11 (j := j) (entC (conjA hg) (by ring) (by ring) (by ring) (by ring))
      · subst hxb
        exact good11 (j := j) (entC hg (by ring) (by ring) rfl (by ring))
    · rcases lt_or_gt_of_ne hb0 with hbn | hbp
      · have hcp : 0 < c := by nlinarith
        rcases lt_or_gt_of_ne hx0 with hxn | hxp
        · have hr := red (B := -b) (C := -c) (X := x) (by linear_combination key) (by omega)
            (by omega) (by omega) hxn
          apply good_A
          exact ih _ (x + 2 * c) (b - 4 * x - 4 * c) c
            (entC (conjA hg) (by ring) (by ring) rfl (by ring)) (by omega) (by omega) hc
            (by omega)
        · have hr := red (B := -b) (C := -c) (X := -x) (by linear_combination key) (by omega)
            (by omega) (by omega) (by omega)
          apply good_Ai
          exact ih _ (x - 2 * c) (b + 4 * x - 4 * c) c
            (entC (conjAi hg) (by ring) (by ring) rfl (by ring)) (by omega) (by omega) hc
            (by omega)
      · have hcn : c < 0 := by nlinarith
        rcases lt_or_gt_of_ne hx0 with hxn | hxp
        · have hr := red (B := b) (C := c) (X := x) key hbp hcn (by omega) hxn
          apply good_Ai
          exact ih _ (x - 2 * c) (b + 4 * x - 4 * c) c
            (entC (conjAi hg) (by ring) (by ring) rfl (by ring)) (by omega) (by omega) hc
            (by omega)
        · have hr := red (B := b) (C := c) (X := -x) (by linear_combination key) hbp hcn
            (by omega) (by omega)
          apply good_A
          exact ih _ (x + 2 * c) (b - 4 * x - 4 * c) c
            (entC (conjA hg) (by ring) (by ring) rfl (by ring)) (by omega) (by omega) hc
            (by omega)

lemma classify (g : Gamma 2) (h12' : (g : SL(2, ℤ)) ∈ Gamma 12)
    (htr : E g 0 0 + E g 1 1 = 2) : Good g := by
  obtain ⟨d1, d2, d3⟩ := gam12 g h12'
  exact desc12 _ g (E g 0 0 - 1) (E g 0 1) (E g 1 0) ⟨by ring, rfl, rfl, by linarith⟩ d1 d2 d3
    le_rfl


universe u

noncomputable def ι0 : ℤ →+* ULift.{u} ℚ :=
  (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).symm.toRingHom.comp (Int.castRingHom ℚ)

lemma ι0_down (k : ℤ) : (ι0.{u} k).down = (k : ℚ) := rfl

lemma ι0_inj : Function.Injective ι0.{u} := by
  intro a b h
  have h1 := congrArg ULift.down h
  rw [ι0_down, ι0_down] at h1
  exact_mod_cast h1

noncomputable def O0 : Subring (ULift.{u} ℚ) := ι0.range

noncomputable def eO : ℤ ≃+* O0.{u} :=
  RingEquiv.ofBijective ι0.rangeRestrict
    ⟨fun _ _ h => ι0_inj (congrArg Subtype.val h), ι0.rangeRestrict_surjective⟩

lemma finQ : Module.Finite ℚ (ULift.{u} ℚ) := Module.Finite.equiv ULift.moduleEquiv.symm

lemma O0_fin (inst : Module ℤ O0.{u}) : @Module.Finite ℤ O0.{u} _ _ inst := by
  refine ⟨⟨{1}, ?_⟩⟩
  rw [Finset.coe_singleton, eq_top_iff]
  rintro y -
  obtain ⟨k, hk⟩ := RingHom.mem_range.1 y.2
  have h1 : (1 : O0.{u}) ∈ @Submodule.span ℤ O0.{u} _ _ inst {1} :=
    Submodule.subset_span (Set.mem_singleton _)
  convert zsmul_mem h1 k using 1
  simp only [zsmul_eq_mul, mul_one]
  apply Subtype.ext
  rw [← hk, eq_intCast ι0 k]
  simp

lemma O0_span : Submodule.span ℚ (O0.{u} : Set (ULift.{u} ℚ)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx : x = x.down • (1 : ULift.{u} ℚ) := by
    apply ULift.ext
    simp
  rw [hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span O0.one_mem)

noncomputable def φ1 : SL(2, ℤ) →* Matrix.GeneralLinearGroup (Fin 2) O0.{u} :=
  (Units.map (RingEquiv.mapMatrix eO.{u} :
    Matrix (Fin 2) (Fin 2) ℤ ≃+* Matrix (Fin 2) (Fin 2) O0.{u}).toMonoidHom).comp
    Matrix.SpecialLinearGroup.toGL

noncomputable def ιG : SL(2, ℤ) →* (Fin 1 → Matrix.GeneralLinearGroup (Fin 2) O0.{u}) :=
  MonoidHom.pi (fun _ => φ1)

lemma ιG_val (σ : SL(2, ℤ)) (i : Fin 1) :
    (((ιG.{u} σ) i : Matrix.GeneralLinearGroup (Fin 2) O0.{u}) : Matrix (Fin 2) (Fin 2) O0.{u}) =
      (σ : Matrix (Fin 2) (Fin 2) ℤ).map eO := rfl

lemma ιG_inj : Function.Injective ιG.{u} := by
  intro σ τ h
  have h1 : (((ιG.{u} σ) 0 : Matrix.GeneralLinearGroup (Fin 2) O0.{u}) :
      Matrix (Fin 2) (Fin 2) O0.{u}) =
      (((ιG.{u} τ) 0 : Matrix.GeneralLinearGroup (Fin 2) O0.{u}) :
      Matrix (Fin 2) (Fin 2) O0.{u}) := by rw [h]
  rw [ιG_val, ιG_val] at h1
  exact Subtype.ext (Matrix.map_injective eO.injective h1)

lemma nil_transport (σ : SL(2, ℤ)) :
    IsNilpotent ((((ιG.{u} σ) 0 : Matrix.GeneralLinearGroup (Fin 2) O0.{u}) :
      Matrix (Fin 2) (Fin 2) O0.{u}) - 1) ↔
      IsNilpotent ((σ : Matrix (Fin 2) (Fin 2) ℤ) - 1) := by
  have h : (((ιG.{u} σ) 0 : Matrix.GeneralLinearGroup (Fin 2) O0.{u}) :
      Matrix (Fin 2) (Fin 2) O0.{u}) - 1 =
      (RingEquiv.mapMatrix eO.{u} : Matrix (Fin 2) (Fin 2) ℤ ≃+* Matrix (Fin 2) (Fin 2) O0.{u})
        ((σ : Matrix (Fin 2) (Fin 2) ℤ) - 1) := by
    rw [map_sub, map_one]; rfl
  rw [h]
  exact IsNilpotent.map_iff (RingEquiv.injective _)

noncomputable def GG : Subgroup (Fin 1 → Matrix.GeneralLinearGroup (Fin 2) O0.{u}) :=
  (Gamma 12).map ιG

lemma range_fi : (ιG.{u}).range.FiniteIndex := by
  let f : (Fin 1 → Matrix.GeneralLinearGroup (Fin 2) O0.{u}) →* ℤˣ :=
    Matrix.GeneralLinearGroup.det.comp ((Units.map (RingEquiv.mapMatrix eO.{u}.symm :
      Matrix (Fin 2) (Fin 2) O0.{u} ≃+* Matrix (Fin 2) (Fin 2) ℤ).toMonoidHom).comp
      (Pi.evalMonoidHom (fun _ : Fin 1 => Matrix.GeneralLinearGroup (Fin 2) O0.{u}) 0))
  have hle : f.ker ≤ ιG.range := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hdet : Matrix.det (((x 0 : Matrix.GeneralLinearGroup (Fin 2) O0.{u}) :
        Matrix (Fin 2) (Fin 2) O0.{u}).map eO.symm) = 1 := by
      have := congrArg Units.val hx
      exact this
    obtain ⟨σ, hσ⟩ : ∃ σ : SL(2, ℤ), (σ : Matrix (Fin 2) (Fin 2) ℤ) =
        ((x 0 : Matrix.GeneralLinearGroup (Fin 2) O0.{u}) :
          Matrix (Fin 2) (Fin 2) O0.{u}).map eO.symm := ⟨⟨_, hdet⟩, rfl⟩
    rw [MonoidHom.mem_range]
    refine ⟨σ, ?_⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    apply Units.ext
    rw [ιG_val, hσ]
    ext a b
    rw [Matrix.map_apply, Matrix.map_apply, RingEquiv.apply_symm_apply]
  exact Subgroup.finiteIndex_of_le hle

lemma GG_fi : (GG.{u}).FiniteIndex := by
  have h1 := range_fi.{u}
  have h3 := Subgroup.index_map_of_injective (Gamma 12) (ιG_inj.{u})
  refine ⟨?_⟩
  show ((Gamma 12).map ιG.{u}).index ≠ 0
  rw [h3]
  exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero h1.index_ne_zero

noncomputable def Ψ : GG.{u} →* Equiv.Perm Y :=
  Φ.comp ((MonoidHom.fst _ _).comp (e.symm.toMonoidHom.comp ((Subgroup.inclusion h12).comp
    (Subgroup.equivMapOfInjective (Gamma 12) ιG.{u} ιG_inj).symm.toMonoidHom)))

lemma Ψ_eq (g : GG.{u}) (γ : Gamma 12)
    (hγ : ιG.{u} (γ : SL(2, ℤ)) = (g : Fin 1 → Matrix.GeneralLinearGroup (Fin 2) O0.{u})) :
    Ψ g = Φ (e.symm (Subgroup.inclusion h12 γ)).1 := by
  have h1 : (Subgroup.equivMapOfInjective (Gamma 12) ιG.{u} ιG_inj).symm g = γ := by
    apply (Subgroup.equivMapOfInjective (Gamma 12) ιG.{u} ιG_inj).injective
    refine ((Subgroup.equivMapOfInjective (Gamma 12) ιG.{u} ιG_inj).apply_symm_apply g).trans ?_
    exact Subtype.ext hγ.symm
  show Φ (e.symm (Subgroup.inclusion h12
    ((Subgroup.equivMapOfInjective (Gamma 12) ιG.{u} ιG_inj).symm g))).1 = _
  rw [h1]

lemma unip (g : GG.{u})
    (hg : ∀ i : Fin 1, IsNilpotent ((((g : Fin 1 → Matrix.GeneralLinearGroup (Fin 2) O0.{u}) i) :
      Matrix (Fin 2) (Fin 2) O0.{u}) - 1)) : Ψ g ∈ FS := by
  obtain ⟨σ, hσ, hσg⟩ := Subgroup.mem_map.1 g.2
  have hΨ := Ψ_eq g ⟨σ, hσ⟩ hσg
  have hnil : IsNilpotent ((σ : Matrix (Fin 2) (Fin 2) ℤ) - 1) := by
    have h0 := hg 0
    rw [← hσg] at h0
    exact (nil_transport σ).1 h0
  have htr := tr_of_nil σ hnil
  obtain ⟨w, hw, hw1⟩ := classify (Subgroup.inclusion h12 ⟨σ, hσ⟩) hσ htr
  rw [hΨ, ← hw, e_ι]
  exact Φ_FS w hw1


noncomputable def wn (n : ℕ) : FreeGroup (Fin 2) :=
  (FreeGroup.of 0 * FreeGroup.of 1) ^ n * FreeGroup.of 0 ^ (6 : ℤ) *
    ((FreeGroup.of 0 * FreeGroup.of 1) ^ n)⁻¹

lemma ι_wn (n : ℕ) : ι (wn n) = ι ((FreeGroup.of 0 * FreeGroup.of 1) ^ n) * gA ^ (6 : ℤ) *
    (ι ((FreeGroup.of 0 * FreeGroup.of 1) ^ n))⁻¹ := by
  rw [wn, map_mul, map_mul, map_inv, map_zpow, ιA]

lemma eA6 : Ent (gA ^ (6 : ℤ)) 1 12 0 1 :=
  entC (powE (by norm_num) eA0 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma wn_mem (n : ℕ) : ((ι (wn n) : Gamma 2) : SL(2, ℤ)) ∈ Gamma 12 := by
  rw [ι_wn, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  exact (Gamma_normal 12).conj_mem _
    (mem12 eA6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _

lemma tr_wn (n : ℕ) : E (ι (wn n)) 0 0 + E (ι (wn n)) 1 1 = 2 := by
  rw [ι_wn, conj_tr]
  obtain ⟨a1, -, -, a4⟩ := eA6
  linarith

noncomputable def un (n : ℕ) : GG.{u} :=
  ⟨ιG ((ι (wn n) : Gamma 2) : SL(2, ℤ)), Subgroup.mem_map_of_mem ιG (wn_mem n)⟩

lemma un_unip (n : ℕ) : ∀ i : Fin 1,
    IsNilpotent (((((un.{u} n : GG.{u}) : Fin 1 → Matrix.GeneralLinearGroup (Fin 2) O0.{u}) i) :
      Matrix (Fin 2) (Fin 2) O0.{u}) - 1) := by
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  show IsNilpotent ((((ιG.{u} ((ι (wn n) : Gamma 2) : SL(2, ℤ))) 0 :
    Matrix.GeneralLinearGroup (Fin 2) O0.{u}) : Matrix (Fin 2) (Fin 2) O0.{u}) - 1)
  rw [nil_transport]
  exact nil_of_tr (ι (wn n)) (tr_wn n)

lemma Ψ_un (n : ℕ) : Ψ (un.{u} n) = Φ (wn n) := by
  have h1 : Subgroup.inclusion h12 ⟨_, wn_mem n⟩ = ι (wn n) := Subtype.ext rfl
  have h2 := Ψ_eq (un.{u} n) ⟨_, wn_mem n⟩ rfl
  rw [h1, e_ι] at h2
  exact h2

lemma alA6 : (alA ^ (6 : ℤ)) ((1, 0), 0) = ((1, 0), 2) := by
  rw [zpow_ofNat]
  decide

lemma moved (n : ℕ) : Φ (wn n) (Φ ((FreeGroup.of 0 * FreeGroup.of 1) ^ n) ((1, 0), 0)) ≠
    Φ ((FreeGroup.of 0 * FreeGroup.of 1) ^ n) ((1, 0), 0) := by
  intro h
  simp only [wn, map_mul, map_inv, map_zpow, ΦA, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
    Equiv.symm_apply_apply, alA6] at h
  have := (Φ ((FreeGroup.of 0 * FreeGroup.of 1) ^ n)).injective h
  simp at this

lemma trans_pow (n : ℕ) (z : ℤ × ℤ) : ((M3 * β0) ^ n) z = (z.1, z.2 + n) := by
  induction n generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, MB]
    refine Prod.ext rfl ?_
    simp only [Nat.cast_add, Nat.cast_one]
    ring

lemma pt_fst (n : ℕ) :
    (Φ ((FreeGroup.of 0 * FreeGroup.of 1) ^ n) ((1, 0), 0)).1 = (1, (n : ℤ)) := by
  obtain ⟨c, -, hc⟩ := Φ'_mem ((FreeGroup.of 0 * FreeGroup.of 1) ^ n)
  show ((Φ' ((FreeGroup.of 0 * FreeGroup.of 1) ^ n)).1 ((1, 0), 0)).1 = _
  rw [hc]
  show Φ0 ((FreeGroup.of 0 * FreeGroup.of 1) ^ n) (1, 0) = _
  rw [map_pow, map_mul, Φ0A, Φ0B, trans_pow]
  simp

end M450568

open M450568 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450568.main) := by
  intro h
  have hFG := @h 1 (fun _ => 2) (fun _ => ULift ℚ) (fun _ => ULift.divisionRing)
    (fun _ => ULift.algebra) (fun _ => finQ) (by norm_num) (fun _ => by norm_num) (fun _ => O0)
    (fun _ => O0_fin _) (fun _ => O0_span) GG GG_fi
  obtain ⟨s, hs⟩ := hFG
  have key : ∀ x ∈ s, ∃ T : Set (ℤ × ℤ), T.Finite ∧ Ψ x ∈ FixT T := by
    intro x hx
    have hx' : x ∈ Subgroup.closure (s : Set _) := Subgroup.subset_closure hx
    rw [hs] at hx'
    have hx'' : x ∈ FS.comap Ψ := by
      refine (Subgroup.closure_le (FS.comap Ψ)).2 ?_ hx'
      intro g hg
      exact unip g hg
    exact hx''
  choose! T hTf hT using key
  have hU : (⋃ x ∈ (s : Set _), T x).Finite :=
    Set.Finite.biUnion s.finite_toSet (fun x hx => hTf x hx)
  have hcl : Subgroup.closure (s : Set _) ≤ (FixT (⋃ x ∈ (s : Set _), T x)).comap Ψ := by
    rw [Subgroup.closure_le]
    intro x hx
    exact FixT_mono (Set.subset_biUnion_of_mem (u := T) hx) (hT x hx)
  have hall : ∀ n : ℕ, ((1 : ℤ), (n : ℤ)) ∈ ⋃ x ∈ (s : Set _), T x := by
    intro n
    have h1 : un n ∈ Subgroup.closure (s : Set _) := by
      rw [hs]; exact Subgroup.subset_closure (un_unip n)
    have h2 : Ψ (un n) ∈ FixT (⋃ x ∈ (s : Set _), T x) := hcl h1
    by_contra hno
    apply moved n
    have h3 := h2 (Φ ((FreeGroup.of 0 * FreeGroup.of 1) ^ n) ((1, 0), 0))
      (by rw [pt_fst]; exact hno)
    rw [Ψ_un] at h3
    exact h3
  exact (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((1 : ℤ), (n : ℤ)))
    (fun a b hab => by simpa using hab) hall) hU
