import OMAStatements.S_mo_177945
import Mathlib

namespace OMA.P_mo_177945

open OMA.S_mo_177945

private lemma qcube2_ext {a b : QCube2} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; dsimp at h0 h1 h2; subst h0; subst h1; subst h2; rfl

private lemma q0_c0 : (0 : QCube2).c0 = 0 := by change (⟨0, 0, 0⟩ : QCube2).c0 = 0; rfl
private lemma q0_c1 : (0 : QCube2).c1 = 0 := by change (⟨0, 0, 0⟩ : QCube2).c1 = 0; rfl
private lemma q0_c2 : (0 : QCube2).c2 = 0 := by change (⟨0, 0, 0⟩ : QCube2).c2 = 0; rfl
private lemma q1_c0 : (1 : QCube2).c0 = 1 := by change (⟨1, 0, 0⟩ : QCube2).c0 = 1; rfl
private lemma q1_c1 : (1 : QCube2).c1 = 0 := by change (⟨1, 0, 0⟩ : QCube2).c1 = 0; rfl
private lemma q1_c2 : (1 : QCube2).c2 = 0 := by change (⟨1, 0, 0⟩ : QCube2).c2 = 0; rfl
private lemma qa_c0 (x y : QCube2) : (x + y).c0 = x.c0 + y.c0 := rfl
private lemma qa_c1 (x y : QCube2) : (x + y).c1 = x.c1 + y.c1 := rfl
private lemma qa_c2 (x y : QCube2) : (x + y).c2 = x.c2 + y.c2 := rfl
private lemma qn_c0 (x : QCube2) : (-x).c0 = -x.c0 := rfl
private lemma qn_c1 (x : QCube2) : (-x).c1 = -x.c1 := rfl
private lemma qn_c2 (x : QCube2) : (-x).c2 = -x.c2 := rfl
private lemma qm_c0 (x y : QCube2) : (x * y).c0 = x.c0 * y.c0 + 2 * x.c1 * y.c2 + 2 * x.c2 * y.c1 := rfl
private lemma qm_c1 (x y : QCube2) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + 2 * x.c2 * y.c2 := rfl
private lemma qm_c2 (x y : QCube2) : (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl
private lemma qsmul_c0 (r : ℚ) (x : QCube2) : (r • x).c0 = r * x.c0 := by
  rw [Algebra.smul_def]; change (⟨r, 0, 0⟩ * x).c0 = r * x.c0; rw [qm_c0]; dsimp only; ring
private lemma qsmul_c1 (r : ℚ) (x : QCube2) : (r • x).c1 = r * x.c1 := by
  rw [Algebra.smul_def]; change (⟨r, 0, 0⟩ * x).c1 = r * x.c1; rw [qm_c1]; dsimp only; ring
private lemma qsmul_c2 (r : ℚ) (x : QCube2) : (r • x).c2 = r * x.c2 := by
  rw [Algebra.smul_def]; change (⟨r, 0, 0⟩ * x).c2 = r * x.c2; rw [qm_c2]; dsimp only; ring
private lemma qzsmul_c0 (z : ℤ) (x : QCube2) : (z • x).c0 = z * x.c0 := by
  rw [zsmul_eq_mul]; change (⟨z, 0, 0⟩ * x).c0 = z * x.c0; rw [qm_c0]; dsimp only; ring
private lemma qzsmul_c1 (z : ℤ) (x : QCube2) : (z • x).c1 = z * x.c1 := by
  rw [zsmul_eq_mul]; change (⟨z, 0, 0⟩ * x).c1 = z * x.c1; rw [qm_c1]; dsimp only; ring
private lemma qzsmul_c2 (z : ℤ) (x : QCube2) : (z • x).c2 = z * x.c2 := by
  rw [zsmul_eq_mul]; change (⟨z, 0, 0⟩ * x).c2 = z * x.c2; rw [qm_c2]; dsimp only; ring

private lemma mem_closure_pair {K : Type*} [Field K] (a b x : K) :
    x ∈ AddSubgroup.closure ({a, b} : Set K) ↔ ∃ m n : ℤ, x = m • a + n • b := by
  constructor
  · intro hx
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro _ _ _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
      exact ⟨m₁ + m₂, n₁ + n₂, by simp only [add_zsmul]; abel⟩
    · rintro _ _ ⟨m, n, rfl⟩
      exact ⟨-m, -n, by simp only [neg_zsmul]; abel⟩
  · rintro ⟨m, n, rfl⟩
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) m)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) n)

private lemma mem_closure_triple {K : Type*} [Field K] (a b c x : K) :
    x ∈ AddSubgroup.closure ({a, b, c} : Set K) ↔ ∃ u v w : ℤ, x = u • a + v • b + w • c := by
  constructor
  · intro hx
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, by simp⟩
    · rintro _ _ _ _ ⟨u₁, v₁, w₁, rfl⟩ ⟨u₂, v₂, w₂, rfl⟩
      exact ⟨u₁ + u₂, v₁ + v₂, w₁ + w₂, by simp only [add_zsmul]; abel⟩
    · rintro _ _ ⟨u, v, w, rfl⟩
      exact ⟨-u, -v, -w, by simp only [neg_zsmul]; abel⟩
  · rintro ⟨u, v, w, rfl⟩
    exact AddSubgroup.add_mem _
      (AddSubgroup.add_mem _
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) u)
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) v))
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) w)

private lemma range_fin2 {K : Type*} (b : Fin 2 → K) : Set.range b = {b 0, b 1} := by
  ext x; simp [Fin.exists_fin_two, eq_comm]

private lemma range_fin3 {K : Type*} (b : Fin 3 → K) : Set.range b = {b 0, b 1, b 2} := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma li2_eq {K : Type*} [Field K] [Algebra ℚ K] {α β : K}
    (hli : LinearIndependent ℚ ![α, β]) {p₁ q₁ p₂ q₂ : ℚ}
    (h : p₁ • α + q₁ • β = p₂ • α + q₂ • β) : p₁ = p₂ ∧ q₁ = q₂ := by
  have h0 : (p₁ - p₂) • α + (q₁ - q₂) • β = 0 := by
    rw [sub_smul, sub_smul]; linear_combination h
  have hsum : ∑ i : Fin 2, (![p₁ - p₂, q₁ - q₂] i) • (![α, β] i) = 0 := by
    simpa [Fin.sum_univ_two] using h0
  have hall := Fintype.linearIndependent_iff.mp hli _ hsum
  exact ⟨sub_eq_zero.mp (by simpa using hall 0), sub_eq_zero.mp (by simpa using hall 1)⟩

private lemma quad_order_monogenic {K : Type*} [Field K] [Algebra ℚ K]
    (O : Subring K) (hO : IsFullLattice 2 O.toAddSubgroup) :
    ∃ θ ∈ O, O = Subring.closure {θ} := by
  have : CharZero K := ⟨fun a b h => Nat.cast_injective (R := ℚ) ((algebraMap ℚ K).injective (by simpa [map_natCast] using h))⟩
  obtain ⟨b, hli, hOeq⟩ := hO
  let α := b 0
  let β := b 1
  have hli' : LinearIndependent ℚ ![α, β] := by
    convert hli using 1; ext i; fin_cases i <;> rfl
  have hmem : ∀ x : K, x ∈ O ↔ ∃ m n : ℤ, x = m • α + n • β := by
    intro x
    change x ∈ O.toAddSubgroup ↔ _
    rw [hOeq, range_fin2, mem_closure_pair]
  have hα : α ∈ O := (hmem α).mpr ⟨1, 0, by simp⟩
  have hβ : β ∈ O := (hmem β).mpr ⟨0, 1, by simp⟩
  obtain ⟨m, n, h1eq⟩ := (hmem 1).mp O.one_mem
  have hgcd : Int.gcd m n = 1 := by
    by_contra hne
    have hpos : 0 < Int.gcd m n := by
      by_contra hz
      have : Int.gcd m n = 0 := by omega
      have hm0 : m = 0 := Int.gcd_eq_zero_iff.mp this |>.1
      have hn0 : n = 0 := Int.gcd_eq_zero_iff.mp this |>.2
      rw [hm0, hn0] at h1eq; simp at h1eq
    set d : ℕ := Int.gcd m n
    have hd2 : 2 ≤ d := by omega
    have hdm : (d : ℤ) ∣ m := Int.gcd_dvd_left m n
    have hdn : (d : ℤ) ∣ n := Int.gcd_dvd_right m n
    obtain ⟨m', hm'⟩ := hdm
    obtain ⟨n', hn'⟩ := hdn
    let w : K := m' • α + n' • β
    have hwO : w ∈ O := (hmem w).mpr ⟨m', n', rfl⟩
    have hdw : (d : K) * w = 1 := by
      have : (d : ℤ) • w = 1 := by
        dsimp only [w]; rw [smul_add, smul_smul, smul_smul, ← hm', ← hn', ← h1eq]
      simpa [zsmul_eq_mul] using this
    have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw_eq : w = (d : K)⁻¹ := by
      calc w = (d : K)⁻¹ * ((d : K) * w) := by rw [← mul_assoc, inv_mul_cancel₀ hdK, one_mul]
        _ = (d : K)⁻¹ := by rw [hdw, mul_one]
    have hpow_dvd : ∀ k : ℕ, (d : ℤ) ^ k ∣ m ∧ (d : ℤ) ^ k ∣ n := by
      intro k
      have hwk : w ^ k ∈ O := O.pow_mem hwO k
      obtain ⟨ak, bk, hwk_eq⟩ := (hmem (w ^ k)).mp hwk
      have hdk : (d : K) ^ k * w ^ k = 1 := by rw [← mul_pow, hdw, one_pow]
      have h1' : ((d : ℤ) ^ k * ak : ℤ) • α + ((d : ℤ) ^ k * bk : ℤ) • β = m • α + n • β := by
        calc ((d : ℤ) ^ k * ak : ℤ) • α + ((d : ℤ) ^ k * bk : ℤ) • β
            = (d : ℤ) ^ k • (ak • α + bk • β) := by rw [smul_add, smul_smul, smul_smul]
          _ = (d : K) ^ k * w ^ k := by rw [← hwk_eq, zsmul_eq_mul]; push_cast; rfl
          _ = 1 := hdk
          _ = m • α + n • β := h1eq
      have hq : (((d : ℤ) ^ k * ak : ℤ) : ℚ) • α + (((d : ℤ) ^ k * bk : ℤ) : ℚ) • β =
          (m : ℚ) • α + (n : ℚ) • β := by
        simpa [Algebra.smul_def, zsmul_eq_mul, map_mul, map_pow, map_natCast, map_intCast] using h1'
      obtain ⟨hpm, hpn⟩ := li2_eq hli' hq
      have hmZ : (d : ℤ) ^ k * ak = m := by exact_mod_cast hpm
      have hnZ : (d : ℤ) ^ k * bk = n := by exact_mod_cast hpn
      exact ⟨⟨ak, hmZ.symm⟩, ⟨bk, hnZ.symm⟩⟩
    have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
      by_contra hall; push Not at hall
      rw [hall.1, hall.2] at h1eq; simp at h1eq
    rcases hmn_ne with hm0 | hn0
    · have h1 := (hpow_dvd (m.natAbs + 1)).1
      have hle : d ^ (m.natAbs + 1) ≤ m.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) (by
          have hnat : ((d ^ (m.natAbs + 1) : ℕ) : ℤ) ∣ m := by simpa using h1
          exact Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_natCast] using Int.dvd_natAbs.mpr hnat))
      have hgt : m.natAbs < d ^ (m.natAbs + 1) := by
        calc m.natAbs < 2 ^ m.natAbs := Nat.lt_two_pow_self
          _ ≤ 2 ^ (m.natAbs + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
          _ ≤ d ^ (m.natAbs + 1) := Nat.pow_le_pow_left hd2 _
      omega
    · have h1 := (hpow_dvd (n.natAbs + 1)).2
      have hle : d ^ (n.natAbs + 1) ≤ n.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) (by
          have hnat : ((d ^ (n.natAbs + 1) : ℕ) : ℤ) ∣ n := by simpa using h1
          exact Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_natCast] using Int.dvd_natAbs.mpr hnat))
      have hgt : n.natAbs < d ^ (n.natAbs + 1) := by
        calc n.natAbs < 2 ^ n.natAbs := Nat.lt_two_pow_self
          _ ≤ 2 ^ (n.natAbs + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
          _ ≤ d ^ (n.natAbs + 1) := Nat.pow_le_pow_left hd2 _
      omega
  let p : ℤ := -Int.gcdB m n
  let q : ℤ := Int.gcdA m n
  have hdet : m * q - n * p = 1 := by
    have h := Int.gcd_eq_gcd_ab m n
    rw [hgcd] at h; push_cast at h
    dsimp only [p, q]; linarith
  let θ : K := p • α + q • β
  have hθ : θ ∈ O := (hmem θ).mpr ⟨p, q, rfl⟩
  refine ⟨θ, hθ, ?_⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨u, v, rfl⟩ := (hmem x).mp hx
    have hα_eq : α = q • (1 : K) - n • θ := by
      rw [h1eq]; dsimp only [θ]; simp only [zsmul_eq_mul]; push_cast
      have hd : (q : K) * m - (n : K) * p = 1 := by exact_mod_cast (show q * m - n * p = 1 by linarith)
      linear_combination -α * hd
    have hβ_eq : β = (-p) • (1 : K) + m • θ := by
      rw [h1eq]; dsimp only [θ]; simp only [zsmul_eq_mul]; push_cast
      have hd : (m : K) * q - (n : K) * p = 1 := by exact_mod_cast hdet
      linear_combination -β * hd
    have h1_mem : (1 : K) ∈ Subring.closure {θ} := Subring.one_mem _
    have hθ_mem : θ ∈ Subring.closure {θ} := Subring.subset_closure (by simp)
    rw [hα_eq, hβ_eq]
    exact Subring.add_mem _
      (Subring.zsmul_mem _ (Subring.sub_mem _ (Subring.zsmul_mem _ h1_mem q) (Subring.zsmul_mem _ hθ_mem n)) u)
      (Subring.zsmul_mem _ (Subring.add_mem _ (Subring.zsmul_mem _ h1_mem (-p)) (Subring.zsmul_mem _ hθ_mem m)) v)
  · exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hθ)

private lemma quad_lattice_invertible {K : Type*} [Field K] [Algebra ℚ K]
    (hdim : Module.finrank ℚ K = 2) (L : AddSubgroup K) (hL : IsFullLattice 2 L) :
    ∃ L' : AddSubgroup K, fracMul L L' = (multRing L).toAddSubgroup := by
  have : CharZero K := ⟨fun a b h => Nat.cast_injective (R := ℚ) ((algebraMap ℚ K).injective (by simpa [map_natCast] using h))⟩
  have : Module.Finite ℚ K := Module.finite_of_finrank_pos (by omega)
  obtain ⟨b, hli, hLeq⟩ := hL
  let α : K := b 0
  let β : K := b 1
  have hli' : LinearIndependent ℚ ![α, β] := by
    convert hli using 1; ext i; fin_cases i <;> rfl
  have hα_ne : α ≠ 0 := by
    have h0 : (0 : Fin 2) ∈ Set.univ := Set.mem_univ _
    exact hli'.ne_zero 0
  have hmem : ∀ x : K, x ∈ L ↔ ∃ m n : ℤ, x = m • α + n • β := by
    intro x; rw [hLeq, range_fin2, mem_closure_pair]
  let τ : K := β / α
  have hβ_eq : β = α * τ := by dsimp only [τ]; field_simp [hα_ne]
  have hli_τ : LinearIndependent ℚ ![1, τ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • (1 : K) + c 1 • τ = 0 := by simpa [Fin.sum_univ_two] using hc
    have h1 : c 0 • α + c 1 • β = 0 := by
      have := congrArg (α * ·) h0
      rw [mul_zero, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← hβ_eq] at this
      exact this
    obtain ⟨hc0, hc1⟩ := li2_eq hli' (show c 0 • α + c 1 • β = (0 : ℚ) • α + (0 : ℚ) • β by simpa using h1)
    intro i; fin_cases i <;> assumption
  -- Quadratic dependence among 1, τ, τ²
  have hnot_li : ¬ LinearIndependent ℚ ![1, τ, τ ^ 2] := by
    intro h3
    have hle := h3.fintype_card_le_finrank
    rw [Fintype.card_fin, hdim] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨r, hr_sum, i0, hi0⟩ := hnot_li
  have hr_eq : r 0 • (1 : K) + r 1 • τ + r 2 • τ ^ 2 = 0 := by
    simpa [Fin.sum_univ_three] using hr_sum
  have hr2_ne : r 2 ≠ 0 := by
    intro hr2
    rw [hr2, zero_smul, add_zero] at hr_eq
    have hall := Fintype.linearIndependent_iff.mp hli_τ ![r 0, r 1] (by simpa [Fin.sum_univ_two] using hr_eq)
    fin_cases i0
    · exact hi0 (by simpa using hall 0)
    · exact hi0 (by simpa using hall 1)
    · exact hi0 hr2
  let sQ : ℚ := r 1 / r 2
  let tQ : ℚ := r 0 / r 2
  have hτ_q : τ ^ 2 + sQ • τ + tQ • (1 : K) = 0 := by
    have h0 : algebraMap ℚ K (r 2)⁻¹ *
        (algebraMap ℚ K (r 0) * 1 + algebraMap ℚ K (r 1) * τ + algebraMap ℚ K (r 2) * τ ^ 2) = 0 := by
      have hr' : algebraMap ℚ K (r 0) * 1 + algebraMap ℚ K (r 1) * τ + algebraMap ℚ K (r 2) * τ ^ 2 = 0 := by
        simpa only [Algebra.smul_def] using hr_eq
      rw [hr', mul_zero]
    have hcancel : algebraMap ℚ K (r 2)⁻¹ * algebraMap ℚ K (r 2) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hr2_ne, map_one]
    simp only [Algebra.smul_def, sQ, tQ, div_eq_inv_mul, map_mul]
    linear_combination h0 - τ ^ 2 * hcancel
  -- Clear denominators and divide out gcd
  let D : ℕ := sQ.den * tQ.den
  have hD_pos : 0 < D := Nat.mul_pos sQ.pos tQ.pos
  let a' : ℤ := D
  let b' : ℤ := sQ.num * tQ.den
  let c' : ℤ := tQ.num * sQ.den
  have hb'_eq : (b' : ℚ) = (D : ℚ) * sQ := by
    have := sQ.mul_den_eq_num; dsimp only [b', D]; push_cast
    calc (sQ.num : ℚ) * tQ.den = (sQ * sQ.den) * tQ.den := by rw [this]
      _ = (sQ.den * tQ.den) * sQ := by ring
  have hc'_eq : (c' : ℚ) = (D : ℚ) * tQ := by
    have := tQ.mul_den_eq_num; dsimp only [c', D]; push_cast
    calc (tQ.num : ℚ) * sQ.den = (tQ * tQ.den) * sQ.den := by rw [this]
      _ = (sQ.den * tQ.den) * tQ := by ring
  have hquad' : a' • τ ^ 2 + b' • τ + c' • (1 : K) = 0 := by
    have h0 : algebraMap ℚ K (D : ℚ) * (τ ^ 2 + algebraMap ℚ K sQ * τ + algebraMap ℚ K tQ * 1) = 0 := by
      have ht' : τ ^ 2 + algebraMap ℚ K sQ * τ + algebraMap ℚ K tQ * 1 = 0 := by
        simpa only [Algebra.smul_def] using hτ_q
      rw [ht', mul_zero]
    have hbK : (b' : K) = algebraMap ℚ K (D : ℚ) * algebraMap ℚ K sQ := by
      rw [← map_mul, ← hb'_eq, map_intCast]
    have hcK : (c' : K) = algebraMap ℚ K (D : ℚ) * algebraMap ℚ K tQ := by
      rw [← map_mul, ← hc'_eq, map_intCast]
    simp only [zsmul_eq_mul, a', Int.cast_natCast]
    rw [show ((D : ℕ) : K) = algebraMap ℚ K (D : ℚ) by simp [map_natCast], hbK, hcK]
    linear_combination h0
  let g : ℕ := Int.gcd a' (Int.gcd b' c')
  have hg_pos : 0 < g := by
    have hga : 0 < Int.gcd a' (Int.gcd b' c') := by
      by_contra hz
      have := Int.gcd_eq_zero_iff.mp (show Int.gcd a' (Int.gcd b' c') = 0 by omega)
      have ha'0 : a' = 0 := this.1
      dsimp only [a'] at ha'0; omega
    exact hga
  obtain ⟨a, ha_eq⟩ := Int.gcd_dvd_left a' (Int.gcd b' c')
  have hgd_bc : (g : ℤ) ∣ (Int.gcd b' c' : ℤ) := Int.gcd_dvd_right a' (Int.gcd b' c')
  obtain ⟨bZ, hb_eq⟩ := dvd_trans hgd_bc (Int.gcd_dvd_left b' c')
  obtain ⟨cZ, hc_eq⟩ := dvd_trans hgd_bc (Int.gcd_dvd_right b' c')
  have hquad : a • τ ^ 2 + bZ • τ + cZ • (1 : K) = 0 := by
    have hgK : (g : K) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have h0 : (g : K) * (a • τ ^ 2 + bZ • τ + cZ • (1 : K)) = 0 := by
      calc (g : K) * (a • τ ^ 2 + bZ • τ + cZ • (1 : K))
          = ((g : ℤ) * a) • τ ^ 2 + ((g : ℤ) * bZ) • τ + ((g : ℤ) * cZ) • (1 : K) := by
              simp only [zsmul_eq_mul]; push_cast; ring
        _ = a' • τ ^ 2 + b' • τ + c' • (1 : K) := by rw [← ha_eq, ← hb_eq, ← hc_eq]
        _ = 0 := hquad'
    exact (mul_eq_zero.mp h0).resolve_left hgK
  have hgcd_abc : Int.gcd a (Int.gcd bZ cZ) = 1 := by
    set d : ℕ := Int.gcd a (Int.gcd bZ cZ)
    have hda : (g * d : ℤ) ∣ a' := by
      obtain ⟨k, hk⟩ := Int.gcd_dvd_left a (Int.gcd bZ cZ)
      exact ⟨k, by rw [ha_eq, hk]; ring⟩
    have hdb : (g * d : ℤ) ∣ b' := by
      obtain ⟨k, hk⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd bZ cZ)) (Int.gcd_dvd_left bZ cZ)
      exact ⟨k, by rw [hb_eq, hk]; ring⟩
    have hdc : (g * d : ℤ) ∣ c' := by
      obtain ⟨k, hk⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd bZ cZ)) (Int.gcd_dvd_right bZ cZ)
      exact ⟨k, by rw [hc_eq, hk]; ring⟩
    have hgd_nat : g * d ∣ g :=
      Int.dvd_gcd hda (Int.ofNat_dvd.mpr (Int.dvd_gcd hdb hdc))
    have : d ∣ 1 := by
      have hnat : g * d ∣ g * 1 := by rwa [mul_one]
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hnat
    exact Nat.dvd_one.mp this
  have hbezout : ∃ p q r : ℤ, p * a + q * bZ + r * cZ = 1 := by
    have h1 := Int.gcd_eq_gcd_ab a (Int.gcd bZ cZ)
    have h2 := Int.gcd_eq_gcd_ab bZ cZ
    rw [hgcd_abc] at h1
    refine ⟨Int.gcdA a (Int.gcd bZ cZ),
      Int.gcdB a (Int.gcd bZ cZ) * Int.gcdA bZ cZ,
      Int.gcdB a (Int.gcd bZ cZ) * Int.gcdB bZ cZ, ?_⟩
    have h1' : (1 : ℤ) = a * Int.gcdA a (Int.gcd bZ cZ) + (Int.gcd bZ cZ : ℤ) * Int.gcdB a (Int.gcd bZ cZ) := by
      exact_mod_cast h1
    have h2' : (Int.gcd bZ cZ : ℤ) = bZ * Int.gcdA bZ cZ + cZ * Int.gcdB bZ cZ := by
      exact_mod_cast h2
    calc Int.gcdA a (Int.gcd bZ cZ) * a +
          Int.gcdB a (Int.gcd bZ cZ) * Int.gcdA bZ cZ * bZ +
          Int.gcdB a (Int.gcd bZ cZ) * Int.gcdB bZ cZ * cZ
        = a * Int.gcdA a (Int.gcd bZ cZ) +
            (bZ * Int.gcdA bZ cZ + cZ * Int.gcdB bZ cZ) * Int.gcdB a (Int.gcd bZ cZ) := by ring
      _ = a * Int.gcdA a (Int.gcd bZ cZ) + (Int.gcd bZ cZ : ℤ) * Int.gcdB a (Int.gcd bZ cZ) := by rw [← h2']
      _ = 1 := h1'.symm
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ha_eq; dsimp only [a'] at ha_eq; omega
  have haK : (a : K) ≠ 0 := by exact_mod_cast ha_ne
  have haτ_sq : (a : K) * τ ^ 2 = -(bZ : K) * τ - (cZ : K) := by
    simp only [zsmul_eq_mul, mul_one] at hquad; linear_combination hquad
  -- Characterize multRing L = ℤ + ℤ(a τ)
  have hO_mem : ∀ x : K, x ∈ multRing L ↔ ∃ u v : ℤ, x = u • (1 : K) + v • ((a : K) * τ) := by
    intro x
    constructor
    · intro hx
      have hxa : x * α ∈ L := hx α ((hmem α).mpr ⟨1, 0, by simp⟩)
      have hxb : x * β ∈ L := hx β ((hmem β).mpr ⟨0, 1, by simp⟩)
      obtain ⟨u, v, huv⟩ := (hmem (x * α)).mp hxa
      obtain ⟨w, z, hwz⟩ := (hmem (x * β)).mp hxb
      have hx_eq : x = (u : K) + (v : K) * τ := by
        have : x * α = ((u : K) + (v : K) * τ) * α := by
          rw [huv, hβ_eq]; simp only [zsmul_eq_mul]; ring
        exact mul_right_cancel₀ hα_ne this
      have hrel : ((a : K) * (w : K) + (v : K) * (cZ : K)) +
          ((a : K) * (z : K) - (a : K) * (u : K) + (v : K) * (bZ : K)) * τ = 0 := by
        have h1 : (a : K) * (x * β) = (a : K) * (w • α + z • β) := congrArg ((a : K) * ·) hwz
        rw [hx_eq, hβ_eq] at h1
        have h2 : (a : K) * (((u : K) + (v : K) * τ) * (α * τ)) =
            α * ((a : K) * (u : K) * τ + (v : K) * ((a : K) * τ ^ 2)) := by ring
        rw [h2, haτ_sq] at h1
        have h3 : (a : K) * (w • α + z • (α * τ)) =
            α * ((a : K) * (w : K) + (a : K) * (z : K) * τ) := by
          simp only [zsmul_eq_mul]; ring
        rw [h3] at h1
        have h4 := mul_left_cancel₀ hα_ne h1
        linear_combination -h4
      have hq : (((a * w + v * cZ : ℤ) : ℚ)) • (1 : K) +
          (((a * z - a * u + v * bZ : ℤ) : ℚ)) • τ = (0 : ℚ) • (1 : K) + (0 : ℚ) • τ := by
        simpa [Algebra.smul_def, map_add, map_sub, map_mul] using hrel
      obtain ⟨hc0, hc1⟩ := li2_eq hli_τ hq
      have hZ0 : a * w + v * cZ = 0 := by exact_mod_cast hc0
      have hZ1 : a * z - a * u + v * bZ = 0 := by exact_mod_cast hc1
      have hdvdc : a ∣ v * cZ := ⟨-w, by linarith⟩
      have hdvdb : a ∣ v * bZ := ⟨u - z, by linarith⟩
      obtain ⟨p, q, r, hpqr⟩ := hbezout
      have hdvdv : a ∣ v := by
        obtain ⟨kb, hkb⟩ := hdvdb
        obtain ⟨kc, hkc⟩ := hdvdc
        exact ⟨p * v + q * kb + r * kc, by
          calc v = (p * a + q * bZ + r * cZ) * v := by rw [hpqr, one_mul]
            _ = p * a * v + q * (v * bZ) + r * (v * cZ) := by ring
            _ = p * a * v + q * (a * kb) + r * (a * kc) := by rw [hkb, hkc]
            _ = a * (p * v + q * kb + r * kc) := by ring⟩
      obtain ⟨k, rfl⟩ := hdvdv
      exact ⟨u, k, by rw [hx_eq]; simp only [zsmul_eq_mul, mul_one]; push_cast; ring⟩
    · rintro ⟨u, v, rfl⟩ y hy
      obtain ⟨m, n, rfl⟩ := (hmem y).mp hy
      refine (hmem _).mpr ⟨u * m - v * n * cZ, u * n + v * (a * m - bZ * n), ?_⟩
      rw [hβ_eq]; simp only [zsmul_eq_mul, mul_one]; push_cast
      linear_combination (v : K) * (n : K) * α * haτ_sq
  -- Define the inverse lattice L' = ℤ(a/α) + ℤ((-bZ - a τ)/α)
  let g1 : K := (a : K) / α
  let g2 : K := (-(bZ : K) - (a : K) * τ) / α
  let L' : AddSubgroup K := AddSubgroup.closure {g1, g2}
  refine ⟨L', ?_⟩
  apply le_antisymm
  · refine (AddSubgroup.closure_le (multRing L).toAddSubgroup).mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨m, n, rfl⟩ := (hmem x).mp hx
    obtain ⟨s, t, rfl⟩ := (mem_closure_pair g1 g2 y).mp hy
    change _ ∈ multRing L
    refine (hO_mem _).mpr ⟨m * s * a - m * t * bZ + n * t * cZ, n * s - m * t, ?_⟩
    rw [hβ_eq]; dsimp only [g1, g2]
    simp only [zsmul_eq_mul, mul_one]; push_cast
    field_simp [hα_ne]
    linear_combination -(n : K) * (t : K) * haτ_sq
  · intro z hz
    obtain ⟨u, v, rfl⟩ := (hO_mem z).mp hz
    have ha_mem : (a : K) ∈ fracMul L L' := by
      have : (a : K) = α * g1 := by dsimp only [g1]; field_simp [hα_ne]
      rw [this]
      exact AddSubgroup.subset_closure
        ⟨α, (hmem α).mpr ⟨1, 0, by simp⟩, g1, AddSubgroup.subset_closure (by simp), rfl⟩
    have haτ_mem : (a : K) * τ ∈ fracMul L L' := by
      have : (a : K) * τ = β * g1 := by rw [hβ_eq]; dsimp only [g1]; field_simp [hα_ne]
      rw [this]
      exact AddSubgroup.subset_closure
        ⟨β, (hmem β).mpr ⟨0, 1, by simp⟩, g1, AddSubgroup.subset_closure (by simp), rfl⟩
    have hαg2_mem : -(bZ : K) - (a : K) * τ ∈ fracMul L L' := by
      have : -(bZ : K) - (a : K) * τ = α * g2 := by dsimp only [g2]; field_simp [hα_ne]
      rw [this]
      exact AddSubgroup.subset_closure
        ⟨α, (hmem α).mpr ⟨1, 0, by simp⟩, g2, AddSubgroup.subset_closure (by simp), rfl⟩
    have hb_mem : (bZ : K) ∈ fracMul L L' := by
      have : (bZ : K) = -((-(bZ : K) - (a : K) * τ) + (a : K) * τ) := by ring
      rw [this]
      exact AddSubgroup.neg_mem _ (AddSubgroup.add_mem _ hαg2_mem haτ_mem)
    obtain ⟨p, q, r, hpqr⟩ := hbezout
    have h1_mem : (1 : K) ∈ fracMul L L' := by
      have hc_mem : (cZ : K) ∈ fracMul L L' := by
        have : (cZ : K) = β * g2 := by
          rw [hβ_eq]; dsimp only [g2]; field_simp [hα_ne]
          linear_combination haτ_sq
        rw [this]
        exact AddSubgroup.subset_closure
          ⟨β, (hmem β).mpr ⟨0, 1, by simp⟩, g2, AddSubgroup.subset_closure (by simp), rfl⟩
      have : (1 : K) = p • (a : K) + q • (bZ : K) + r • (cZ : K) := by
        have := congrArg (Int.cast (R := K)) hpqr
        simpa [zsmul_eq_mul] using this.symm
      rw [this]
      exact AddSubgroup.add_mem _
        (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ ha_mem p)
          (AddSubgroup.zsmul_mem _ hb_mem q))
        (AddSubgroup.zsmul_mem _ hc_mem r)
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ h1_mem u)
      (AddSubgroup.zsmul_mem _ haτ_mem v)

private lemma qcube2_finrank : Module.finrank ℚ QCube2 = 3 := by
  let e : QCube2 ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun x => ![x.c0, x.c1, x.c2]
      invFun := fun f => ⟨f 0, f 1, f 2⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [qsmul_c0, qsmul_c1, qsmul_c2] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma cubic_counterexample :
    ∃ (O : Subring QCube2) (I : AddSubgroup QCube2),
      IsFullLattice 3 O.toAddSubgroup ∧
      IsFullLattice 3 I ∧
      I ≤ O.toAddSubgroup ∧
      multRing I = O ∧
      (∀ θ ∈ O, O ≠ Subring.closure {θ}) ∧
      (∀ J : AddSubgroup QCube2, fracMul I J ≠ O.toAddSubgroup) := by
  let O : Subring QCube2 :=
    { carrier := { x | ∃ u v w : ℤ, x = ⟨u, 2 * v, 2 * w⟩ }
      mul_mem' := by
        rintro _ _ ⟨u₁, v₁, w₁, rfl⟩ ⟨u₂, v₂, w₂, rfl⟩
        refine ⟨u₁ * u₂ + 8 * v₁ * w₂ + 8 * w₁ * v₂,
          u₁ * v₂ + v₁ * u₂ + 4 * w₁ * w₂,
          u₁ * w₂ + 2 * v₁ * v₂ + w₁ * u₂, ?_⟩
        apply qcube2_ext <;> simp only [qm_c0, qm_c1, qm_c2] <;> push_cast <;> ring
      one_mem' := ⟨1, 0, 0, by apply qcube2_ext <;> simp only [q1_c0, q1_c1, q1_c2] <;> norm_num⟩
      add_mem' := by
        rintro _ _ ⟨u₁, v₁, w₁, rfl⟩ ⟨u₂, v₂, w₂, rfl⟩
        refine ⟨u₁ + u₂, v₁ + v₂, w₁ + w₂, ?_⟩
        apply qcube2_ext <;> simp only [qa_c0, qa_c1, qa_c2] <;> push_cast <;> ring
      zero_mem' := ⟨0, 0, 0, by apply qcube2_ext <;> simp only [q0_c0, q0_c1, q0_c2] <;> norm_num⟩
      neg_mem' := by
        rintro _ ⟨u, v, w, rfl⟩
        refine ⟨-u, -v, -w, ?_⟩
        apply qcube2_ext <;> simp only [qn_c0, qn_c1, qn_c2] <;> push_cast <;> ring }
  let I : AddSubgroup QCube2 :=
    { carrier := { x | ∃ u v w : ℤ, x = ⟨8 * u, 2 * v, 2 * w⟩ }
      add_mem' := by
        rintro _ _ ⟨u₁, v₁, w₁, rfl⟩ ⟨u₂, v₂, w₂, rfl⟩
        refine ⟨u₁ + u₂, v₁ + v₂, w₁ + w₂, ?_⟩
        apply qcube2_ext <;> simp only [qa_c0, qa_c1, qa_c2] <;> push_cast <;> ring
      zero_mem' := ⟨0, 0, 0, by apply qcube2_ext <;> simp only [q0_c0, q0_c1, q0_c2] <;> norm_num⟩
      neg_mem' := by
        rintro _ ⟨u, v, w, rfl⟩
        refine ⟨-u, -v, -w, ?_⟩
        apply qcube2_ext <;> simp only [qn_c0, qn_c1, qn_c2] <;> push_cast <;> ring }
  have hO_lat : IsFullLattice 3 O.toAddSubgroup := by
    refine ⟨![⟨1, 0, 0⟩, ⟨0, 2, 0⟩, ⟨0, 0, 2⟩], ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrArg QCube2.c0 hc
      have h1 := congrArg QCube2.c1 hc
      have h2 := congrArg QCube2.c2 hc
      simp [Fin.sum_univ_three, qa_c0, qa_c1, qa_c2, q0_c0, q0_c1, q0_c2,
        qsmul_c0, qsmul_c1, qsmul_c2] at h0 h1 h2
      fin_cases i <;> simp <;> linarith
    · ext x
      rw [range_fin3, mem_closure_triple]
      constructor
      · rintro ⟨u, v, w, rfl⟩
        refine ⟨u, v, w, ?_⟩
        apply qcube2_ext <;>
          simp only [qa_c0, qa_c1, qa_c2, qzsmul_c0, qzsmul_c1, qzsmul_c2] <;>
          push_cast <;> ring
      · rintro ⟨u, v, w, rfl⟩
        refine ⟨u, v, w, ?_⟩
        apply qcube2_ext <;>
          simp only [qa_c0, qa_c1, qa_c2, qzsmul_c0, qzsmul_c1, qzsmul_c2] <;>
          push_cast <;> ring
  have hI_lat : IsFullLattice 3 I := by
    refine ⟨![⟨8, 0, 0⟩, ⟨0, 2, 0⟩, ⟨0, 0, 2⟩], ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrArg QCube2.c0 hc
      have h1 := congrArg QCube2.c1 hc
      have h2 := congrArg QCube2.c2 hc
      simp [Fin.sum_univ_three, qa_c0, qa_c1, qa_c2, q0_c0, q0_c1, q0_c2,
        qsmul_c0, qsmul_c1, qsmul_c2] at h0 h1 h2
      fin_cases i <;> simp <;> linarith
    · ext x
      rw [range_fin3, mem_closure_triple]
      constructor
      · rintro ⟨u, v, w, rfl⟩
        refine ⟨u, v, w, ?_⟩
        apply qcube2_ext <;>
          simp only [qa_c0, qa_c1, qa_c2, qzsmul_c0, qzsmul_c1, qzsmul_c2] <;>
          push_cast <;> ring
      · rintro ⟨u, v, w, rfl⟩
        refine ⟨u, v, w, ?_⟩
        apply qcube2_ext <;>
          simp only [qa_c0, qa_c1, qa_c2, qzsmul_c0, qzsmul_c1, qzsmul_c2] <;>
          push_cast <;> ring
  have hIO : I ≤ O.toAddSubgroup := by
    rintro x ⟨u, v, w, rfl⟩
    refine ⟨8 * u, v, w, ?_⟩
    apply qcube2_ext <;> simp only [qm_c0, qm_c1, qm_c2] <;> push_cast <;> ring
  have hmult : multRing I = O := by
    ext x
    constructor
    · intro hx
      have h1 := hx ⟨0, 2, 0⟩ ⟨0, 1, 0, by apply qcube2_ext <;> dsimp only <;> norm_num⟩
      have h2 := hx ⟨0, 0, 2⟩ ⟨0, 0, 1, by apply qcube2_ext <;> dsimp only <;> norm_num⟩
      rcases h1 with ⟨u1, v1, w1, h1e⟩
      rcases h2 with ⟨u2, v2, w2, h2e⟩
      have hc0 : x.c0 = (v1 : ℚ) := by
        have := congrArg QCube2.c1 h1e; rw [qm_c1] at this; dsimp only at this
        push_cast at this; linarith
      have hc1 : x.c1 = 2 * (u2 : ℚ) := by
        have := congrArg QCube2.c0 h2e; rw [qm_c0] at this; dsimp only at this
        push_cast at this; linarith
      have hc2 : x.c2 = 2 * (u1 : ℚ) := by
        have := congrArg QCube2.c0 h1e; rw [qm_c0] at this; dsimp only at this
        push_cast at this; linarith
      exact ⟨v1, u2, u1, qcube2_ext hc0 hc1 hc2⟩
    · rintro ⟨u, v, w, rfl⟩ y ⟨u', v', w', rfl⟩
      refine ⟨u * u' + v * w' + w * v', u * v' + v * (8 * u') + 4 * w * w',
        u * w' + 2 * v * v' + w * (8 * u'), ?_⟩
      apply qcube2_ext <;> simp only [qm_c0, qm_c1, qm_c2] <;> push_cast <;> ring
  have hnonmono : ∀ θ ∈ O, O ≠ Subring.closure {θ} := by
    rintro θ ⟨u, v, w, rfl⟩ heq
    let S : Subring QCube2 :=
      { carrier := { x | ∃ a b c t : ℤ, x = ⟨a, 2 * b, 2 * c⟩ ∧ 2 ∣ (b - t * v) ∧ 2 ∣ (c - t * w) }
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, c₁, t₁, rfl, hb₁, hc₁⟩ ⟨a₂, b₂, c₂, t₂, rfl, hb₂, hc₂⟩
          refine ⟨a₁ * a₂ + 8 * b₁ * c₂ + 8 * c₁ * b₂,
            a₁ * b₂ + b₁ * a₂ + 4 * c₁ * c₂,
            a₁ * c₂ + 2 * b₁ * b₂ + c₁ * a₂,
            a₁ * t₂ + a₂ * t₁, ?_, ?_, ?_⟩
          · apply qcube2_ext <;> simp only [qm_c0, qm_c1, qm_c2] <;> push_cast <;> ring
          · obtain ⟨kb1, hkb1⟩ := hb₁; obtain ⟨kb2, hkb2⟩ := hb₂
            exact ⟨a₁ * kb2 + a₂ * kb1 + 2 * c₁ * c₂, by linear_combination a₁ * hkb2 + a₂ * hkb1⟩
          · obtain ⟨kc1, hkc1⟩ := hc₁; obtain ⟨kc2, hkc2⟩ := hc₂
            exact ⟨a₁ * kc2 + a₂ * kc1 + b₁ * b₂, by linear_combination a₁ * hkc2 + a₂ * hkc1⟩
        one_mem' := ⟨1, 0, 0, 0, by apply qcube2_ext <;> simp only [q1_c0, q1_c1, q1_c2] <;> norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, c₁, t₁, rfl, hb₁, hc₁⟩ ⟨a₂, b₂, c₂, t₂, rfl, hb₂, hc₂⟩
          refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, t₁ + t₂, ?_, ?_, ?_⟩
          · apply qcube2_ext <;> simp only [qa_c0, qa_c1, qa_c2] <;> push_cast <;> ring
          · obtain ⟨kb1, hkb1⟩ := hb₁; obtain ⟨kb2, hkb2⟩ := hb₂
            exact ⟨kb1 + kb2, by linarith⟩
          · obtain ⟨kc1, hkc1⟩ := hc₁; obtain ⟨kc2, hkc2⟩ := hc₂
            exact ⟨kc1 + kc2, by linarith⟩
        zero_mem' := ⟨0, 0, 0, 0, by apply qcube2_ext <;> simp only [q0_c0, q0_c1, q0_c2] <;> norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
        neg_mem' := by
          rintro _ ⟨a, b, c, t, rfl, hb, hc⟩
          refine ⟨-a, -b, -c, -t, ?_, ?_, ?_⟩
          · apply qcube2_ext <;> simp only [qn_c0, qn_c1, qn_c2] <;> push_cast <;> ring
          · obtain ⟨kb, hkb⟩ := hb; exact ⟨-kb, by linarith⟩
          · obtain ⟨kc, hkc⟩ := hc; exact ⟨-kc, by linarith⟩ }
    have hθS : (⟨u, 2 * v, 2 * w⟩ : QCube2) ∈ S :=
      ⟨u, v, w, 1, rfl, ⟨0, by ring⟩, ⟨0, by ring⟩⟩
    have hOS : O ≤ S := by
      rw [heq]; exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hθS)
    have hαO : (⟨0, 2, 0⟩ : QCube2) ∈ O := ⟨0, 1, 0, by apply qcube2_ext <;> dsimp only <;> norm_num⟩
    have hβO : (⟨0, 0, 2⟩ : QCube2) ∈ O := ⟨0, 0, 1, by apply qcube2_ext <;> dsimp only <;> norm_num⟩
    obtain ⟨_, b1, c1, t1, h1e, hb1, hc1⟩ := hOS hαO
    obtain ⟨_, b2, c2, t2, h2e, hb2, hc2⟩ := hOS hβO
    have hb1_eq : b1 = 1 := by
      have := congrArg QCube2.c1 h1e; dsimp only at this; exact_mod_cast (by linarith : (b1 : ℚ) = 1)
    have hc1_eq : c1 = 0 := by
      have := congrArg QCube2.c2 h1e; dsimp only at this; exact_mod_cast (by linarith : (c1 : ℚ) = 0)
    have hb2_eq : b2 = 0 := by
      have := congrArg QCube2.c1 h2e; dsimp only at this; exact_mod_cast (by linarith : (b2 : ℚ) = 0)
    have hc2_eq : c2 = 1 := by
      have := congrArg QCube2.c2 h2e; dsimp only at this; exact_mod_cast (by linarith : (c2 : ℚ) = 1)
    rw [hb1_eq] at hb1; rw [hc1_eq] at hc1; rw [hb2_eq] at hb2; rw [hc2_eq] at hc2
    -- Mod 2: t1*v ≡ 1, t1*w ≡ 0, t2*v ≡ 0, t2*w ≡ 1 — impossible!
    obtain ⟨k1, hk1⟩ := hb1; obtain ⟨k2, hk2⟩ := hc1
    obtain ⟨k3, hk3⟩ := hb2; obtain ⟨k4, hk4⟩ := hc2
    have ht1v : t1 * v = 1 - 2 * k1 := by linarith
    have ht1w : t1 * w = -2 * k2 := by linarith
    have ht2v : t2 * v = -2 * k3 := by linarith
    have ht2w : t2 * w = 1 - 2 * k4 := by linarith
    have hodd : (2 : ℤ) ∣ 1 := by
      refine ⟨k1 + k4 - 2 * k1 * k4 + 2 * k2 * k3, ?_⟩
      have h0 : (t1 * v) * (t2 * w) - (t1 * w) * (t2 * v) = 0 := by ring
      rw [ht1v, ht1w, ht2v, ht2w] at h0
      linarith
    omega
  have hnoninv : ∀ J : AddSubgroup QCube2, fracMul I J ≠ O.toAddSubgroup := by
    intro J heq
    let EvenSub : AddSubgroup QCube2 :=
      { carrier := { x | ∃ k : ℤ, x.c0 = 2 * k }
        add_mem' := by rintro _ _ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩; exact ⟨k₁ + k₂, by change _ + _ = _; rw [h₁, h₂]; push_cast; ring⟩
        zero_mem' := ⟨0, by change (0 : ℚ) = 2 * ((0 : ℤ) : ℚ); norm_num⟩
        neg_mem' := by rintro _ ⟨k, h⟩; exact ⟨-k, by change -_ = _; rw [h]; push_cast; ring⟩ }
    have hle : fracMul I J ≤ EvenSub := by
      unfold fracMul
      refine (AddSubgroup.closure_le EvenSub).mpr ?_
      rintro _ ⟨x, ⟨u, v, w, rfl⟩, y, hy, rfl⟩
      have h1 : (⟨0, 2, 0⟩ : QCube2) * y ∈ O := by
        have hmem1 : (⟨0, 2, 0⟩ : QCube2) * y ∈ fracMul I J :=
          AddSubgroup.subset_closure
            ⟨⟨0, 2, 0⟩, ⟨0, 1, 0, by apply qcube2_ext <;> dsimp only <;> norm_num⟩, y, hy, rfl⟩
        rw [heq] at hmem1; exact hmem1
      have h2 : (⟨0, 0, 2⟩ : QCube2) * y ∈ O := by
        have hmem2 : (⟨0, 0, 2⟩ : QCube2) * y ∈ fracMul I J :=
          AddSubgroup.subset_closure
            ⟨⟨0, 0, 2⟩, ⟨0, 0, 1, by apply qcube2_ext <;> dsimp only <;> norm_num⟩, y, hy, rfl⟩
        rw [heq] at hmem2; exact hmem2
      obtain ⟨_, r0, r1, h1e⟩ := h1
      obtain ⟨_, t1, _, h2e⟩ := h2
      have hr0 : y.c0 = (r0 : ℚ) := by
        have := congrArg QCube2.c1 h1e; rw [qm_c1] at this; dsimp only at this
        push_cast at this; linarith
      have hr1 : y.c1 = (r1 : ℚ) := by
        have := congrArg QCube2.c2 h1e; rw [qm_c2] at this; dsimp only at this
        push_cast at this; linarith
      have h2r2 : 2 * y.c2 = (t1 : ℚ) := by
        have := congrArg QCube2.c1 h2e; rw [qm_c1] at this; dsimp only at this
        push_cast at this; linarith
      refine ⟨4 * u * r0 + v * t1 + 2 * w * r1, ?_⟩
      rw [qm_c0]; dsimp only
      push_cast; rw [hr0, hr1]
      linear_combination (2 * v : ℚ) * h2r2
    have h1O : (1 : QCube2) ∈ O.toAddSubgroup := O.one_mem
    rw [← heq] at h1O
    obtain ⟨k, hk⟩ := hle h1O
    change (1 : ℚ) = 2 * (k : ℚ) at hk
    have : (1 : ℤ) = 2 * k := by exact_mod_cast hk
    omega
  exact ⟨O, I, hO_lat, hI_lat, hIO, hmult, hnonmono, hnoninv⟩

end OMA.P_mo_177945

/-- Solution to `OMA.S_mo_177945.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_177945.main :=
  ⟨fun _ _ _ hdim =>
    ⟨OMA.P_mo_177945.quad_order_monogenic,
     OMA.P_mo_177945.quad_lattice_invertible hdim⟩,
   OMA.P_mo_177945.qcube2_finrank,
   OMA.P_mo_177945.cubic_counterexample⟩
