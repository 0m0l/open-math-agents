import OMAStatements.S_mo_66506
import Mathlib
namespace OMA_H_O
open OMA.S_mo_66506 Matrix

def fl {n : ℕ} (k : Fin n) (v : Bits n) : Bits n := Function.update v k (!v k)
def kk {n : ℕ} (i : Fin (2*n)) : Fin n := ⟨i.1/2, by omega⟩
noncomputable def sg {n : ℕ} (k : Fin n) (v : Bits n) : ℂ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1), (if v j then (-1 : ℂ) else 1)
noncomputable def ph {n : ℕ} (i : Fin (2*n)) (b : Bool) : ℂ :=
  if i.1 % 2 = 0 then 1 else if b then -Complex.I else Complex.I

lemma fl_iff {n : ℕ} (k : Fin n) (u v : Bits n) :
    u = fl k v ↔ (∀ j, j ≠ k → u j = v j) ∧ u k = !v k := by
  unfold fl
  rw [Function.eq_update_iff]
  tauto

lemma g_apply {n : ℕ} (i : Fin (2*n)) (u v : Bits n) :
    gammaMat n i u v = if u = fl (kk i) v then sg (kk i) v * ph i (v (kk i)) else 0 := by
  simp only [fl_iff]
  unfold gammaMat sg ph kk
  dsimp only
  split_ifs <;> simp_all

lemma fl_fl {n : ℕ} (k : Fin n) (v : Bits n) : fl k (fl k v) = v := by
  unfold fl; simp

lemma fl_comm {n : ℕ} (k l : Fin n) (v : Bits n) : fl k (fl l v) = fl l (fl k v) := by
  by_cases h : k = l
  · rw [h]
  · unfold fl
    rw [Function.update_of_ne h, Function.update_of_ne (Ne.symm h), Function.update_comm h]

lemma sg_fl {n : ℕ} (k l : Fin n) (v : Bits n) :
    sg k (fl l v) = (if l < k then -1 else 1) * sg k v := by
  unfold sg
  by_cases h : l < k
  · have hm : l ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1) := by simpa using h
    rw [← Finset.mul_prod_erase _ _ hm, ← Finset.mul_prod_erase _ _ hm, if_pos h, ← mul_assoc]
    congr 1
    · unfold fl; cases hv : v l <;> simp [hv]
    · apply Finset.prod_congr rfl
      intro j hj
      unfold fl
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [if_neg h, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ l := by rintro rfl; exact h (by simpa using hj)
    unfold fl
    rw [Function.update_of_ne this]

lemma sg_sq {n : ℕ} (k : Fin n) (v : Bits n) : sg k v * sg k v = 1 := by
  unfold sg
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  split_ifs <;> simp

lemma sg_star {n : ℕ} (k : Fin n) (v : Bits n) : star (sg k v) = sg k v := by
  unfold sg
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp

lemma g_herm {n : ℕ} (i : Fin (2*n)) : (gammaMat n i)ᴴ = gammaMat n i := by
  ext u v
  rw [conjTranspose_apply, g_apply, g_apply]
  by_cases h : u = fl (kk i) v
  · subst h
    rw [if_pos (fl_fl _ _).symm, if_pos rfl, star_mul', sg_star, sg_fl, if_neg (lt_irrefl _), one_mul]
    congr 1
    unfold ph fl
    cases v (kk i) <;> split_ifs <;> simp_all
  · rw [if_neg h, if_neg, star_zero]
    rintro rfl
    exact h (fl_fl _ _).symm

lemma g_mul {n : ℕ} (i j : Fin (2*n)) (u v : Bits n) :
    (gammaMat n i * gammaMat n j) u v = if u = fl (kk i) (fl (kk j) v) then
      (sg (kk i) (fl (kk j) v) * ph i (fl (kk j) v (kk i))) * (sg (kk j) v * ph j (v (kk j))) else 0 := by
  rw [mul_apply, Finset.sum_eq_single (fl (kk j) v)]
  · rw [g_apply, g_apply, if_pos rfl]
    split_ifs <;> simp
  · intro b _ hb
    rw [g_apply j, if_neg hb, mul_zero]
  · simp

lemma g_cl {n : ℕ} (i j : Fin (2*n)) :
    gammaMat n i * gammaMat n j + gammaMat n j * gammaMat n i = (if i = j then (2 : ℂ) else 0) • 1 := by
  ext u v
  rw [Matrix.add_apply, g_mul, g_mul, fl_comm (kk j) (kk i), Matrix.smul_apply, Matrix.one_apply]
  by_cases hk : kk i = kk j
  · rw [← hk, fl_fl]
    by_cases h : u = v
    · rw [if_pos h, if_pos h, if_pos h]
      simp only [sg_fl, lt_irrefl, if_false, one_mul]
      have hs := sg_sq (kk i) v
      have e : fl (kk i) v (kk i) = !v (kk i) := by unfold fl; simp
      rw [e]
      have key : ph i (!v (kk i)) * ph j (v (kk i)) + ph j (!v (kk i)) * ph i (v (kk i)) = if i = j then 2 else 0 := by
        have h1 : i.1/2 = j.1/2 := congrArg Fin.val hk
        have h2 : i = j ↔ i.1 % 2 = j.1 % 2 := by rw [Fin.ext_iff]; omega
        unfold ph
        simp only [h2]
        rcases Nat.mod_two_eq_zero_or_one i.1 with a | a <;> rcases Nat.mod_two_eq_zero_or_one j.1 with b | b <;>
          cases v (kk i) <;> simp [a, b] <;> norm_num
      rw [smul_eq_mul, mul_one, ← key]
      linear_combination (ph i (!v (kk i)) * ph j (v (kk i)) + ph j (!v (kk i)) * ph i (v (kk i))) * hs
    · simp [h]
  · have hij : i ≠ j := fun h => hk (by rw [h])
    rw [if_neg hij, zero_smul]
    have e1 : fl (kk j) v (kk i) = v (kk i) := by unfold fl; rw [Function.update_of_ne hk]
    have e2 : fl (kk i) v (kk j) = v (kk j) := by unfold fl; rw [Function.update_of_ne (Ne.symm hk)]
    rw [e1, e2, sg_fl, sg_fl]
    split_ifs with a b c
    · exact absurd (lt_trans b c) (lt_irrefl _)
    · ring
    · ring
    · exfalso; omega
    · simp

lemma g_sq {n : ℕ} (i : Fin (2*n)) : gammaMat n i * gammaMat n i = 1 := by
  have h := g_cl i i
  rw [if_pos rfl, ← two_smul ℂ] at h
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) h

noncomputable def P {n : ℕ} (L : List (Fin (2*n))) : Matrix (Bits n) (Bits n) ℂ :=
  L.foldr (fun i acc => gammaMat n i * acc) 1

lemma P_cons {n : ℕ} (a : Fin (2*n)) (L) : P (a :: L) = gammaMat n a * P L := rfl

lemma P_comm {n : ℕ} (i : Fin (2*n)) (L : List (Fin (2*n))) :
    gammaMat n i * P L = ((-1 : ℂ) ^ (L.countP (· ≠ i))) • (P L * gammaMat n i) := by
  induction L with
  | nil => simp [P]
  | cons a L ih =>
    rw [P_cons]
    by_cases h : a = i
    · subst h
      rw [List.countP_cons_of_neg (by simp), mul_assoc, ← mul_smul_comm, ← ih]
    · rw [List.countP_cons_of_pos (by simpa using h), pow_succ]
      have := g_cl i a
      rw [if_neg (Ne.symm h), zero_smul] at this
      rw [← mul_assoc, eq_neg_of_add_eq_zero_left this, neg_mul, mul_assoc, ih, mul_smul_comm, mul_assoc]
      simp

lemma P_self {n : ℕ} (L : List (Fin (2*n))) : (P L)ᴴ * P L = 1 := by
  induction L with
  | nil => simp [P]
  | cons a L ih =>
    rw [P_cons, conjTranspose_mul, g_herm, mul_assoc, ← mul_assoc (gammaMat n a), g_sq, one_mul, ih]

lemma cnt {n : ℕ} (i : Fin (2*n)) (S : Finset (Fin (2*n))) :
    (S.sort (· ≤ ·)).countP (· ≠ i) = (S.erase i).card := by
  rw [← Multiset.coe_countP, Finset.sort_eq, Multiset.countP_eq_card_filter, ← Finset.filter_ne']
  rfl

lemma ex_i {n : ℕ} (S T : Finset (Fin (2*n))) (h : S ≠ T) :
    ∃ i, Odd ((S.erase i).card + (T.erase i).card) := by
  by_contra hc
  push_neg at hc
  simp only [Nat.not_odd_iff_even, Finset.card_erase_eq_ite] at hc
  have hp : ∀ i, i ∈ S → 0 < S.card := fun i hi => Finset.card_pos.2 ⟨i, hi⟩
  have hq : ∀ i, i ∈ T → 0 < T.card := fun i hi => Finset.card_pos.2 ⟨i, hi⟩
  rcases Nat.even_or_odd (S.card + T.card) with e | e
  · apply h
    ext i
    have a := hc i; have b := hp i; have c := hq i
    by_cases x : i ∈ S <;> by_cases y : i ∈ T <;> simp only [x, y, if_true, if_false, true_iff, iff_true, forall_true_left] at * <;> grind
  · have : T = Sᶜ := by
      ext i
      rw [Finset.mem_compl]
      have a := hc i; have b := hp i; have c := hq i
      by_cases x : i ∈ S <;> by_cases y : i ∈ T <;> simp only [x, y, if_true, if_false, forall_true_left] at * <;> grind
    have h2 := Finset.card_add_card_compl S
    rw [← this, Fintype.card_fin] at h2
    grind

lemma tr {n : ℕ} (S T : Finset (Fin (2*n))) :
    trace ((gammaProd n S)ᴴ * gammaProd n T) = if S = T then (2:ℂ)^n else 0 := by
  change trace ((P (S.sort (· ≤ ·)))ᴴ * P (T.sort (· ≤ ·))) = _
  split_ifs with h
  · subst h
    rw [P_self, trace_one]; simp
  · obtain ⟨i, hi⟩ := ex_i S T h
    have h1 := congrArg conjTranspose (P_comm i (S.sort (· ≤ ·)))
    have h2 := P_comm i (T.sort (· ≤ ·))
    rw [cnt] at h1 h2
    rw [conjTranspose_mul, conjTranspose_smul, conjTranspose_mul, g_herm] at h1
    set X := (P (S.sort (· ≤ ·)))ᴴ
    set Y := P (T.sort (· ≤ ·))
    have e1 : trace (X * Y) = trace ((X * gammaMat n i) * (gammaMat n i * Y)) := by
      rw [mul_assoc, ← mul_assoc (gammaMat n i), g_sq, one_mul]
    rw [h1, h2, smul_mul_smul_comm, trace_smul] at e1
    have e2 : trace (gammaMat n i * X * (Y * gammaMat n i)) = trace (X * Y) := by
      rw [trace_mul_comm, mul_assoc, ← mul_assoc (gammaMat n i), g_sq, one_mul, trace_mul_comm]
    rw [e2] at e1
    have : star ((-1:ℂ)^(S.erase i).card) * (-1:ℂ)^(T.erase i).card = -1 := by
      rw [star_pow, star_neg, star_one, ← pow_add, hi.neg_one_pow]
    rw [this, smul_eq_mul] at e1
    linear_combination e1/2

lemma li (n : ℕ) : LinearIndependent ℂ (gammaProd n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have := congrArg (fun M => trace ((gammaProd n S)ᴴ * M)) hc
  simpa [Finset.mul_sum, trace_sum, tr] using this

lemma fr (n : ℕ) : Module.finrank ℂ (Matrix (Bits n) (Bits n) ℂ) = 4 ^ n := by
  rw [Module.finrank_matrix]
  simp [← mul_pow]
  try norm_num

lemma adj (n : ℕ) : Algebra.adjoin ℂ (Set.range (gammaMat n)) = ⊤ := by
  have hs := (li n).span_eq_top_of_card_eq_finrank' (by rw [fr]; simp [pow_mul])
  have hP : ∀ L : List (Fin (2*n)), P L ∈ Algebra.adjoin ℂ (Set.range (gammaMat n)) := by
    intro L
    induction L with
    | nil => exact one_mem _
    | cons a L ih => exact mul_mem (Algebra.subset_adjoin ⟨a, rfl⟩) ih
  have : Submodule.span ℂ (Set.range (gammaProd n)) ≤ Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range (gammaMat n))) := by
    rw [Submodule.span_le]; rintro _ ⟨S, rfl⟩; exact hP _
  rw [hs] at this
  exact eq_top_iff.2 fun x _ => this trivial

lemma biv {n : ℕ} (i j : Fin (2*n)) :
    bivector n i j = ((1:ℂ)/2) • (gammaMat n i * gammaMat n j) - ((1:ℂ)/2 * (if i = j then 1 else 0)) • 1 := by
  have h := g_cl i j
  unfold bivector
  rw [← eq_sub_iff_add_eq'] at h
  rw [h]
  split_ifs <;> module

lemma car {n : ℕ} (p q : Fin n) : carA n p * carA n q + carA n q * carA n p = 0 ∧
     carAStar n p * carAStar n q + carAStar n q * carAStar n p = 0 ∧
     carA n p * carAStar n q + carAStar n q * carA n p = (if p = q then (1 : ℂ) else 0) • 1 ∧
     (carA n p).conjTranspose = carAStar n p := by
  have h1 := g_cl (n := n) ⟨2*p.1, by omega⟩ ⟨2*q.1, by omega⟩
  have h2 := g_cl (n := n) ⟨2*p.1, by omega⟩ ⟨2*q.1+1, by omega⟩
  have h3 := g_cl (n := n) ⟨2*p.1+1, by omega⟩ ⟨2*q.1, by omega⟩
  have h4 := g_cl (n := n) ⟨2*p.1+1, by omega⟩ ⟨2*q.1+1, by omega⟩
  have a1 : (2*p.1 = 2*q.1) ↔ p = q := by rw [Fin.ext_iff]; omega
  have a2 : ¬ (2*p.1 = 2*q.1+1) := by omega
  have a3 : ¬ (2*p.1+1 = 2*q.1) := by omega
  have a4 : (2*p.1+1 = 2*q.1+1) ↔ p = q := by rw [Fin.ext_iff]; omega
  simp only [Fin.mk.injEq, a1, a2, a3, a4, if_false, zero_smul] at h1 h2 h3 h4
  have hI := Complex.I_mul_I
  unfold carA carAStar
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [smul_mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hI]
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num)) ((1:ℂ)/4) • h1 + ((1:ℂ)/4*Complex.I) • h2 + ((1:ℂ)/4*Complex.I) • h3 - ((1:ℂ)/4) • h4
  · simp only [smul_mul_smul_comm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, hI]
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num)) ((1:ℂ)/4) • h1 - ((1:ℂ)/4*Complex.I) • h2 - ((1:ℂ)/4*Complex.I) • h3 - ((1:ℂ)/4) • h4
  · simp only [smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, hI]
    split_ifs at * <;>
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num)) ((1:ℂ)/4) • h1 - ((1:ℂ)/4*Complex.I) • h2 + ((1:ℂ)/4*Complex.I) • h3 + ((1:ℂ)/4) • h4
  · simp [conjTranspose_smul, g_herm, sub_eq_add_neg]
def d {n : ℕ} (i j : Fin (2*n)) : ℂ := if i = j then 1 else 0
lemma d_symm {n : ℕ} (i j : Fin (2*n)) : d i j = d j i := by unfold d; simp [eq_comm]
lemma g_cl' {n : ℕ} (i j : Fin (2*n)) :
    gammaMat n i * gammaMat n j + gammaMat n j * gammaMat n i = (2 * d i j) • 1 := by
  rw [g_cl]; unfold d; split_ifs <;> simp

lemma bb {n : ℕ} (i j k l : Fin (2*n)) :
    bivector n i j * bivector n k l - bivector n k l * bivector n i j =
      d j k • bivector n i l - d j l • bivector n i k - d i k • bivector n j l + d i l • bivector n j k := by
  have h : gammaMat n i * gammaMat n j * (gammaMat n k * gammaMat n l) - gammaMat n k * gammaMat n l * (gammaMat n i * gammaMat n j)
    = gammaMat n i * (gammaMat n j * gammaMat n k + gammaMat n k * gammaMat n j) * gammaMat n l
      - gammaMat n i * gammaMat n k * (gammaMat n j * gammaMat n l + gammaMat n l * gammaMat n j)
      + (gammaMat n i * gammaMat n k + gammaMat n k * gammaMat n i) * (gammaMat n l * gammaMat n j)
      - gammaMat n k * (gammaMat n i * gammaMat n l + gammaMat n l * gammaMat n i) * gammaMat n j := by noncomm_ring
  simp only [g_cl', mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h
  have e1 := g_cl' j l
  have e2 := g_cl' j k
  simp only [biv]
  change (((1:ℂ)/2) • _ - ((1:ℂ)/2 * d i j) • 1) * (((1:ℂ)/2) • _ - ((1:ℂ)/2 * d k l) • 1) - (((1:ℂ)/2) • _ - ((1:ℂ)/2 * d k l) • 1) * (((1:ℂ)/2) • _ - ((1:ℂ)/2 * d i j) • 1) = d j k • (((1:ℂ)/2) • _ - ((1:ℂ)/2 * d i l) • 1) - d j l • (((1:ℂ)/2) • _ - ((1:ℂ)/2 * d i k) • 1) - d i k • (((1:ℂ)/2) • _ - ((1:ℂ)/2 * d j l) • 1) + d i l • (((1:ℂ)/2) • _ - ((1:ℂ)/2 * d j k) • 1)
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  linear_combination (norm := module) ((1:ℂ)/4) • h + (d i k / 2) • e1 - (d i l / 2) • e2

lemma bg {n : ℕ} (i j k : Fin (2*n)) :
    bivector n i j * gammaMat n k - gammaMat n k * bivector n i j = d j k • gammaMat n i - d i k • gammaMat n j := by
  have h : gammaMat n i * gammaMat n j * gammaMat n k - gammaMat n k * (gammaMat n i * gammaMat n j)
    = gammaMat n i * (gammaMat n j * gammaMat n k + gammaMat n k * gammaMat n j) - (gammaMat n i * gammaMat n k + gammaMat n k * gammaMat n i) * gammaMat n j := by noncomm_ring
  simp only [g_cl', mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h
  rw [biv]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  linear_combination (norm := module) ((1:ℂ)/2) • h

lemma so_l {n : ℕ} (A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (M : Matrix (Bits n) (Bits n) ℂ) :
    soToCliff n A * M - M * soToCliff n A = ((1:ℂ)/2) • ∑ i, ∑ j, A i j • (bivector n i j * M - M * bivector n i j) := by
  unfold soToCliff
  simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, smul_sub, Finset.sum_sub_distrib]

lemma skew {n : ℕ} {A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ} (h : Aᵀ = -A) (i j) : A i j = - A j i := by
  have := congrFun (congrFun h j) i
  simpa using this

lemma so_b {n : ℕ} (B : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hB : Bᵀ = -B) (i j : Fin (2*n)) :
    bivector n i j * soToCliff n B - soToCliff n B * bivector n i j =
      ∑ l, B j l • bivector n i l - ∑ l, B i l • bivector n j l := by
  rw [← neg_sub, so_l]
  simp only [bb, d, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e1 : ∑ x, B x j • bivector n x i = ∑ l, B j l • bivector n i l := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [skew hB x j]; unfold bivector; module
  have e2 : ∑ x, B x i • bivector n x j = ∑ l, B i l • bivector n j l := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [skew hB x i]; unfold bivector; module
  have e3 : ∑ x, B j x • bivector n x i = -∑ l, B j l • bivector n i l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold bivector; module
  have e4 : ∑ x, B i x • bivector n x j = -∑ l, B i l • bivector n j l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold bivector; module
  try simp only [e1, e2, e3, e4]
  module

lemma so_hom {n : ℕ} (A B : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    soToCliff n (A * B - B * A) = soToCliff n A * soToCliff n B - soToCliff n B * soToCliff n A := by
  rw [so_l]
  simp only [so_b B hB, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  have t1 : ∑ i, ∑ j, ∑ l, (1/2 * (A i j * B j l)) • bivector n i l = ((1:ℂ)/2) • ∑ i, ∑ l, (A * B) i l • bivector n i l := by
    simp only [mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have t2 : ∑ i, ∑ j, ∑ l, (1/2 * (A i j * B i l)) • bivector n j l = -(((1:ℂ)/2) • ∑ i, ∑ l, (A * B) i l • bivector n i l) := by
    rw [← t1, Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [skew hA j i]; module
  have t3 : ∑ i, ∑ l, (B * A) i l • bivector n i l = -∑ i, ∑ l, (A * B) i l • bivector n i l := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (B * A) j i = (A * B) i j := by
      have h : (A * B)ᵀ = B * A := by rw [transpose_mul, hA, hB, neg_mul_neg]
      rw [← h]; rfl
    rw [this]; unfold bivector; module
  simp only [← mul_assoc] at t1 t2 ⊢
  rw [t1, t2]
  unfold soToCliff
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [t3]; module

lemma so_inj {n : ℕ} (A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hA : Aᵀ = -A) (h : soToCliff n A = 0) : A = 0 := by
  ext l k
  have e := so_l A (gammaMat n k)
  rw [h, zero_mul, mul_zero, sub_zero] at e
  simp only [bg, d, smul_sub, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  have e1 : ∑ x, A k x • gammaMat n x = -∑ x, A x k • gammaMat n x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [skew hA k x]; module
  rw [e1] at e
  have e2 : ∑ x, A x k • gammaMat n x = 0 := by rw [e]; module
  have e3 : (∑ x, A x k • gammaMat n x) * gammaMat n l + gammaMat n l * (∑ x, A x k • gammaMat n x) = (2 * A l k) • 1 := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← smul_add, g_cl]
    simp [ite_smul, smul_smul, mul_comm]
  rw [e2, zero_mul, mul_zero, add_zero] at e3
  have := congrFun (congrFun e3 (fun _ => false)) (fun _ => false)
  simpa using this

noncomputable def ee (n : ℕ) (i : Fin (2*n)) : CliffordAlgebra (stdQuad n) := CliffordAlgebra.ι _ (Pi.single i 1)
lemma sq_apply (n : ℕ) (v) : stdQuad n v = ∑ i, v i * v i := by
  simp [stdQuad, QuadraticMap.sum_apply]
lemma ee_sq (n : ℕ) (i) : ee n i * ee n i = 1 := by
  unfold ee
  rw [CliffordAlgebra.ι_sq_scalar, sq_apply]
  simp [Pi.single_apply]
lemma ee_ac (n : ℕ) (i j) (h : i ≠ j) : ee n i * ee n j = - (ee n j * ee n i) := by
  unfold ee
  rw [eq_neg_iff_add_eq_zero, CliffordAlgebra.ι_mul_ι_add_swap, QuadraticMap.polar]
  simp only [sq_apply, Pi.add_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_zero, map_zero]
  intro x _
  by_cases a : x = i
  · subst a; simp [h]
  · simp [a]
noncomputable def W (n : ℕ) : List (Fin (2*n)) → Submodule ℂ (CliffordAlgebra (stdQuad n))
  | [] => Submodule.span ℂ {1}
  | i :: L => W n L ⊔ (W n L).map (LinearMap.mulLeft ℂ (ee n i))
lemma W_fin (n : ℕ) (L) : FiniteDimensional ℂ (W n L) ∧ Module.finrank ℂ (W n L) ≤ 2 ^ L.length := by
  induction L with
  | nil => exact ⟨by change FiniteDimensional ℂ (Submodule.span ℂ ({1} : Set (CliffordAlgebra (stdQuad n)))); infer_instance, by change Module.finrank ℂ (Submodule.span ℂ ({1} : Set (CliffordAlgebra (stdQuad n)))) ≤ _; simpa using finrank_span_le_card (R := ℂ) ({1} : Set (CliffordAlgebra (stdQuad n)))⟩
  | cons i L ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by change FiniteDimensional ℂ (W n L ⊔ (W n L).map (LinearMap.mulLeft ℂ (ee n i)) : Submodule ℂ (CliffordAlgebra (stdQuad n))); infer_instance, ?_⟩
    change Module.finrank ℂ (W n L ⊔ (W n L).map (LinearMap.mulLeft ℂ (ee n i)) : Submodule ℂ (CliffordAlgebra (stdQuad n))) ≤ _
    have a := Submodule.finrank_add_le_finrank_add_finrank (W n L) ((W n L).map (LinearMap.mulLeft ℂ (ee n i)))
    have b := Submodule.finrank_map_le (LinearMap.mulLeft ℂ (ee n i)) (W n L)
    rw [List.length_cons, pow_succ]; omega
lemma W_one (n : ℕ) (L) : (1 : CliffordAlgebra (stdQuad n)) ∈ W n L := by
  induction L with
  | nil => exact Submodule.mem_span_singleton_self 1
  | cons i L ih => exact Submodule.mem_sup_left ih
lemma W_mul (n : ℕ) (L) : ∀ j ∈ L, ∀ w ∈ W n L, ee n j * w ∈ W n L := by
  induction L with
  | nil => simp
  | cons i L ih =>
    intro j hj w hw
    obtain ⟨a, ha, b, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
    rw [LinearMap.mulLeft_apply, mul_add]
    by_cases h : j = i
    · subst h
      rw [← mul_assoc, ee_sq, one_mul]
      exact add_mem (Submodule.mem_sup_right ⟨a, ha, rfl⟩) (Submodule.mem_sup_left hc)
    · have hj' : j ∈ L := by simpa [h] using hj
      rw [← mul_assoc, ee_ac n j i h, neg_mul, mul_assoc]
      exact add_mem (Submodule.mem_sup_left (ih j hj' a ha)) (neg_mem (Submodule.mem_sup_right ⟨_, ih j hj' c hc, rfl⟩))
lemma W_top (n : ℕ) : W n (List.finRange (2*n)) = ⊤ := by
  have H : ∀ x : CliffordAlgebra (stdQuad n), ∀ w ∈ W n (List.finRange (2*n)), x * w ∈ W n (List.finRange (2*n)) := by
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap r => intro w hw; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hw
    | ι v =>
      intro w hw
      have : CliffordAlgebra.ι (stdQuad n) v = ∑ i, v i • ee n i := by
        conv_lhs => rw [pi_eq_sum_univ' v]
        simp only [map_sum, map_smul, ee]
        try rfl
      rw [this, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (W_mul n _ i (List.mem_finRange i) w hw)
    | mul a b ha hb => intro w hw; rw [mul_assoc]; exact ha _ (hb _ hw)
    | add a b ha hb => intro w hw; rw [add_mul]; exact add_mem (ha _ hw) (hb _ hw)
  exact eq_top_iff.2 fun x _ => by simpa using H x 1 (W_one n _)

lemma iso (n : ℕ) : ∃ e : CliffordAlgebra (stdQuad n) ≃ₐ[ℂ] Matrix (Bits n) (Bits n) ℂ,
      ∀ r : Fin (2 * n), e (CliffordAlgebra.ι (stdQuad n) (Pi.single r 1)) = gammaMat n r := by
  let f : (Fin (2*n) → ℂ) →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ := Fintype.linearCombination ℂ (gammaMat n)
  have hf : ∀ v, f v = ∑ i, v i • gammaMat n i := fun v => rfl
  have hq : ∀ v, f v * f v = algebraMap ℂ _ (stdQuad n v) := by
    intro v
    have h2 : f v * f v + f v * f v = (2 * stdQuad n v) • 1 := by
      have e1 : f v * f v = ∑ i, ∑ j, (v i * v j) • (gammaMat n i * gammaMat n j) := by
        rw [hf, Finset.sum_mul_sum]; simp only [smul_mul_smul_comm]
      have e2 : f v * f v = ∑ i, ∑ j, (v i * v j) • (gammaMat n j * gammaMat n i) := by
        rw [e1, Finset.sum_comm]; simp only [mul_comm (v _) (v _)]
      nth_rewrite 1 [e1]
      rw [e2]
      simp only [← Finset.sum_add_distrib, ← smul_add, g_cl]
      simp [sq_apply, Finset.mul_sum, Finset.sum_smul, smul_smul, mul_comm]
    rw [Algebra.algebraMap_eq_smul_one]
    linear_combination (norm := module) ((1:ℂ)/2) • h2
  let F := CliffordAlgebra.lift (stdQuad n) ⟨f, hq⟩
  have hF : ∀ r, F (CliffordAlgebra.ι (stdQuad n) (Pi.single r 1)) = gammaMat n r := by
    intro r
    rw [CliffordAlgebra.lift_ι_apply, hf]
    simp [Pi.single_apply]
  have hs : Function.Surjective F := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← adj n]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨_, hF r⟩
  obtain ⟨h1, h2⟩ := W_fin n (List.finRange (2*n))
  rw [W_top] at h1 h2
  haveI : FiniteDimensional ℂ (CliffordAlgebra (stdQuad n)) := Module.finite_def.2 (Module.Finite.iff_fg.1 h1)
  rw [finrank_top, List.length_finRange, pow_mul] at h2
  have h3 := LinearMap.finrank_le_finrank_of_surjective (f := F.toLinearMap) hs
  rw [fr] at h3
  have h4 : Module.finrank ℂ (CliffordAlgebra (stdQuad n)) = Module.finrank ℂ (Matrix (Bits n) (Bits n) ℂ) := by
    rw [fr]; exact le_antisymm (by simpa using h2) h3
  have hi : Function.Injective F := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap) h4).2 hs
  exact ⟨AlgEquiv.ofBijective F ⟨hi, hs⟩, hF⟩
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_66506.main := by
  intro n i j k l p q S T A B
  refine ⟨OMA_H_O.g_herm i, OMA_H_O.g_cl i j, OMA_H_O.car p q, OMA_H_O.tr S T, OMA_H_O.li n, OMA_H_O.adj n, OMA_H_O.fr n, OMA_H_O.iso n, OMA_H_O.bb i j k l, OMA_H_O.so_hom A B, OMA_H_O.so_inj A⟩
