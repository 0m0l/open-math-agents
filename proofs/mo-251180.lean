import OMAStatements.S_mo_251180
import Mathlib
-- Credit: @pankajarm

namespace OMA.X233w2C

open OMA.S_mo_251180

def toCR {K : Type} (R : CommRingData K) : CommRing K where
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul := R.zero_mul
  mul_zero := fun a => by
    show R.mul a R.zero = R.zero
    rw [R.mul_comm]; exact R.zero_mul a
  nsmul := @nsmulRec K ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec K ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec K ⟨R.zero⟩ ⟨R.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

section gen
variable {K : Type} [CommRing K] (R : CommRingData K)
  (h0 : R.zero = 0) (h1 : R.one = 1) (ha : ∀ a b, R.add a b = a + b)
  (hn : ∀ a, R.neg a = -a) (hm : ∀ a b, R.mul a b = a * b)
include h0 ha

theorem finSum_eq : ∀ {n : ℕ} (f : Fin n → K), finSum R f = ∑ i, f i
  | 0, f => by simp [finSum, h0]
  | n + 1, f => by
    rw [finSum, ha, Fin.sum_univ_succ, finSum_eq]
    rfl

include hm in
theorem dot_eq {N : ℕ} (u v : Fin N → K) : dot R u v = ∑ i, u i * v i := by
  rw [dot, finSum_eq R h0 ha]; simp [hm]

omit ha h0 in
include h1 h0 in
theorem basis_eq {N : ℕ} (t i : Fin N) : basisVec R t i = if i = t then 1 else 0 := by
  simp [basisVec, h0, h1]

variable {N m : ℕ} {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
  (G : GroebnerNF R gens normal)

include hm in
theorem nf_add' (u v : Fin N → K) (i : Fin N) :
    G.nf (fun k => u k + v k) i = G.nf u i + G.nf v i := by
  have := G.nf_add u v i; simp only [ha] at this; exact this

include hm in
theorem nf_smul' (a : K) (u : Fin N → K) (i : Fin N) :
    G.nf (fun k => a * u k) i = a * G.nf u i := by
  have := G.nf_smul a u i; simp only [hm] at this; exact this

include hm in
theorem nf_zero (i : Fin N) : G.nf (fun _ => 0) i = 0 := by
  have := nf_smul' R h0 ha hm G 0 (fun _ => 0) i
  simpa using this

include hm in
theorem nf_sum {ι : Type} (s : Finset ι) (w : ι → Fin N → K) (i : Fin N) :
    G.nf (fun k => ∑ x ∈ s, w x k) i = ∑ x ∈ s, G.nf (w x) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nf_zero R h0 ha hm G i
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    rw [nf_add' R h0 ha hm G, ih]

include hm h1 in
theorem nf_lin (v : Fin N → K) (i : Fin N) :
    G.nf v i = ∑ u, v u * coPBW R G i u := by
  have hv : v = fun k => ∑ u, (fun k' => v u * basisVec R u k') k := by
    funext k
    simp [basis_eq R h0 h1]
  conv_lhs => rw [hv]
  rw [nf_sum R h0 ha hm G]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [nf_smul' R h0 ha hm G]
  rfl

include hm h1 in
theorem expand_eq (c : Fin N → K) (u : Fin N) :
    coPBWExpand R G c u = ∑ t, (if normal t then c t * coPBW R G t u else 0) := by
  rw [coPBWExpand, finSum_eq R h0 ha]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [hm, h0]

include hm h1 in
theorem expand_eq' (c : Fin N → K) (u : Fin N) :
    coPBWExpand R G c u = ∑ t, c t * coPBW R G t u := by
  rw [expand_eq R h0 h1 ha hm G]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases h : normal t
  · simp [coPBW, G.nf_supp _ _ h, h0]
  · simp

include hm h1 in
theorem inSpan_iff (v : Fin N → K) :
    InSpan R gens v ↔ ∃ a : Fin m → K, ∀ i, v i = ∑ j, a j * gens j i := by
  unfold InSpan
  simp only [finSum_eq R h0 ha, hm]

include hm h1 hn in
theorem gen_part :
       (∀ c : Fin N → K,
         InOrtho R gens c ↔ ∀ v : Fin N → K, InSpan R gens v → dot R v c = R.zero) ∧
       (∀ t : Fin N, normal t = true → InOrtho R gens (coPBW R G t)) ∧
       (∀ t s : Fin N, normal t = true → normal s = true →
         coPBW R G t s = if s = t then R.one else R.zero) ∧
       (∀ c : Fin N → K, InOrtho R gens c →
         ∀ u : Fin N, c u = coPBWExpand R G c u) ∧
       (∀ coeffs : Fin N → K,
         (∀ i : Fin N, normal i = false → coeffs i = R.zero) →
         (∀ u : Fin N, coPBWExpand R G coeffs u = R.zero) →
         ∀ t : Fin N, normal t = true → coeffs t = R.zero) ∧
       (∀ a : Fin N → K, (∀ i : Fin N, normal i = false → a i = R.zero) →
         InOrtho R gens (coPBWExpand R G a) ∧
         ∀ i : Fin N, (if normal i then coPBWExpand R G a i else R.zero) = a i) := by
  have hdot := @dot_eq K _ R h0 ha hm N
  have hspan := inSpan_iff R h0 h1 ha hm (gens := gens)
  have hlin := nf_lin R h0 h1 ha hm G
  -- orthogonality to span
  have orth_span : ∀ c, InOrtho R gens c → ∀ v, InSpan R gens v → ∑ i, v i * c i = 0 := by
    intro c hc v hv
    obtain ⟨a, ha'⟩ := (hspan v).1 hv
    simp only [ha', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hc j
    rw [hdot, h0] at this
    simp only [mul_assoc, ← Finset.mul_sum, this, mul_zero]
  -- coPBW in ortho
  have cop_orth : ∀ t, InOrtho R gens (coPBW R G t) := by
    intro t j
    rw [hdot, h0, ← hlin]
    rw [G.nf_gen_zero j t, h0]
  -- unitriangular
  have unit : ∀ t s, normal s = true → coPBW R G t s = if s = t then 1 else 0 := by
    intro t s hs
    simp only [coPBW]
    rw [G.nf_normal s t hs, basis_eq R h0 h1]
    simp [eq_comm]
  -- expansion evaluated at normal points
  have exp_normal : ∀ a, (∀ i, normal i = false → a i = 0) → ∀ s, normal s = true →
      coPBWExpand R G a s = a s := by
    intro a hsupp s hs
    rw [expand_eq R h0 h1 ha hm G]
    rw [Finset.sum_eq_single s]
    · simp [hs, unit s s hs]
    · intro t _ hts
      split_ifs
      · rw [unit t s hs, if_neg (Ne.symm hts), mul_zero]
      · rfl
    · simp
  refine ⟨?_, fun t _ => cop_orth t, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · intro hc v hv
      rw [hdot, h0]; exact orth_span c hc v hv
    · intro h j
      apply h
      rw [hspan]
      refine ⟨fun j' => if j' = j then 1 else 0, fun i => ?_⟩
      simp
  · intro t s _ hs
    rw [unit t s hs, h0, h1]
  · intro c hc u
    have hsp : InSpan R gens (vecSub R (basisVec R u) (G.nf (basisVec R u))) :=
      G.nf_sub_inSpan _
    have := orth_span c hc _ hsp
    simp only [vecSub, ha, hn, basis_eq R h0 h1, add_mul, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [expand_eq' R h0 h1 ha hm G]
    simp only [coPBW]
    rw [add_neg_eq_zero] at this
    rw [this]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  · intro coeffs hsupp hz t ht
    rw [h0] at hsupp hz ⊢
    rw [← exp_normal coeffs hsupp t ht]
    exact hz t
  · intro a hsupp
    rw [h0] at hsupp
    refine ⟨?_, fun i => ?_⟩
    · intro j
      rw [hdot, h0]
      simp only [expand_eq' R h0 h1 ha hm G, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have := cop_orth t j
      rw [hdot, h0] at this
      simp only [mul_left_comm _ (a t), ← Finset.mul_sum, this, mul_zero]
    · cases h : normal i
      · simp [h0, hsupp i h]
      · simp [exp_normal a hsupp i h]

end gen

@[simp] theorem iz : intRing.zero = 0 := rfl
@[simp] theorem io : intRing.one = 1 := rfl
@[simp] theorem ia (a b : ℤ) : intRing.add a b = a + b := rfl
@[simp] theorem ineg (a : ℤ) : intRing.neg a = -a := rfl
@[simp] theorem im (a b : ℤ) : intRing.mul a b = a * b := rfl

@[simp] theorem finSum_int {n : ℕ} (f : Fin n → ℤ) : finSum intRing f = ∑ i, f i :=
  finSum_eq intRing rfl (fun _ _ => rfl) f

theorem pg_eq : ∀ j i : Fin 5, pentagonGens j i = ![![1, -1, 0, 0, 0], ![0, 1, -1, 0, 0],
    ![0, 0, 1, -1, 0], ![0, 0, 0, 1, -1], ![-1, 0, 0, 0, 1]] j i := by decide

theorem mg_eq : ∀ j : Fin 4, ∀ i : Fin 5, monGens j i = ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]] j i := by decide

def assNF : GroebnerNF intRing pentagonGens assNormal where
  nf v i := if i = 0 then v 0 + v 1 + v 2 + v 3 + v 4 else 0
  nf_add u v i := by
    simp only [ia]; split_ifs <;> ring
  nf_smul a u i := by
    simp only [im]; split_ifs <;> ring
  nf_supp v i h := by
    fin_cases i <;> simp_all [assNormal]
  nf_normal t i h := by
    fin_cases t <;> simp [assNormal] at h
    fin_cases i <;> simp [basisVec]
  nf_sub_inSpan v := by
    refine ⟨![0, v 1, v 1 + v 2, v 1 + v 2 + v 3, v 1 + v 2 + v 3 + v 4], fun i => ?_⟩
    simp only [finSum_int, im, Fin.sum_univ_five, vecSub, ia, ineg]
    fin_cases i <;> simp [pg_eq] <;> ring
  nf_gen_zero j i := by
    fin_cases j <;> fin_cases i <;> simp [pg_eq]

def monNF : GroebnerNF intRing monGens monNormal where
  nf v i := if i = 4 then v 4 else 0
  nf_add u v i := by
    simp only [ia]; split_ifs <;> ring
  nf_smul a u i := by
    simp only [im]; split_ifs <;> ring
  nf_supp v i h := by
    fin_cases i <;> simp_all [monNormal]
  nf_normal t i h := by
    fin_cases t <;> simp [monNormal] at h
    fin_cases i <;> simp [basisVec]
  nf_sub_inSpan v := by
    refine ⟨![v 0, v 1, v 2, v 3], fun i => ?_⟩
    simp only [finSum_int, im, Fin.sum_univ_four, vecSub, ia, ineg]
    fin_cases i <;> simp [mg_eq]
  nf_gen_zero j i := by
    fin_cases j <;> fin_cases i <;> simp [mg_eq]

theorem ass_part : (∀ u : Fin 5, coPBW intRing assNF ⟨0, by decide⟩ u = 1) ∧
      (∀ c : Fin 5 → Int,
        InOrtho intRing pentagonGens c ↔ ∀ i : Fin 5, c i = c ⟨0, by decide⟩) := by
  refine ⟨fun u => ?_, fun c => ?_⟩
  · fin_cases u <;> simp [coPBW, assNF, basisVec]
  · simp only [InOrtho, dot, finSum_int, im, Fin.sum_univ_five]
    constructor
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [pg_eq] at h0 h1 h2 h3
      fin_cases i <;> simp <;> omega
    · intro h j
      have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
      simp at h1 h2 h3 h4
      fin_cases j <;> simp [pg_eq] <;> omega

theorem mon_part : (∀ u : Fin 5, coPBW intRing monNF ⟨4, by decide⟩ u =
        basisVec intRing ⟨4, by decide⟩ u) ∧
      (∀ c : Fin 5 → Int,
        InOrtho intRing monGens c ↔ ∀ i : Fin 5, i ≠ ⟨4, by decide⟩ → c i = 0) := by
  refine ⟨fun u => ?_, fun c => ?_⟩
  · fin_cases u <;> simp [coPBW, monNF, basisVec]
  · simp only [InOrtho, dot, finSum_int, im, Fin.sum_univ_five]
    constructor
    · intro h i hi
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [mg_eq] at h0 h1 h2 h3
      fin_cases i <;> simp_all
    · intro h j
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp at h0 h1 h2 h3
      fin_cases j <;> simp [mg_eq] <;> assumption

theorem solve : type_of% @OMA.S_mo_251180.main := by
  refine ⟨?_, ⟨assNF, ass_part⟩, ⟨monNF, mon_part⟩⟩
  intro K R N m gens normal G
  let _ := toCR R
  exact gen_part R rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) G

end OMA.X233w2C

theorem OMA.solution : type_of% @OMA.S_mo_251180.main := OMA.X233w2C.solve
