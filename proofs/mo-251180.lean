import OMAStatements.S_mo_251180
import Mathlib

-- Problem: mo-251180
-- Upstream: https://mathoverflow.net/questions/251180
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P251180
open OMA.S_mo_251180

abbrev toCR {K : Type} (R : CommRingData K) : CommRing K where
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
    change R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul := R.zero_mul
  mul_zero := fun a => by
    change R.mul a R.zero = R.zero
    rw [R.mul_comm, R.zero_mul]
  nsmul := @nsmulRec K ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec K ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec K ⟨R.zero⟩ ⟨R.add⟩)

theorem finSum_eq {K : Type} (R : CommRingData K) : ∀ {n : Nat} (f : Fin n → K),
    finSum R f = (letI := toCR R; ∑ i, f i)
  | 0, f => rfl
  | n + 1, f => by
    letI := toCR R
    rw [Fin.sum_univ_succ, ← finSum_eq R]
    rfl

theorem general {K : Type} [CommRing K] {N m : Nat}
    (gens : Fin m → Fin N → K) (normal : Fin N → Bool)
    (nf : (Fin N → K) → (Fin N → K))
    (h1 : ∀ u v i, nf (fun k => u k + v k) i = nf u i + nf v i)
    (h2 : ∀ a u i, nf (fun k => a * u k) i = a * nf u i)
    (h3 : ∀ v i, normal i = false → nf v i = 0)
    (h4 : ∀ t i, normal t = true → nf (fun i => if i = t then 1 else 0) i = if i = t then 1 else 0)
    (h5 : ∀ v : Fin N → K, ∃ a : Fin m → K, ∀ i, v i + - nf v i = ∑ j, a j * gens j i)
    (h6 : ∀ j i, nf (gens j) i = 0) :
    let P : Fin N → Fin N → K := fun t u => nf (fun i => if i = u then 1 else 0) t
    let E : (Fin N → K) → Fin N → K := fun a u => ∑ t, if normal t then a t * P t u else 0
    (∀ c : Fin N → K, (∀ j, ∑ i, gens j i * c i = 0) ↔
      ∀ v : Fin N → K, (∃ a : Fin m → K, ∀ i, v i = ∑ j, a j * gens j i) → ∑ i, v i * c i = 0) ∧
    (∀ t, normal t = true → ∀ j, ∑ i, gens j i * P t i = 0) ∧
    (∀ t s, normal t = true → normal s = true → P t s = if s = t then 1 else 0) ∧
    (∀ c : Fin N → K, (∀ j, ∑ i, gens j i * c i = 0) → ∀ u, c u = E c u) ∧
    (∀ a : Fin N → K, (∀ i, normal i = false → a i = 0) → (∀ u, E a u = 0) →
      ∀ t, normal t = true → a t = 0) ∧
    (∀ a : Fin N → K, (∀ i, normal i = false → a i = 0) →
      (∀ j, ∑ i, gens j i * E a i = 0) ∧ ∀ i, (if normal i then E a i else 0) = a i) := by
  intro P E
  have dual : ∀ c : Fin N → K, (∀ j, ∑ i, gens j i * c i = 0) →
      ∀ v : Fin N → K, (∃ a : Fin m → K, ∀ i, v i = ∑ j, a j * gens j i) → ∑ i, v i * c i = 0 := by
    rintro c hc v ⟨a, ha⟩
    simp only [ha, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hc, mul_zero]
  let L : (Fin N → K) →ₗ[K] (Fin N → K) :=
    { toFun := nf
      map_add' := fun u v => funext (h1 u v)
      map_smul' := fun a u => funext (h2 a u) }
  have lin : ∀ v t, nf v t = ∑ u, v u * P t u := by
    intro v t
    have hv : v = ∑ u, v u • (fun i => if i = u then (1 : K) else 0) := by
      funext i
      simp [Finset.sum_apply]
    have := congrArg (fun w => L w t) hv
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have mem : ∀ t j, ∑ i, gens j i * P t i = 0 := fun t j => by rw [← lin, h6]
  have uni : ∀ t s, normal s = true → P t s = if t = s then 1 else 0 := fun t s hs => h4 s t hs
  have Eval : ∀ a : Fin N → K, ∀ s, normal s = true → E a s = a s := by
    intro a s hs
    change (∑ t, if normal t then a t * P t s else 0) = a s
    rw [Finset.sum_eq_single s]
    · simp [hs, uni s s hs]
    · intro b _ hb
      simp [uni b s hs, hb]
    · simp
  refine ⟨fun c => ⟨dual c, fun h j => h _ ⟨Pi.single j 1, fun i => ?_⟩⟩, fun t _ => mem t, ?_, ?_, ?_, ?_⟩
  · simp [Pi.single_apply]
  · intro t s _ hs
    rw [uni t s hs]
    simp only [eq_comm]
  · intro c hc u
    have := dual c hc _ (h5 (fun i => if i = u then 1 else 0))
    simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans this)]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : normal t = true
    · rw [if_pos ht, mul_comm]
    · rw [if_neg ht, h3 _ _ (by simpa using ht), zero_mul]
  · intro a _ h t ht
    rw [← Eval a t ht, h]
  · intro a ha
    refine ⟨fun j => ?_, fun i => ?_⟩
    · change ∑ i, gens j i * (∑ t, if normal t then a t * P t i else 0) = 0
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : normal t = true
      · simp only [if_pos ht, mul_left_comm _ (a t)]
        rw [← Finset.mul_sum, mem, mul_zero]
      · simp [ht]
    · by_cases hi : normal i = true
      · rw [if_pos hi, Eval a i hi]
      · rw [if_neg hi, ha i (by simpa using hi)]

theorem sum5 (f : Fin 5 → Int) : finSum intRing f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) = _
  ring

theorem sum4 (f : Fin 4 → Int) : finSum intRing f = f 0 + f 1 + f 2 + f 3 := by
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = _
  ring

theorem iadd (a b : Int) : intRing.add a b = a + b := rfl
theorem imul (a b : Int) : intRing.mul a b = a * b := rfl
theorem ineg (a : Int) : intRing.neg a = -a := rfl
theorem izero : intRing.zero = 0 := rfl
theorem ione : intRing.one = 1 := rfl

theorem pent : pentagonGens = ![![1,-1,0,0,0], ![0,1,-1,0,0], ![0,0,1,-1,0], ![0,0,0,1,-1],
    ![-1,0,0,0,1]] := by decide +kernel
theorem mong : monGens = ![![1,0,0,0,0], ![0,1,0,0,0], ![0,0,1,0,0], ![0,0,0,1,0]] := by
  decide +kernel
theorem assn : assNormal = ![true, false, false, false, false] := by decide +kernel
theorem monn : monNormal = ![false, false, false, false, true] := by decide +kernel

def Gass : GroebnerNF intRing pentagonGens assNormal where
  nf v := ![v 0 + v 1 + v 2 + v 3 + v 4, 0, 0, 0, 0]
  nf_add u v i := by fin_cases i <;> simp [iadd] <;> ring
  nf_smul a u i := by fin_cases i <;> simp [imul] <;> ring
  nf_supp v i h := by rw [assn] at h; fin_cases i <;> simp_all [izero]
  nf_normal t i h := by
    rw [assn] at h
    fin_cases t <;> simp at h
    fin_cases i <;> simp [basisVec, izero, ione]
  nf_sub_inSpan v := by
    refine ⟨![-(v 1 + v 2 + v 3 + v 4), -(v 2 + v 3 + v 4), -(v 3 + v 4), -(v 4), 0], fun i => ?_⟩
    rw [sum5, pent]
    fin_cases i <;> simp [vecSub, iadd, imul, ineg] <;> ring
  nf_gen_zero j i := by
    rw [pent]
    fin_cases j <;> fin_cases i <;> simp [izero]

def Gmon : GroebnerNF intRing monGens monNormal where
  nf v := ![0, 0, 0, 0, v 4]
  nf_add u v i := by fin_cases i <;> simp [iadd]
  nf_smul a u i := by fin_cases i <;> simp [imul]
  nf_supp v i h := by rw [monn] at h; fin_cases i <;> simp_all [izero]
  nf_normal t i h := by
    rw [monn] at h
    fin_cases t <;> simp at h
    fin_cases i <;> simp [basisVec, izero, ione]
  nf_sub_inSpan v := by
    refine ⟨![v 0, v 1, v 2, v 3], fun i => ?_⟩
    rw [sum4, mong]
    fin_cases i <;> simp [vecSub, iadd, imul, ineg]
  nf_gen_zero j i := by
    rw [mong]
    fin_cases j <;> fin_cases i <;> simp [izero]

end OMA.P251180

open OMA.S_mo_251180 OMA.P251180

theorem OMA.solution : type_of% @OMA.S_mo_251180.main := by
  refine ⟨?_, ⟨Gass, ?_, ?_⟩, ⟨Gmon, ?_, ?_⟩⟩
  · intro K R N m gens normal G
    letI := toCR R
    have h5 := G.nf_sub_inSpan
    simp only [InSpan, finSum_eq] at h5
    have := general gens normal G.nf G.nf_add G.nf_smul G.nf_supp G.nf_normal h5 G.nf_gen_zero
    simp only [InOrtho, InSpan, dot, coPBWExpand, finSum_eq]
    exact this
  · intro u
    fin_cases u <;> simp [coPBW, Gass, basisVec, izero, ione]
  · intro c
    simp only [InOrtho, dot, sum5, imul, izero, pent]
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      simp at h0 h1 h2 h3
      intro i
      fin_cases i <;> simp <;> omega
    · intro h j
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      have h4 := h 4
      simp at h1 h2 h3 h4
      fin_cases j <;> simp <;> omega
  · intro u
    fin_cases u <;> simp [coPBW, Gmon, basisVec, izero, ione]
  · intro c
    simp only [InOrtho, dot, sum5, imul, izero, mong]
    constructor
    · intro h i hi
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      simp at h0 h1 h2 h3
      fin_cases i <;> simp_all
    · intro h j
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      have h3 := h 3 (by decide)
      fin_cases j <;> simp [h0, h1, h2, h3]
