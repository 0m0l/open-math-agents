import OMAStatements.S_mo_299998

namespace AffineCells
variable {K : Type} [Field K] {n : ℕ}
private def vec (i : Fin n) (x : Fin i.val → K) (j : Fin n) : K :=
  if h : j.val < i.val then x ⟨j.val,h⟩ else if j = i then 1 else 0
private theorem pivot (i : Fin n) (x : Fin i.val → K) : vec i x i = 1 := by simp [vec]
private theorem beyond {i j : Fin n} (h : i < j) (x : Fin i.val → K) : vec i x j = 0 := by
  simp [vec, not_lt_of_ge h.le, h.ne']
private theorem nonzero (i : Fin n) (x : Fin i.val → K) : vec i x ≠ 0 := by
  intro h
  have e := congrFun h i
  simp [pivot] at e
private def point (z : (i : Fin n) × (Fin i.val → K)) : Projectivization K (Fin n → K) :=
  Projectivization.mk K (vec z.1 z.2) (nonzero z.1 z.2)

private theorem inj : Function.Injective (point (K := K) (n := n)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
  have e (l : Fin n) : (c:K) * vec j y l = vec i x l := congrFun hc l
  obtain hlt | rfl | hgt := lt_trichotomy i j
  · have hh := e j
    simp [pivot, beyond hlt, Units.ne_zero] at hh
  · have hh := e i
    simp only [pivot,mul_one] at hh
    congr 1
    funext k
    have ek := e ⟨k.val,k.isLt.trans i.isLt⟩
    simpa [vec,k.isLt,hh,eq_comm] using ek
  · have hh := e i
    simp [pivot,beyond hgt] at hh
private theorem surj : Function.Surjective (point (K := K) (n := n)) := by
  classical
  intro p
  let S := Finset.univ.filter (fun j => p.rep j ≠ 0)
  have hS : S.Nonempty := by
    by_contra! he
    apply p.rep_nonzero
    funext j
    by_contra hn
    have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    simpa [he] using hj
  let i := S.max' hS
  have hi : p.rep i ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  let x (k : Fin i.val) := (p.rep i)⁻¹ * p.rep ⟨k.val,k.isLt.trans i.isLt⟩
  refine ⟨⟨i,x⟩,?_⟩
  rw [← p.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨(p.rep i)⁻¹,?_⟩
  funext j
  change (p.rep i)⁻¹ * p.rep j = vec i x j
  obtain hj | rfl | hj := lt_trichotomy j i
  · simp [vec, show j.val < i.val from hj,x]
  · simp [pivot,hi]
  · have h0 : p.rep j = 0 := by
      by_contra h
      exact hj.not_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    simp [h0,beyond hj]
end AffineCells
open AffineCells in
theorem OMA.solution : type_of% @OMA.S_mo_299998.main := by
  classical
  have he (K : Type) [Field K] (n : ℕ) := Equiv.ofBijective (point (K := K) (n := n)) ⟨inj,surj⟩
  refine ⟨fun K _ n => ⟨he K n⟩,?_,?_⟩
  · intro K _ _ n
    rw [← Nat.card_congr (he K n)]
    simp [Nat.card_eq_fintype_card,Fintype.card_sigma]
  · intro n
    simp

