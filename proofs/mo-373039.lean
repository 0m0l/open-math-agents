import OMAStatements.S_mo_373039

open OMA.S_mo_373039
open TensorProduct

namespace OMA.P_mo_373039

abbrev R := ℤ√(-5)
def c : R := ⟨1, 1⟩
def b : R := ⟨1, -1⟩
def I : Ideal R := Ideal.span {2, c}

theorem mem2 : (2 : R) ∈ I := Ideal.subset_span (by simp)
theorem memc : c ∈ I := Ideal.subset_span (by simp)
theorem bc : b * c = 6 := by decide
theorem cancel2 {x y : R} (h : 2 * x = 2 * y) : x = y := by
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp at h1 h2
  exact Zsqrtd.ext (by omega) (by omega)

theorem invI : Module.Invertible R I := by
  classical
  have hex (x : I) : ∃ y : R, 2 * y = b * (x : R) := by
    obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp x.property
    refine ⟨p * b + q * 3, ?_⟩
    rw [← hpq]
    calc
      2 * (p * b + q * 3) = p * b * 2 + q * 6 := by ring
      _ = b * (p * 2 + q * c) := by rw [← bc]; ring
  let v : Module.Dual R I :=
    { toFun := fun x => (hex x).choose
      map_add' := fun x y => by
        apply cancel2
        change 2 * (hex (x + y)).choose = 2 * ((hex x).choose + (hex y).choose)
        rw [mul_add, (hex (x + y)).choose_spec, (hex x).choose_spec, (hex y).choose_spec]
        change b * ((x : R) + (y : R)) = _
        ring
      map_smul' := fun r x => by
        apply cancel2
        change 2 * (hex (r • x)).choose = 2 * (r * (hex x).choose)
        rw [mul_left_comm, (hex (r • x)).choose_spec, (hex x).choose_spec]
        change b * (r * (x : R)) = _
        ring }
  have hv (x : I) : 2 * v x = b * (x : R) := (hex x).choose_spec
  let u : Module.Dual R I := I.subtype
  let x1 : I := -⟨2, mem2⟩
  let x2 : I := ⟨c, memc⟩
  have hx1 : (x1 : R) = -2 := rfl
  have hx2 : (x2 : R) = c := rfl
  have huv (x : I) : u x • x1 + v x • x2 = x := by
    apply Subtype.ext
    change (x : R) * (x1 : R) + v x * (x2 : R) = (x : R)
    rw [hx1, hx2]
    apply cancel2
    calc
      2 * ((x : R) * (-2) + v x * c) = (x : R) * (-4) + (2 * v x) * c := by ring
      _ = 2 * (x : R) := by rw [hv]; linear_combination (x : R) * bc
  have hre (f : Module.Dual R I) (x y : I) : f x • y = f y • x := by
    have h : (y : R) • x = (x : R) • y := by
      apply Subtype.ext
      exact mul_comm _ _
    have hf := congrArg f h
    simp only [map_smul, smul_eq_mul] at hf
    apply Subtype.ext
    change f x * (y : R) = f y * (x : R)
    rw [mul_comm (f x), mul_comm (f y)]
    exact hf
  have hdual (f : Module.Dual R I) : f = f x1 • u + f x2 • v := by
    apply LinearMap.ext
    intro x
    have h := congrArg f (huv x)
    simp only [map_add, map_smul, smul_eq_mul] at h
    change f x = f x1 * u x + f x2 * v x
    rw [mul_comm (f x1), mul_comm (f x2)]
    exact h.symm
  let w : Module.Dual R I ⊗[R] I := u ⊗ₜ x1 + v ⊗ₜ x2
  have hw : contractLeft R I w = 1 := by
    have h := hv x2
    have hv2 : v x2 = 3 := by
      apply cancel2
      rw [h, hx2, bc]
      norm_num
    simp [w, hv2, u, hx1]
    ring
  have ht (t : Module.Dual R I ⊗[R] I) : contractLeft R I t • w = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x =>
      dsimp only [w]
      rw [contractLeft_apply, smul_add, smul_tmul', smul_tmul',
        smul_tmul, smul_tmul, ← hre f x1 x, ← hre f x2 x,
        ← smul_tmul, ← smul_tmul, ← add_tmul, ← hdual]
    | add p q hp hq => rw [map_add, add_smul, hp, hq]
  constructor
  constructor
  · intro x y h
    rw [← ht x, ← ht y, h]
  · intro r
    exact ⟨r • w, by simp [hw]⟩

theorem not_cyclic (e : R ≃ₗ[R] I) : False := by
  let g : R := e 1
  obtain ⟨x, hx⟩ := e.surjective ⟨2, mem2⟩
  obtain ⟨y, hy⟩ := e.surjective ⟨c, memc⟩
  have hmul (a : R) : (e a : R) = a * g := by
    simpa [g] using congrArg (fun t : I => (t : R)) (e.map_smul a (1 : R))
  have hx' : x * g = 2 := (hmul x).symm.trans (congrArg Subtype.val hx)
  have hy' : y * g = c := (hmul y).symm.trans (congrArg Subtype.val hy)
  have hn1 := congrArg Zsqrtd.norm hx'
  have hn2 := congrArg Zsqrtd.norm hy'
  rw [Zsqrtd.norm_mul, show (2 : R).norm = 4 by decide] at hn1
  rw [Zsqrtd.norm_mul, show c.norm = 6 by decide] at hn2
  have hd : g.norm ∣ 2 := by
    refine ⟨y.norm - x.norm, ?_⟩
    calc
      2 = y.norm * g.norm - x.norm * g.norm := by rw [hn1, hn2]; decide
      _ = g.norm * (y.norm - x.norm) := by ring
  have hpos : 0 < g.norm := by
    have h := Zsqrtd.norm_nonneg (by decide : (-5 : ℤ) ≤ 0) g
    by_contra! hh
    have hz : g.norm = 0 := by omega
    simp [hz] at hn1
  have hle : g.norm ≤ 2 := Int.le_of_dvd (by decide) hd
  have heq : g.norm = g.re * g.re + 5 * (g.im * g.im) := by rw [Zsqrtd.norm_def]; ring
  have him : g.im = 0 := by
    by_contra h
    have : 1 ≤ g.im * g.im := by
      rcases lt_or_gt_of_ne h with hh | hh <;> nlinarith
    nlinarith [sq_nonneg g.re]
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp (e 1).property
  have hre := congrArg Zsqrtd.re hpq
  have him' := congrArg Zsqrtd.im hpq
  change _ = g.re at hre
  change _ = g.im at him'
  simp [c] at hre him'
  have hmod : g.re % 2 = 0 := by omega
  have habs : -1 ≤ g.re ∧ g.re ≤ 1 := by
    rw [him] at heq
    constructor <;> by_contra! h <;> nlinarith
  have hg : g.re = 0 := by omega
  simp [hg, him] at heq
  omega

end OMA.P_mo_373039

open OMA.P_mo_373039

theorem OMA.solution : type_of% @OMA.S_mo_373039.main := by
  intro m
  classical
  let a : Fin (m + 2) → R := fun i => if i = 0 then 2 else c
  have ha : Set.range a = {2, c} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i = 0 <;> simp [a, h]
    · intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact ⟨0, by simp [a]⟩
      · exact ⟨1, by simp [a]⟩
  let f := Fintype.linearCombination R a
  have hf : LinearMap.range f = I := by
    change LinearMap.range (Fintype.linearCombination R a) = _
    rw [Fintype.range_linearCombination, ha]
    rfl
  let e := f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hf)
  letI : Module.Invertible R I := invI
  refine ⟨LinearMap.ker f, Module.Invertible.congr e.symm, ?_⟩
  intro a' ha' hk
  have hs : Function.Surjective (Fintype.linearCombination R a') := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact ha'
  let e' := (Fintype.linearCombination R a').quotKerEquivOfSurjective hs
  exact not_cyclic (e'.symm.trans ((Submodule.quotEquivOfEq _ _ hk.symm).trans e))
