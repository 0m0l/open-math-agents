import OMAReductions.R_mo_487417_R1

-- Credit: @vavo
open OMA.S_mo_487417 OMA.R_mo_487417.R1
variable {k R : Type} [Field k] [DecidableEq k] [CommRing R]

private def val (g : k → R) (z : GroupRingZ k) :=
  (z.map (fun t => (t.2 : R) * (if t.1 = 0 then 0 else g t.1))).sum

private theorem collect (g : k → R) (s : Finset k) (z : GroupRingZ k)
    (h : ∀ t ∈ z, t.1 ∈ s) :
    val g z = ∑ x ∈ s, (GroupRingZ.coeff z x : R) * g x := by
  induction z with
  | nil => simp [val,GroupRingZ.coeff]
  | cons t z ih =>
    have ht := h t (by simp)
    have step (x : k) : GroupRingZ.coeff (t :: z) x =
        (if t.1 = x then (if t.1 = 0 then 0 else t.2) else 0) + GroupRingZ.coeff z x := by
      by_cases hx : x = 0
      · subst x
        simp [GroupRingZ.coeff]; tauto
      · simp only [GroupRingZ.coeff, if_neg hx, fold_coeff,zero_add,List.map_cons,List.sum_cons]
        split <;> simp_all
    change (t.2 : R) * (if t.1 = 0 then 0 else g t.1) + val g z = _
    rw [ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    simp only [step,Int.cast_add,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem t.1 ht]
    · split <;> simp_all
    · intro b _ ne
      simp [ne.symm]

private theorem scalar (ψ : GroupRingZ k → R) (h : IsGRHom ψ) (x : k) (a : ℤ) :
    ψ [(x,a)] = (a : R) * ψ (GroupRingZ.single x) := by
  have plus (u v : ℤ) : ψ [(x,u+v)] = ψ [(x,u)] + ψ [(x,v)] := by
    rw [← h.2.2.2.1]
    apply h.1
    intro y
    by_cases hy : x = y <;> simp [GroupRingZ.coeff,GroupRingZ.add,hy]
  have zero : ψ [(x,0)] = 0 := by
    rw [← h.2.1]
    apply h.1
    intro y
    simp [GroupRingZ.coeff,GroupRingZ.zero]
  induction a using Int.induction_on with
  | zero => simp [zero]
  | succ i ih => rw [plus, ih, Int.cast_add, Int.cast_one, add_mul, one_mul]; rfl
  | pred i ih =>
    have e := plus (-(i : ℤ)-1) 1
    rw [sub_add_cancel,ih] at e
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul]
    exact eq_sub_of_add_eq e.symm

theorem OMA.solution : OMA.R_mo_487417_R1.H1 := by
  intro k _ _ R _ g one mul
  let u (x : k) : R := if x = 0 then 0 else g x
  have mult (x y : k) : u (x*y) = u x * u y := by
    by_cases hx : x = 0
    · simp [hx,u]
    by_cases hy : y = 0
    · simp [hy,u]
    simp [u,hx,hy,mul x y hx hy]
  have row (x : k) (a : ℤ) (y : GroupRingZ k) :
      val g (y.map (fun q => (x*q.1,a*q.2))) = (a : R) * u x * val g y := by
    induction y with
    | nil => simp [val]
    | cons t y ih =>
      rw [List.map_cons]
      change ((a*t.2 : ℤ) : R) * u (x*t.1) + val g (y.map (fun q => (x*q.1,a*q.2))) = _ * ((t.2 : R) * u t.1 + val g y)
      rw [mult,Int.cast_mul,ih]
      ring
  refine ⟨val g,⟨?_,rfl,?_,?_,?_,?_⟩,?_,fun _ => rfl,?_⟩
  · intro x y eq
    let s := (x ++ y).toFinset.image Prod.fst
    rw [collect g s x (fun t ht => Finset.mem_image.mpr ⟨t,by simp [ht],rfl⟩),
        collect g s y (fun t ht => Finset.mem_image.mpr ⟨t,by simp [ht],rfl⟩)]
    exact Finset.sum_congr rfl fun i _ => by rw [eq i]
  · simp [val,GroupRingZ.one,one]
  · intros; simp [val,GroupRingZ.add]
  · intro x
    induction x with
    | nil => simp [val,GroupRingZ.neg]
    | cons t x ih =>
      simp [val,GroupRingZ.neg,Function.comp_def] at ih ⊢
      rw [ih]
      split <;> ring
  · intro x y
    induction x with
    | nil => simp [val,GroupRingZ.mul]
    | cons t x ih =>
      have add (a b : GroupRingZ k) : val g (a ++ b) = val g a + val g b := by simp [val]
      unfold GroupRingZ.mul at ih ⊢
      rw [List.flatMap_cons,add,row,ih]
      change _ = ((t.2 : R) * u t.1 + val g x) * _
      rw [add_mul]
  · intro n d hd
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [diagClass,finSumR]
      change ((1 : ℤ) : R) * u (d 0) + val g (diagClass (fun i => d i.succ)) = _
      rw [ih _ (fun i => hd i.succ),Int.cast_one,one_mul,show u (d 0) = g (d 0) from if_neg (hd 0)]
  · intro ψ h hg z
    induction z with
    | nil => exact h.2.1
    | cons t z ih =>
      change ψ (GroupRingZ.add [(t.1,t.2)] z) = (t.2 : R) * u t.1 + val g z
      rw [h.2.2.2.1,scalar ψ h t.1 t.2,ih]
      by_cases e : t.1 = 0
      · have hz : ψ (GroupRingZ.single t.1) = 0 := by
          rw [← h.2.1]
          apply h.1
          intro y
          by_cases hy : y = 0 <;> simp [GroupRingZ.coeff,GroupRingZ.zero,GroupRingZ.single,e,hy,eq_comm]
        rw [hz,show u t.1 = 0 from if_pos e]
      · rw [hg _ e,show u t.1 = g t.1 from if_neg e]
