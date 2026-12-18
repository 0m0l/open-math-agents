import OMAStatements.S_mo_464059

namespace OMA.S_mo_464059

private theorem ip_comm (x y : Plane) : ip x y = ip y x := by unfold ip; ring

private theorem unit_bound (u v : Plane) (hu : unit u) (hv : unit v) : (ip u v)^2 ≤ 1 := by
  have h : ip u u * ip v v - (ip u v)^2 = (u.1*v.2-u.2*v.1)^2 := by unfold ip; ring
  change ip u u = 1 at hu
  change ip v v = 1 at hv
  rw [hu,hv] at h
  nlinarith [sq_nonneg (u.1*v.2-u.2*v.1)]

private theorem triple_det (u v w : Plane) (hu : unit u) (hv : unit v) (hw : unit w) :
    determinant (ip u v) (ip v w) (ip u w) = 0 := by
  have h : ip u u * ip v v * ip w w + 2*ip u v*ip v w*ip u w -
      ip u v^2 * ip w w - ip v w^2 * ip u u - ip u w^2 * ip v v = 0 := by unfold ip; ring
  change ip u u = 1 at hu
  change ip v v = 1 at hv
  change ip w w = 1 at hw
  simpa [hu,hv,hw,determinant] using h

private theorem middle (a b t : ℝ) (ha : a^2 ≤ 1) (ht : t^2 ≤ 1)
    (h : determinant a b t = 0) :
    ∃ v : Plane, unit v ∧ ip (1,0) v = a ∧ ip v (t,Real.sqrt (1-t^2)) = b := by
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1-t^2)
  unfold determinant at h
  by_cases he : t^2 = 1
  · have hz : Real.sqrt (1-t^2) = 0 := by simp [he]
    have hab : b=a*t := by
      have hh : (b-a*t)^2 = 0 := by linear_combination -h + (a^2-1)*(he)
      nlinarith [sq_eq_zero_iff.mp hh]
    refine ⟨(a,Real.sqrt (1-a^2)), ?_, ?_, ?_⟩
    · change a*a + Real.sqrt (1-a^2)*Real.sqrt (1-a^2) = 1
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1-a^2)]
    · simp [ip]
    · simp [ip,hz,hab]
  · have hn : Real.sqrt (1-t^2) ≠ 0 := by intro hz; rw [hz] at hs; norm_num at hs; apply he; linarith
    refine ⟨(a,(b-a*t)/Real.sqrt (1-t^2)),?_,?_,?_⟩
    · change a*a + ((b-a*t)/Real.sqrt (1-t^2))*((b-a*t)/Real.sqrt (1-t^2)) = 1
      field_simp
      linear_combination -h + (a^2-1)*hs
    · simp [ip]
    · simp [ip,hn]

private theorem planar_iff (a b c d t : ℝ) (ha : a^2 ≤ 1) (hd : d^2 ≤ 1) :
    possible a b c d t ↔ t^2 ≤ 1 ∧ determinant a b t = 0 ∧ determinant d c t = 0 := by
  constructor
  · rintro ⟨u,v,w,z,hu,hv,hw,hz,rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨unit_bound u w hu hw, triple_det u v w hu hv hw, ?_⟩
    rw [ip_comm z u, ip_comm w z]
    exact triple_det u z w hu hz hw
  · rintro ⟨ht,h1,h2⟩
    obtain ⟨v,hv,hav,hbv⟩ := middle a b t ha ht h1
    obtain ⟨z,hz,hdz,hcz⟩ := middle d c t hd ht h2
    refine ⟨(1,0),v,(t,Real.sqrt (1-t^2)),z,by norm_num [unit,ip],hv,?_,hz,hav,hbv,?_,?_,?_⟩
    · change t*t+Real.sqrt (1-t^2)*Real.sqrt (1-t^2)=1
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1-t^2)]
    · rw [ip_comm]; exact hcz
    · rw [ip_comm]; exact hdz
    · simp [ip]

end OMA.S_mo_464059

namespace OMA.S_mo_464059
open Matrix SimpleGraph

private theorem graph_high {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    determines G (d+2) isUnit ↔ G = ⊤ := by
  classical
  constructor
  · intro hh
    apply (SimpleGraph.eq_top_iff_forall_ne_adj).2
    intro u v huv
    by_contra huv'
    let e (i : Fin (d+2)) (s : ℝ) : Fin (d+2) → ℝ := Pi.single i s
    have h01 : (0:Fin (d+2)) ≠ 1 := by intro hf; have hv := congrArg Fin.val hf; simp at hv
    have dot (i j : Fin (d+2)) (r s : ℝ) :
        dotProduct (e i r) (e j s) = if i=j then r*s else 0 := by
      by_cases h : i=j <;> simp [e,h, eq_comm]
    let x (i : V) := if i=u ∨ i=v then e 1 1 else e 0 1
    let y (i : V) := if i=u then e 1 (-1) else x i
    have hxu (i : V) : isUnit (x i) := by unfold x; split <;> simp [isUnit,dot]
    have hyu (i : V) : isUnit (y i) := by unfold y; split <;> simp_all [isUnit]
    have hxy (i j : V) (h : G.Adj i j) : dotProduct (x i) (x j) = dotProduct (y i) (y j) := by
      by_cases hi : i=u
      · subst i
        have hj1 := h.ne.symm
        have hj2 : j ≠ v := by rintro rfl; contradiction
        simp [x,y,hj1,hj2,dot,h01.symm]
      by_cases hj : j=u
      · subst j
        have hi2 : i ≠ v := by rintro rfl; exact huv' h.symm
        simp [x,y,hi,hi2,dot,h01]
      simp [y,hi,hj]
    have hh' := hh x y hxu hyu hxy u v
    norm_num [x,y,huv,huv.symm,dot] at hh'
  · rintro rfl x y hx hy he i j
    by_cases h : i=j
    · subst j; exact (hx i).trans (hy i).symm
    · exact he i j ((top_adj i j).2 h)

private theorem graph_unknown {V : Type*} [Nonempty V] (G : SimpleGraph V) (d : ℕ) :
    ¬ determines G (d+2) (fun x => x ≠ 0) := by
  classical
  let u : V := Classical.arbitrary V
  let e (i : Fin (d+2)) (s : ℝ) : Fin (d+2) → ℝ := Pi.single i s
  have h01 : (0:Fin (d+2)) ≠ 1 := by intro hf; have hv := congrArg Fin.val hf; simp at hv
  have dot (i j : Fin (d+2)) (r s : ℝ) :
      dotProduct (e i r) (e j s) = if i=j then r*s else 0 := by
    by_cases h : i=j <;> simp [e,h, eq_comm]
  let x (i : V) := if i=u then e 1 1 else e 0 1
  let y (i : V) := if i=u then e 1 2 else e 0 1
  have ne (i : Fin (d+2)) (s : ℝ) (hs : s ≠ 0) : e i s ≠ 0 := by
    intro he
    have := congrFun he i
    simp [e,hs] at this
  intro h
  have hxy (i j : V) (hadj : G.Adj i j) :
      dotProduct (x i) (x j) = dotProduct (y i) (y j) := by
    have hij := hadj.ne
    by_cases hi : i=u <;> by_cases hj : j=u <;> simp_all [x,y,h01.symm]
  have hh := h x y (fun i => by unfold x; split <;> apply ne <;> norm_num)
    (fun i => by unfold y; split <;> apply ne <;> norm_num) hxy u u
  norm_num [x,y,dot] at hh

end OMA.S_mo_464059

namespace OMA.S_mo_464059
open Matrix SimpleGraph

private theorem dot_one (x y : Fin 1 → ℝ) : dotProduct x y = x 0 * y 0 := by simp [dotProduct]

private theorem unit_ne {d : ℕ} (x : Fin d → ℝ) (hx : isUnit x) : x ≠ 0 := by
  rintro rfl
  simp [isUnit] at hx

private theorem ratio {V : Type*} {G : SimpleGraph V} (x y : V → Fin 1 → ℝ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (he : ∀ i j, G.Adj i j → dotProduct (x i) (x j) = dotProduct (y i) (y j)) :
    ∃ r : V → ℝ, (∀ i, r i ≠ 0) ∧ (∀ i j, G.Adj i j → r i*r j=1) ∧
      ∀ i j, r i*r j=1 ↔ dotProduct (x i) (x j) = dotProduct (y i) (y j) := by
  have nz (z : Fin 1 → ℝ) (hz : z ≠ 0) : z 0 ≠ 0 := by
    intro h; apply hz; funext i; fin_cases i; exact h
  let r (i : V) := y i 0 / x i 0
  have eqv (i j : V) : r i*r j=1 ↔ dotProduct (x i) (x j) = dotProduct (y i) (y j) := by
    rw [dot_one,dot_one]
    unfold r
    field_simp [nz _ (hx i),nz _ (hx j)]
    tauto
  exact ⟨r,fun i => div_ne_zero (nz _ (hy i)) (nz _ (hx i)),
    fun i j hij => (eqv i j).2 (he i j hij),eqv⟩

private theorem ratio_walk {V : Type*} {G : SimpleGraph V} (r : V → ℝ)
    (hn : ∀ i, r i ≠ 0) (he : ∀ i j, G.Adj i j → r i*r j=1)
    {i j : V} (w : G.Walk i j) :
    r j = if Even w.length then r i else (r i)⁻¹ := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    have h : r b = (r a)⁻¹ := by
      apply (mul_left_cancel₀ (hn a))
      rw [he a b hab, mul_inv_cancel₀ (hn a)]
    rw [ih,h]
    by_cases hlen : Even w.length <;> simp [Walk.length_cons,Nat.even_add_one,hlen]

private theorem unit_connected {V : Type*} (G : SimpleGraph V) :
    determines G 1 isUnit ↔ G.Preconnected := by
  classical
  constructor
  · intro hh u v
    by_contra h
    let x (_ : V) (_ : Fin 1) : ℝ := 1
    let y (i : V) (_ : Fin 1) : ℝ := if G.Reachable u i then 1 else -1
    have hy (i : V) : isUnit (y i) := by
      by_cases hi : G.Reachable u i <;> norm_num [isUnit,dot_one,y,hi]
    have he (i j : V) (hij : G.Adj i j) : dotProduct (x i) (x j) = dotProduct (y i) (y j) := by
      have hh : G.Reachable u i ↔ G.Reachable u j :=
        ⟨fun a => a.trans hij.reachable, fun a => a.trans hij.symm.reachable⟩
      by_cases hj : G.Reachable u j <;> norm_num [x,y,dot_one,hh,hj]
    have hh' := hh x y (fun i => by simp [isUnit,x,dot_one]) hy he u v
    norm_num [dot_one,x,y,h] at hh'
  · intro hc x y hx hy he i j
    obtain ⟨r,hn,heq,hd⟩ := ratio x y (fun i => unit_ne _ (hx i)) (fun i => unit_ne _ (hy i)) he
    have hii := (hd i i).2 ((hx i).trans (hy i).symm)
    have hri : (r i)⁻¹ = r i := by
      apply mul_left_cancel₀ (hn i)
      rw [mul_inv_cancel₀ (hn i),hii]
    obtain ⟨w⟩ := hc i j
    have hw := ratio_walk r hn heq w
    rw [hri,ite_self] at hw
    exact (hd i j).1 (by rwa [hw])

private theorem unknown_line {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    determines G 1 (fun x => x ≠ 0) ↔ G.Preconnected ∧ ¬ G.Colorable 2 := by
  classical
  constructor
  · intro hh
    refine ⟨(unit_connected G).1 (fun x y hx hy => hh x y
      (fun i => unit_ne _ (hx i)) (fun i => unit_ne _ (hy i))), ?_⟩
    rintro ⟨c⟩
    let x (_ : V) (_ : Fin 1) : ℝ := 1
    let y (i : V) (_ : Fin 1) : ℝ := if c i = 0 then 2 else 1/2
    have hy (i : V) : y i ≠ 0 := by
      intro hz
      have hh' := congrFun hz 0
      by_cases hi : c i=0 <;> norm_num [y,hi] at hh'
    have he (i j : V) (hij : G.Adj i j) : dotProduct (x i) (x j) = dotProduct (y i) (y j) := by
      have hne := c.valid hij
      by_cases hi : c i=0 <;> by_cases hj : c j=0 <;> norm_num [x,y,dot_one,hi,hj] <;> omega
    let u : V := Classical.arbitrary V
    have hz := hh x y (fun i h => by have := congrFun h 0; norm_num [x] at this) hy he u u
    by_cases hu : c u=0 <;> norm_num [x,y,dot_one,hu] at hz
  · rintro ⟨hc,hnc⟩ x y hx hy he i j
    obtain ⟨r,hn,heq,hd⟩ := ratio x y hx hy he
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnc
    push Not at hnc
    obtain ⟨u,w,hw⟩ := hnc
    have inv := ratio_walk r hn heq w
    simp only [if_neg hw] at inv
    have h1 : r u*r u=1 := by nth_rw 2 [inv]; exact mul_inv_cancel₀ (hn u)
    have all_eq (v : V) : r v = r u := by
      obtain ⟨p⟩ := hc u v
      simpa [← inv] using ratio_walk r hn heq p
    exact (hd i j).1 (by rw [all_eq i,all_eq j,h1])

end OMA.S_mo_464059

namespace OMA.S_mo_464059

private theorem full_planar (a b c d t : ℝ) : possible a b c d t ↔
    a^2 ≤ 1 ∧ d^2 ≤ 1 ∧ t^2 ≤ 1 ∧ determinant a b t=0 ∧ determinant d c t=0 := by
  constructor
  · intro hh
    obtain ⟨u,v,w,z,hu,hv,hw,hz,rfl,rfl,rfl,rfl,rfl⟩ := hh
    have ha := unit_bound u v hu hv
    have hd := unit_bound z u hz hu
    exact ⟨ha,hd,(planar_iff _ _ _ _ _ ha hd).1 ⟨u,v,w,z,hu,hv,hw,hz,rfl,rfl,rfl,rfl,rfl⟩⟩
  · rintro ⟨ha,hd,ht,h1,h2⟩
    exact (planar_iff _ _ _ _ _ ha hd).2 ⟨ht,h1,h2⟩

private theorem formula (a b c d t : ℝ) (h : possible a b c d t) (hne : a*b ≠ c*d) :
    t = (a^2+b^2-c^2-d^2)/(2*(a*b-c*d)) := by
  obtain ⟨_,_,_,h1,h2⟩ := (full_planar _ _ _ _ _).1 h
  apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))).2
  unfold determinant at h1 h2
  linear_combination h1-h2

end OMA.S_mo_464059
open OMA.S_mo_464059
theorem OMA.solution : type_of% @OMA.S_mo_464059.main := by
  refine ⟨full_planar,formula,⟨?_,?_⟩, fun n d G => graph_high G d,
    fun n G => unit_connected G, fun n d G => graph_unknown G d, fun n G => unknown_line G⟩
  all_goals (apply (full_planar _ _ _ _ _).2; norm_num [determinant])
