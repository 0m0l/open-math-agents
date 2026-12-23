import OMAStatements.S_mo_71614

-- Credit: @PianothShaveck
-- Source: https://mathoverflow.net/questions/71614
-- Standard weak typicality (cf. the reference to El Gamal and Kim
-- in the answer by Micheal). Crux: take a signed square root
-- of excess surprisal. Block length one forces this coordinate.
namespace OMA.S_mo_71614
open Real

lemma slab {α : Type} (p : α → ℝ) {n : ℕ} (x : Fin n → α) (h ε : ℝ) :
    band p x h ε ↔ (∀ i, 0 < p (x i)) ∧ |(∑ i, -log (p (x i))) - n*h| ≤ n*ε := by
  unfold band
  apply and_congr_right
  intro hp
  rw [Real.log_prod (fun i _ => (hp i).ne'), Finset.sum_neg_distrib]

lemma recover {p : ℝ → ℝ} {m : ℝ} {e : ℝ ≃o ℝ}
    (hp : ∀ x, 0 < p x) (h : shells p m e) (x : ℝ) : excess p m x = e x ^ 2 := by
  obtain ⟨E,he,hb⟩ := h.2 1
  have ht : band p (fun _ : Fin 1 => x) (-log (p x)) 0 :=
    ⟨fun _ => hp x,by simp⟩
  have := (hb _ _ _).mp ht
  simp [he] at this
  unfold excess
  linarith

lemma necessary {p : ℝ → ℝ} {m : ℝ} (hp : ∀ x, 0 < p x)
    (e : ℝ ≃o ℝ) (h : shells p m e) : profile p m := by
  have hz := h.1
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    rw [recover hp h, recover hp h]
    have := e.strictMono hxy
    have H := e.monotone (show y ≤ m from hy)
    nlinarith
  · intro x hx y hy hxy
    rw [recover hp h, recover hp h]
    have := e.strictMono hxy
    have H := e.monotone (show m ≤ x from hx)
    nlinarith
  · intro r hr
    refine ⟨⟨e.symm (-√r),?_,?_⟩,⟨e.symm (√r),?_,?_⟩⟩
    · rw [← e.le_iff_le,e.apply_symm_apply,hz]
      exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    · rw [recover hp h,e.apply_symm_apply,neg_sq,Real.sq_sqrt hr]
    · change m ≤ e.symm (√r)
      rw [← e.le_iff_le,e.apply_symm_apply,hz]
      exact Real.sqrt_nonneg _
    · rw [recover hp h,e.apply_symm_apply,Real.sq_sqrt hr]

end OMA.S_mo_71614
open Real OMA.S_mo_71614

theorem OMA.solution : type_of% @OMA.S_mo_71614.main := by
  refine ⟨@slab,?_⟩
  intro p m hp
  refine ⟨⟨?_,fun h => necessary hp _ h.choose_spec.1⟩,necessary hp⟩
  rintro ⟨left,right,onto⟩
  let s := excess p m
  have z : s m = 0 := sub_self _
  have nn (x : ℝ) : 0 ≤ s x := by
    rw [← z]
    rcases le_total x m with h|h
    · exact left.antitoneOn h (Set.mem_Iic.mpr le_rfl) h
    · exact right.monotoneOn (Set.mem_Ici.mpr le_rfl) h h
  let f (x : ℝ) := if x ≤ m then -√(s x) else √(s x)
  have fz : f m = 0 := by simp [f,z]
  have sq (x : ℝ) : f x ^ 2 = s x := by
    unfold f
    split <;> simp [Real.sq_sqrt (nn x)]
  have l (x : ℝ) (hx : x ≤ m) : f x = -√(s x) := if_pos hx
  have r (x : ℝ) (hx : m ≤ x) : f x = √(s x) := by
    rcases hx.eq_or_lt with rfl | h
    · simp [fz,z]
    · exact if_neg h.not_ge
  have inc : StrictMono f := by
    intro x y h
    by_cases a : y ≤ m
    · rw [l _ (h.le.trans a),l _ a]
      exact neg_lt_neg (Real.sqrt_lt_sqrt (nn y) (left (h.le.trans a) a h))
    by_cases b : m ≤ x
    · rw [r _ b,r _ (b.trans h.le)]
      exact Real.sqrt_lt_sqrt (nn x) (right b (b.trans h.le) h)
    rw [l _ (le_of_not_ge b),r _ (le_of_not_ge a)]
    exact lt_of_le_of_lt (neg_nonpos.mpr (Real.sqrt_nonneg _))
      (Real.sqrt_pos.mpr (z ▸ (show s m < s y from right (Set.mem_Ici.mpr le_rfl) (le_of_not_ge a) (lt_of_not_ge a))))
  have sur : Function.Surjective f := by
    intro t
    obtain ⟨⟨x,hx,ax⟩,⟨y,hy,ay⟩⟩ := onto (t^2) (sq_nonneg _)
    rcases le_total t 0 with ht|ht
    · exact ⟨x,by rw [l x hx,show s x = _ from ax,Real.sqrt_sq_eq_abs,abs_of_nonpos ht,neg_neg]⟩
    · exact ⟨y,by rw [r y hy,show s y = _ from ay,Real.sqrt_sq ht]⟩
  let e : ℝ ≃o ℝ := ⟨Equiv.ofBijective f ⟨inc.injective,sur⟩, inc.le_iff_le⟩
  refine ⟨e,⟨fz,?_⟩,?_⟩
  · intro n
    refine ⟨Homeomorph.piCongrRight (fun _ : Fin n => e.toHomeomorph),fun _ _ => rfl,?_⟩
    intro x h ε
    rw [slab, and_iff_right (fun i => hp _)]
    change _ ↔ |(∑ i, (f (x i))^2) - n*(h + log (p m))| ≤ n*ε
    simp_rw [sq,s,excess]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_neg_distrib]
    ring_nf
  · intro d hd
    apply DFunLike.ext
    intro x
    change d x = f x
    have hs : f x ^ 2 = d x ^ 2 := (sq x).trans (recover hp hd x)
    rcases le_total x m with h|h
    · have h1 := d.monotone h
      rw [hd.1] at h1
      have h2 := inc.monotone h
      rw [fz] at h2
      nlinarith
    · have h1 := d.monotone h
      rw [hd.1] at h1
      have h2 := inc.monotone h
      rw [fz] at h2
      nlinarith
