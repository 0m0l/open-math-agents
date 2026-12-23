import OMAStatements.S_mo_108588

open OMA.S_mo_108588

namespace OMA.P_mo_108588

def det {K : Type*} [CommRing K] (q r p : K × K) : K :=
  (r.1-q.1)*(p.2-q.2)-(r.2-q.2)*(p.1-q.1)

lemma det_zero {K : Type*} [Field K] {q r p : K × K} {a b c : K}
    (h : a ≠ 0 ∨ b ≠ 0) (hq : a*q.1+b*q.2=c)
    (hr : a*r.1+b*r.2=c) (hp : a*p.1+b*p.2=c) : det q r p = 0 := by
  unfold det
  rcases h with h|h
  · apply (mul_eq_zero.mp (show a*((r.1-q.1)*(p.2-q.2)-(r.2-q.2)*(p.1-q.1))=0 by
      linear_combination (p.2-q.2)*(hr-hq)-(r.2-q.2)*(hp-hq))).resolve_left h
  · apply (mul_eq_zero.mp (show b*((r.1-q.1)*(p.2-q.2)-(r.2-q.2)*(p.1-q.1))=0 by
      linear_combination (r.1-q.1)*(hp-hq)-(p.1-q.1)*(hr-hq))).resolve_left h

lemma line {K : Type*} [Field K] {q r p : K × K} (h : q ≠ r)
    {a b c : K} (hq : a*q.1+b*q.2=c) (hr : a*r.1+b*r.2=c)
    (hd : det q r p = 0) : a*p.1+b*p.2=c := by
  unfold det at hd
  by_cases hx : r.1-q.1=0
  · have hy : r.2-q.2 ≠ 0 := by
      intro hy
      exact h (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
    have he : (r.2-q.2)*(a*p.1+b*p.2-c)=0 := by
      linear_combination (p.2-q.2)*(hr-hq)+(r.2-q.2)*hq-a*hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hy)
  · have he : (r.1-q.1)*(a*p.1+b*p.2-c)=0 := by
      linear_combination (p.1-q.1)*(hr-hq)+(r.1-q.1)*hq+b*hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hx)

def L (q r : ℝ × ℝ) := (r.1-q.1)^2+(r.2-q.2)^2

lemma Lpos {q r : ℝ × ℝ} (h : q ≠ r) : 0 < L q r := by
  unfold L
  by_contra! he
  apply h
  apply Prod.ext <;> nlinarith [sq_nonneg (r.1-q.1), sq_nonneg (r.2-q.2)]

def P (q r : ℝ × ℝ) (t : ℝ) := (q.1+t*(r.1-q.1),q.2+t*(r.2-q.2))

lemma param {q r s : ℝ × ℝ} (h : q ≠ r) (hd : det q r s = 0) :
    ∃ t, s = P q r t := by
  unfold det at hd
  by_cases hx : r.1-q.1=0
  · have hy : r.2-q.2 ≠ 0 := by
      intro he
      exact h (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp he).symm)
    refine ⟨(s.2-q.2)/(r.2-q.2), ?_⟩
    have he : s.1-q.1=0 := by
      rw [hx, zero_mul, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left hy
    apply Prod.ext
    · simpa [P, hx] using sub_eq_zero.mp he
    · simp [P]; field_simp; linarith
  · refine ⟨(s.1-q.1)/(r.1-q.1), ?_⟩
    apply Prod.ext <;> simp [P] <;> field_simp <;> linarith

lemma middle (p q r : ℝ × ℝ) (u v w : ℝ) (hu : u < v) (hw : v < w)
    (hd : det q r p ≠ 0) :
    L (P q r v) (P q r u) < L p (P q r u) ∨
    L (P q r v) (P q r w) < L p (P q r w) := by
  have hn : p ≠ P q r v := by
    intro h
    apply hd
    rw [h]
    simp [det, P]
    ring
  have hp := Lpos hn
  let D := (P q r v).1-p.1
  let E := (P q r v).2-p.2
  let k := D*(r.1-q.1)+E*(r.2-q.2)
  have hdiff (t : ℝ) : L p (P q r t) - L (P q r v) (P q r t) =
      L p (P q r v) + 2*(t-v)*k := by
    simp [L, P, k, D, E]
    ring
  by_cases hk : 0 ≤ k
  · right
    have hm := mul_nonneg (sub_nonneg.mpr hw.le) hk
    linarith [hdiff w]
  · left
    have hm := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu.le) (le_of_not_ge hk)
    linarith [hdiff u]

lemma improve (p q r : ℝ × ℝ) (u v : ℝ) (huv : u ≠ v)
    (hd : det q r p ≠ 0)
    (hl : L (P q r u) (P q r v) < L p (P q r v)) :
    det p (P q r v) (P q r u) ≠ 0 ∧
    (det p (P q r v) (P q r u))^2 / L p (P q r v) <
      (det q r p)^2 / L q r := by
  have he : det p (P q r v) (P q r u) = (u-v)*det q r p := by
    simp [det,P]
    ring
  have hl' : L (P q r u) (P q r v) = (v-u)^2 * L q r := by
    simp [L,P]
    ring
  have hqr : q ≠ r := by
    rintro rfl
    simp [det] at hd
  have hpos := Lpos hqr
  have hp : 0 < L p (P q r v) := by
    rw [hl'] at hl
    exact lt_of_le_of_lt (mul_nonneg (sq_nonneg _) hpos.le) hl
  refine ⟨?_, ?_⟩
  · rw [he]
    exact mul_ne_zero (sub_ne_zero.mpr huv) hd
  · rw [he, mul_pow, div_lt_div_iff₀ hp hpos]
    have hsq : (u-v)^2 = (v-u)^2 := by ring
    rw [hsq]
    rw [hl'] at hl
    nlinarith [mul_lt_mul_of_pos_right hl (sq_pos_of_ne_zero hd)]

lemma real_part (S : Finset (ℝ × ℝ))
    (hn : ¬ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z ∈ S, a*z.1+b*z.2=c) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      {z : ℝ × ℝ | z ∈ S ∧ a*z.1+b*z.2=c}.ncard = 2 := by
  classical
  have hs : S.Nonempty := by
    by_contra h
    apply hn
    exact ⟨1,0,0,Or.inl one_ne_zero,fun z hz => (h ⟨z,hz⟩).elim⟩
  obtain ⟨q,hq⟩ := hs
  obtain ⟨r,hr,hqr⟩ : ∃ r ∈ S, q ≠ r := by
    by_contra! h
    exact hn ⟨1,0,q.1,Or.inl one_ne_zero,by intro z hz; rw [← h z hz]; ring⟩
  have hab (q r : ℝ × ℝ) (hqr : q ≠ r) : q.2-r.2 ≠ 0 ∨ r.1-q.1 ≠ 0 := by
    by_contra! h
    exact hqr (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))
  obtain ⟨p,hp,hd⟩ : ∃ p ∈ S, det q r p ≠ 0 := by
    by_contra! h
    refine hn ⟨q.2-r.2,r.1-q.1,(q.2-r.2)*q.1+(r.1-q.1)*q.2,hab q r hqr,?_⟩
    intro z hz
    unfold det at h
    linear_combination h z hz
  let T := ((S ×ˢ S) ×ˢ S).filter (fun z => det z.1.1 z.1.2 z.2 ≠ 0)
  have ht : T.Nonempty := ⟨((q,r),p), by simp [T,hq,hr,hp,hd]⟩
  obtain ⟨⟨⟨q,r⟩,p⟩,hm,hmin⟩ := T.exists_min_image (fun z => (det z.1.1 z.1.2 z.2)^2 / L z.1.1 z.1.2) ht
  simp [T] at hm
  obtain ⟨⟨⟨hq,hr⟩,hp⟩,hd⟩ := hm
  have hqr : q ≠ r := by
    rintro rfl
    simp [det] at hd
  refine ⟨q.2-r.2,r.1-q.1,(q.2-r.2)*q.1+(r.1-q.1)*q.2,hab q r hqr,?_⟩
  have he : {z : ℝ × ℝ | z ∈ S ∧ (q.2-r.2)*z.1+(r.1-q.1)*z.2 =
      (q.2-r.2)*q.1+(r.1-q.1)*q.2} = {q,r} := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs,he⟩
      by_contra! h
      obtain ⟨t,rfl⟩ := param hqr (show det q r s=0 by unfold det; linear_combination he)
      have h0 : P q r 0 = q := by simp [P]
      have h1 : P q r 1 = r := by simp [P]
      have ht0 : t ≠ 0 := fun e => h.1 (e ▸ h0)
      have ht1 : t ≠ 1 := fun e => h.2 (e ▸ h1)
      have bad (u v : ℝ) (hu : P q r u ∈ S) (hv : P q r v ∈ S) (hne : u ≠ v)
          (hl : L (P q r u) (P q r v) < L p (P q r v)) : False := by
        obtain ⟨hdet,hlt⟩ := improve p q r u v hne hd hl
        exact (not_lt_of_ge (hmin ((p,P q r v),P q r u) (by simp [T,hp,hv,hu,hdet]))) hlt
      have hq' : P q r 0 ∈ S := by rw [h0]; exact hq
      have hr' : P q r 1 ∈ S := by rw [h1]; exact hr
      rcases lt_or_gt_of_ne ht0 with ht | ht
      · rcases middle p q r t 0 1 ht zero_lt_one hd with h|h
        · exact bad 0 t hq' hs ht.ne' h
        · exact bad 0 1 hq' hr' zero_ne_one h
      · rcases lt_or_gt_of_ne ht1 with ht'|ht'
        · rcases middle p q r 0 t 1 ht ht' hd with h|h
          · exact bad t 0 hs hq' ht.ne' h
          · exact bad t 1 hs hr' ht'.ne h
        · rcases middle p q r 0 1 t zero_lt_one ht' hd with h|h
          · exact bad 1 0 hr' hq' one_ne_zero h
          · exact bad 1 t hr' hs ht'.ne h
    · rintro (rfl|rfl)
      · exact ⟨hq,rfl⟩
      · exact ⟨hr,by ring⟩
  rw [he, Set.ncard_pair hqr]

abbrev Q := QuadraticAlgebra ℤ (-3) 0

def pts : Fin 9 → Q × Q := ![
  (⟨0,0⟩,⟨-3458,0⟩), (⟨0,0⟩,⟨637,273⟩), (⟨0,0⟩,⟨637,-273⟩),
  (⟨-1729,0⟩,⟨0,0⟩), (⟨665,-399⟩,⟨0,0⟩), (⟨665,399⟩,⟨0,0⟩),
  (⟨-3458,0⟩,⟨3458,0⟩), (⟨988,494⟩,⟨1235,-247⟩), (⟨988,-494⟩,⟨1235,247⟩)]

lemma pts_inj : Function.Injective pts := by
  have h : ∀ i j : Fin 9, pts i = pts j → i = j := by decide
  exact h

lemma pts_three : ∀ i j : Fin 9, i ≠ j → ∃ k : Fin 9, k ≠ i ∧ k ≠ j ∧
    det (pts i) (pts j) (pts k) = 0 := by decide

lemma pts_noncol : det (pts 0) (pts 1) (pts 3) ≠ 0 := by decide

noncomputable def root : ℂ := ⟨0,Real.sqrt 3⟩

noncomputable def φ : Q →ₐ[ℤ] ℂ := QuadraticAlgebra.lift ⟨root, by
  apply Complex.ext <;> simp [root, Complex.mul_re, Complex.mul_im, Algebra.smul_def]
  ⟩

lemma φinj : Function.Injective φ := by
  intro x y h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [φ, QuadraticAlgebra.lift, root, Algebra.smul_def, Complex.mul_re, Complex.mul_im] at h1 h2
  apply QuadraticAlgebra.ext
  · exact_mod_cast h1
  · exact_mod_cast h2

noncomputable def cp (i : Fin 9) : ℂ × ℂ := (φ (pts i).1, φ (pts i).2)

lemma cpinj : Function.Injective cp := by
  intro i j h
  exact pts_inj (Prod.ext (φinj (congrArg Prod.fst h)) (φinj (congrArg Prod.snd h)))

lemma det_cp (i j k : Fin 9) : det (cp i) (cp j) (cp k) = φ (det (pts i) (pts j) (pts k)) := by
  simp [cp, det]

lemma complex_part :
    ∃ S : Finset (ℂ × ℂ), S.card = 9 ∧
        (¬ ∃ a b c : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z ∈ S, a*z.1+b*z.2=c) ∧
        ∀ a b c : ℂ, (a ≠ 0 ∨ b ≠ 0) →
          {z : ℂ × ℂ | z ∈ S ∧ a*z.1+b*z.2=c}.ncard ≠ 2 := by
  classical
  let S := Finset.univ.map ⟨cp,cpinj⟩
  have hm (i : Fin 9) : cp i ∈ S := by simp [S]
  refine ⟨S,by simp [S],?_,?_⟩
  · rintro ⟨a,b,c,hab,h⟩
    have hd := det_zero hab (h _ (hm 0)) (h _ (hm 1)) (h _ (hm 3))
    rw [det_cp, ← map_zero φ] at hd
    exact pts_noncol (φinj hd)
  · intro a b c hab he
    obtain ⟨x,y,hxy,hset⟩ := Set.ncard_eq_two.mp he
    have hx : x ∈ S ∧ a*x.1+b*x.2=c := by
      change x ∈ {z | z ∈ S ∧ a*z.1+b*z.2=c}
      rw [hset]; simp
    have hy : y ∈ S ∧ a*y.1+b*y.2=c := by
      change y ∈ {z | z ∈ S ∧ a*z.1+b*z.2=c}
      rw [hset]; simp
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx.1
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hy.1
    change cp i = x at hi
    change cp j = y at hj
    subst x; subst y
    obtain ⟨k,hki,hkj,hdet⟩ := pts_three i j (fun e => hxy (congrArg cp e))
    have hd : det (cp i) (cp j) (cp k) = 0 := by rw [det_cp,hdet,map_zero]
    have hk : cp k ∈ {z | z ∈ S ∧ a*z.1+b*z.2=c} := ⟨hm k,line hxy hx.2 hy.2 hd⟩
    rw [hset] at hk
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
    exact hk.elim (fun h => hki (cpinj h)) (fun h => hkj (cpinj h))

end OMA.P_mo_108588

theorem OMA.solution : type_of% @OMA.S_mo_108588.main := by
  exact ⟨OMA.P_mo_108588.real_part, OMA.P_mo_108588.complex_part⟩
