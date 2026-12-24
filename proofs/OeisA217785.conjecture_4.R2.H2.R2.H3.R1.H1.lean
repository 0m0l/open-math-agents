import OMAReductions.R_OeisA217785_conjecture_4_R2_H2_R2_H3_R1

-- Credit: @damred

/-
The Mersenne branch of Sun's cycle problem

Write n + 2 = 4m = 2^(l+1), normalize the valuation at 2 by v(2) = E,
and let w = E/(2m). The parent reduction supplies the Newton polygons,
inertia orbits, the long cycle and the sign obstruction. We use its
reciprocal roots x, for which x^(n+2) - 1 = (n+2)(x-1).

The small element is obtained as follows.
* Pair roots at distance of valuation > E/2. For a root b on the largest
  layer put θ = b times its mate. The pair stabilizer in inertia fixes θ
  and its fixed elements have valuation divisible by 2w.
* Label pairs by 0 < j < 2m via x² ≡ θ^j to precision E+1. If z is the
  difference in a pair and t = v(x-1), repeated difference of squares
  gives z² ≡ 4θ^j(θ^j-1) to precision 3E+t.
* The even labels and the products within either odd class mod 4 have
  approximately square discriminants. The product across the two odd
  classes has a defect at relative valuation exactly 2w. It cannot
  descend, even after multiplication by any of the former characters.
  Thus some element can move only one odd class: at most m roots.
* A commutator count with the (n-1)-cycle forces the alternating group.
  The endpoint in that count uses m ≡ 2 mod 3.

This proves just H1, under its irreducibility and primitivity hypotheses.
-/

/- A long cycle and an element with support at most (n+2)/4.
   The residue of that last bound mod 3 matters in the endpoint case. -/
namespace SunMersenne
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}
    {f g h : Perm A} {b : A} {m : ℕ}

lemma comm_bound (g h : Perm A) :
    ((h*g)⁻¹*(g*h)).support.card ≤ 3 * (g.support ∩ h.support).card := by
  let S := g.support ∩ h.support
  have hs : ((h*g)⁻¹*(g*h)).support ⊆ S ∪ S.image (g⁻¹ : Perm A) ∪ S.image (h⁻¹ : Perm A) := by
    intro i hi
    have ne : g (h i) ≠ h (g i) := by
      rw [mem_support,mul_apply,Ne,inv_eq_iff_eq] at hi
      exact hi
    by_cases gi : g i = i
    · have hhi : h i ≠ i := fun e => ne (by rw [e,gi,e])
      have h' : h i ∈ S := mem_inter.mpr ⟨mem_support.mpr (by rwa [gi] at ne),
        mem_support.mpr (fun e => hhi (h.injective e))⟩
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨h i,h',by simp⟩))
    by_cases hh : h i = i
    · have h' : g i ∈ S := mem_inter.mpr ⟨mem_support.mpr (fun e => gi (g.injective e)),
        mem_support.mpr (by rw [hh] at ne; exact ne.symm)⟩
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr ⟨g i,h',by simp⟩))))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
      (mem_inter.mpr ⟨mem_support.mpr gi,mem_support.mpr hh⟩))))
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ (S.card + (S.image (g⁻¹ : Perm A)).card) + (S.image (h⁻¹ : Perm A)).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ S.card + S.card + S.card :=
      Nat.add_le_add (Nat.add_le_add_left card_image_le _) card_image_le
    _ = _ := by change S.card + S.card + S.card = 3*S.card; omega

lemma shift_inj (hf : f.IsCycle) {x : A} (hx : x ∈ f.support) :
    Function.Injective (fun i : Fin f.support.card => (f^(i:ℕ)) x) := by
  intro i j h
  have he := hf.pow_eq_pow_iff.mpr ⟨x,mem_support.mp hx,h⟩
  have he' := pow_eq_pow_iff_modEq.mp he
  rw [hf.orderOf] at he'
  exact Fin.ext (he'.eq_of_lt_of_lt i.isLt j.isLt)

lemma count_good (hf : f.IsCycle) (hb : f.supportᶜ = {b})
    (hg : g b ≠ b) (hmin : ∀ q : Perm A, q ∈ G → q ≠ 1 → g.support.card ≤ q.support.card)
    (hgf : g ∈ G) (hff : f ∈ G) :
    (Fintype.card A - g.support.card) * ((g.support.card - 1) / 3) ≤
      (g.support.card - 1) * (g.support.card - 2) := by
  let S := g.support.erase b
  have hbg := mem_support.mpr hg
  have hS : S.card = g.support.card - 1 := card_erase_of_mem hbg
  have gu : g b ∈ S := mem_erase.mpr ⟨hg,mem_support.mpr (fun e => hg (g.injective e))⟩
  have hbs : f b = b := notMem_support.mp (mem_compl.mp (by rw [hb]; simp))
  have hs : S ⊆ f.support := by
    intro x hx
    by_contra ht
    have hx' := mem_compl.mpr ht
    rw [hb,mem_singleton] at hx'
    exact (mem_erase.mp hx).1 hx'
  let I := Fin f.support.card
  let P (i : I) := f^(i:ℕ)
  let L := univ.filter fun i : I => P i (g b) ∉ S
  let T (i : I) := S.filter fun x => P i x ∈ S
  have hfb : Fintype.card A = f.support.card + 1 := by
    have ht : f.supportᶜ.card = 1 := by rw [hb];simp
    rw [card_compl] at ht
    omega
  have hcg : 0 < g.support.card := card_pos.mpr ⟨b,hbg⟩
  have hL : Fintype.card A - g.support.card ≤ L.card := by
    have ht : Lᶜ.card ≤ S.card := by
      apply card_le_card_of_injOn (fun i : I => P i (g b))
      · intro i hi
        by_contra hn
        exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,hn⟩)
      · exact (shift_inj hf (hs gu)).injOn
    rw [card_compl, Fintype.card_fin] at ht
    omega
  have hT (i : I) (hi : i ∈ L) : (g.support.card - 1) / 3 ≤ (T i).card := by
    let p := P i
    let h := p*g*p⁻¹
    have hp : p ∈ G := G.pow_mem hff _
    have hh := G.mul_mem (G.mul_mem hp hgf) (G.inv_mem hp)
    have hpb : p b = b := pow_apply_eq_self_of_apply_eq_self hbs _
    have hhb : h b = p (g b) := by
      simp only [h,mul_apply,inv_eq_iff_eq.mpr hpb.symm]
    have hno : p (g b) ∉ S := (mem_filter.mp hi).2
    have hfix : g (h b) = h b := by
      rw [hhb]; apply notMem_support.mp
      exact fun he => hno (mem_erase.mpr ⟨fun e => hg (p.injective (e.trans hpb.symm)),he⟩)
    have hne : (h*g)⁻¹*(g*h) ≠ 1 := by
      intro he
      have hh' : (g*h) b = (h*g) b := by
        have h1 := congrArg (fun u : Perm A => u b) he
        change ((h*g)⁻¹*(g*h)) b = b at h1
        rwa [mul_apply,inv_eq_iff_eq] at h1
      rw [mul_apply,hfix,mul_apply] at hh'
      exact hg (h.injective hh'.symm)
    have hsub : g.support ∩ h.support ⊆ insert b ((T i).image p) := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hxg,hxh⟩
      by_cases xb : x = b
      · exact mem_insert.mpr (Or.inl xb)
      have hmov : g (p⁻¹ x) ≠ p⁻¹ x := by
        intro he
        exact mem_support.mp hxh (by simp only [h,mul_apply,he];simp)
      refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨p⁻¹ x,?_,by simp⟩))
      apply mem_filter.mpr
      refine ⟨mem_erase.mpr ⟨fun e => xb ((inv_eq_iff_eq.mp e).trans hpb),mem_support.mpr hmov⟩,?_⟩
      change p (p⁻¹ x) ∈ S
      simpa [S] using (mem_erase.mpr ⟨xb,hxg⟩ : x ∈ S)
    have hc : (g.support ∩ h.support).card ≤ (T i).card + 1 :=
      (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
    have hm := (hmin _ (G.mul_mem (G.inv_mem (G.mul_mem hh hgf)) (G.mul_mem hgf hh)) hne).trans
      ((comm_bound g h).trans (Nat.mul_le_mul_left 3 hc))
    omega
  have upper : (L.sigma T).card ≤ ((S.erase (g b)) ×ˢ S).card := by
    apply card_le_card_of_injOn (fun z : (i : I) × A => (z.2,P z.1 z.2))
    · rintro ⟨i,x⟩ h
      rcases mem_sigma.mp h with ⟨hi,hx⟩
      rcases mem_filter.mp hx with ⟨hxs,hxi⟩
      refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,hxs⟩,hxi⟩
      exact fun h => (mem_filter.mp hi).2 (by rw [← h];exact hxi)
    · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj h
      change (x,P i x) = (y,P j y) at h
      obtain ⟨rfl,h⟩ := Prod.mk.inj h
      have hx : x ∈ S := (mem_filter.mp (mem_sigma.mp hi).2).1
      have he := shift_inj hf (hs hx) h
      exact he ▸ rfl
  rw [card_sigma,card_product,card_erase_of_mem gu,hS,Nat.sub_sub,Nat.mul_comm] at upper
  calc
    _ ≤ L.card * ((g.support.card - 1) / 3) := Nat.mul_le_mul_right _ hL
    _ = ∑ _i ∈ L, ((g.support.card - 1) / 3) := by simp
    _ ≤ _ := sum_le_sum hT
    _ ≤ _ := upper

lemma small_ineq {k n : ℕ} (hm : 8 ≤ m) (hr : m % 3 = 2)
    (hn : n + 2 = 4*m) (hk : k ≤ m)
    (hc : (n-k)*((k-1)/3) ≤ (k-1)*(k-2)) :
    (k-1)*(k-1) < n-1 := by
  by_cases h : k ≤ 6
  · have hs : k-1 ≤ 5 := by omega
    have hh := Nat.mul_le_mul hs hs
    omega
  by_cases hkm : k = m
  · subst k
    have h1 : m - 2 = 3*((m-1)/3) := by omega
    have h2 : (m-1)*3 < n-m := by omega
    have h3 := Nat.mul_lt_mul_of_pos_right h2 (show 0 < (m-1)/3 by omega)
    rw [Nat.mul_assoc,← h1] at h3
    exact (hc.not_gt h3).elim
  have hn' : 3*k+2 ≤ n-k := by omega
  have hr' : k-3 ≤ 3*((k-1)/3) := by omega
  have h1 := Nat.mul_le_mul hn' hr'
  rw [← Nat.mul_assoc,Nat.mul_right_comm] at h1
  have h2 := h1.trans (Nat.mul_le_mul_right _ hc)
  have e3 : k-3 + 3 = k := by omega
  have e4 : k - 1 = (k-3)+2 := by omega
  have e5 : k - 2 = (k-3)+1 := by omega
  rw [e4,e5] at h2
  have h4 : 4 ≤ k-3 := by omega
  nlinarith only [h2,h4,congrArg (fun x : ℕ => x*(k-3)) e3]

theorem alternating_of_quarter (hpr : IsPreprimitive G A)
    (hf : f ∈ G) (hcy : f.IsCycle) (hl : f.support.card + 1 = Fintype.card A)
    (hm : 8 ≤ m) (hr : m % 3 = 2) (hn : Fintype.card A + 2 = 4*m)
    (hg : g ∈ G) (hne : g ≠ 1) (hs : g.support.card ≤ m) :
    alternatingGroup A ≤ G := by
  let R (k : ℕ) := ∃ u ∈ G, u ≠ (1 : Perm A) ∧ u.support.card = k
  have he : ∃ k, R k := ⟨_,g,hg,hne,rfl⟩
  obtain ⟨u,hu,hu',huc⟩ := Nat.find_spec he
  have hmin (q : Perm A) (hq : q ∈ G) (hne : q ≠ 1) :
      u.support.card ≤ q.support.card :=
    huc.le.trans (Nat.find_min' he ⟨q,hq,hne,rfl⟩)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show f.supportᶜ.card = 1 by rw [card_compl];omega)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (two_le_card_support_of_ne_one hu'))
  obtain ⟨s,hse⟩ := exists_smul_eq G x b
  have hsb : s.val x = b := hse
  let v := s.val*u*s.val⁻¹
  have hv : v ∈ G := G.mul_mem (G.mul_mem s.prop hu) (G.inv_mem s.prop)
  have hvb : v b ≠ b := by
    rw [← hsb]
    simpa [v] using s.val.injective.ne (mem_support.mp hx)
  have hc : v.support.card = u.support.card := by
    have ht : v.support = u.support.image s.val := by
      ext y
      rw [mem_support,show v = _ from rfl,mul_apply,mul_apply]
      constructor
      · intro h
        exact mem_image.mpr ⟨s.val⁻¹ y,mem_support.mpr (fun e => h (by rw [e];simp)),by simp⟩
      · intro hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        simpa using s.val.injective.ne (mem_support.mp hz)
    exact (congrArg card ht).trans (card_image_of_injective _ s.val.injective)
  have hc' := count_good hcy hb hvb (fun q hq hq' => hc.le.trans (hmin q hq hq')) hv hf
  rw [hc] at hc'
  apply SunPair.small hpr hf hcy hl hu hu'
  rw [show f.support.card = Fintype.card A - 1 by omega]
  exact small_ineq hm hr hn ((hmin _ hg hne).trans hs) hc'
end SunMersenne

namespace SunMersenne
open SunNewton

section Valuation
variable {R : Type} [CommRing R] {Q : Ideal R} {x y z u : R} {i j k : ℕ}

abbrev V (Q : Ideal R) (x : R) (i : ℕ) := x ∈ Q^i ∧ x ∉ Q^(i+1)

lemma lower (h : x ∈ Q^i) (hij : j ≤ i) : x ∈ Q^j := Ideal.pow_le_pow_right hij h

lemma prod (hx : x ∈ Q^i) (hy : y ∈ Q^j) : x*y ∈ Q^(i+j) := by
  rw [pow_add]
  exact Ideal.mul_mem_mul hx hy

lemma pw (hx : x ∈ Q^i) (k : ℕ) : x^k ∈ Q^(k*i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact prod ih hx

lemma minus_flip (h : x-y ∈ Q^i) : y-x ∈ Q^i := by simpa using (Q^i).neg_mem h

lemma vflip (h : V Q (x-y) i) : V Q (y-x) i :=
  ⟨minus_flip h.1,fun e => h.2 (minus_flip e)⟩

lemma high_trans (h : x-y ∈ Q^i) (h' : y-z ∈ Q^i) : x-z ∈ Q^i := by
  simpa only [sub_add_sub_cancel] using (Q^i).add_mem h h'

lemma high_mul (h : x-y ∈ Q^i) (h' : z-u ∈ Q^i) : x*z-y*u ∈ Q^i := by
  rw [show x*z-y*u = z*(x-y)+y*(z-u) by ring]
  exact (Q^i).add_mem ((Q^i).mul_mem_left _ h) ((Q^i).mul_mem_left _ h')

lemma high_pow (h : x-y ∈ Q^i) (j : ℕ) : x^j-y^j ∈ Q^i := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,pow_succ]; exact high_mul ih h

lemma vtransfer (h : V Q x i) (h' : y-x ∈ Q^(i+1)) : V Q y i := by
  simpa using exact_add_hi h h'

lemma vtransfer' (h : V Q x i) (h' : x-y ∈ Q^(i+1)) : V Q y i :=
  vtransfer h (minus_flip h')

lemma plus_two (hv : V Q (x-y) i) (h2 : (2:R) ∈ Q^j) (hij : i < j) : V Q (x+y) i := by
  apply vtransfer hv
  rw [show x+y-(x-y)=y*2 by ring]
  exact (Q^(i+1)).mul_mem_left _ (lower h2 hij)

lemma v_ge (h : V Q x i) (h' : x ∈ Q^j) : j ≤ i := by
  by_contra! hlt
  exact h.2 (lower h' hlt)

variable [IsDedekindDomain R] [Q.IsMaximal]

lemma div_high (h0 : Q ≠ ⊥) (hx : V Q x i) (h : x*y ∈ Q^(i+j)) : y ∈ Q^j := by
  by_cases hy : y = 0
  · simp [hy]
  have hv := exact_ord Q hy
  exact lower hv.1 (Nat.le_of_add_le_add_left (v_ge (exact_mul hx hv h0) h))

lemma vsquare (h0 : Q ≠ ⊥) (h : V Q (x-y) i) (h2 : (2:R) ∈ Q^j) (hij : i < j) :
    V Q (x^2-y^2) (2*i) := by
  rw [sq_sub_sq, two_mul]
  exact exact_mul (plus_two h h2 hij) h h0

lemma high_half (h0 : Q ≠ ⊥) (hu : x-y ≠ 0) (h : x^2-y^2 ∈ Q^(i+1))
    (h2 : (2:R) ∈ Q^i) (hi : 0 < i) :
    i < 2 * multiplicity Q (Ideal.span {x-y}) := by
  by_contra! hle
  have hx := exact_ord Q hu
  have hc := vsquare h0 hx h2 (by omega)
  exact (Nat.not_lt_of_ge hle) (v_ge hc h)

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma high_square (h : x-y ∈ Q^i) (h2 : (2:R) ∈ Q^j) (hij : j ≤ i) :
    x^2-y^2 ∈ Q^(j+i) := by
  rw [sq_sub_sq]
  have h' : x+y ∈ Q^j := by
    rw [show x+y = (x-y)+y*2 by ring]
    exact (Q^j).add_mem (lower h hij) ((Q^j).mul_mem_left _ h2)
  exact prod h' h

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma high_sqpow (h : x-y ∈ Q^i) (h2 : (2:R) ∈ Q^j) (hij : j ≤ i) (l : ℕ) :
    x^(2^l)-y^(2^l) ∈ Q^(l*j+i) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    rw [pow_succ,pow_mul,pow_mul,Nat.succ_mul,show l*j+j+i=j+(l*j+i) by omega]
    exact high_square ih h2 (by omega)

lemma undo_square (h0 : Q ≠ ⊥) (h : x-y ∈ Q^(j+1)) (h2 : V Q (2:R) j)
    (hy : y ∉ Q) (hh : x^2-y^2 ∈ Q^(j+i)) : x-y ∈ Q^i := by
  have hv := exact_mul (unit hy) h2 h0
  rw [zero_add] at hv
  have hp : V Q (x+y) j := by apply vtransfer hv; rwa [show x+y-y*2 = x-y by ring]
  rw [sq_sub_sq] at hh
  exact div_high h0 hp hh

lemma undo_sqpow (h0 : Q ≠ ⊥) (h : x-y ∈ Q^(j+1)) (h2 : V Q (2:R) j)
    (hy : y ∉ Q) (l : ℕ) (hh : x^(2^l)-y^(2^l) ∈ Q^(l*j+i)) : x-y ∈ Q^i := by
  induction l with
  | zero => simpa using hh
  | succ l ih =>
    rw [pow_succ,pow_mul,pow_mul,Nat.succ_mul,show l*j+j+i=j+(l*j+i) by omega] at hh
    exact ih (undo_square h0 (high_pow h _) h2
      (fun he => hy (‹Q.IsMaximal›.isPrime.mem_of_pow_mem _ he)) hh)
end Valuation

end SunMersenne

/- A square with an odd leading defect cannot descend. The obstruction
   survives multiplication by any number of approximately square factors. -/
namespace SunMersenne
open SunNewton Finset
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {B : Type} [Group B] [MulSemiringAction B R] {d E t s : ℕ} {u v c a : R}

lemma odd_gap (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E) (hd : 0 < d) (he : d < E)
    (hc : V Q c t) (hδ : d ∣ t) (h : V Q (u^2-c^2) (2*t+d))
    (hf : ∀ i, V Q (u-c) i → d ∣ i) : False := by
  have hn : u-c ≠ 0 := by
    intro hn
    rw [sq_sub_sq,hn,mul_zero] at h
    exact exact_nz h rfl
  have hsub := exact_ord Q hn
  let i := multiplicity Q (Ideal.span {u-c})
  change V Q (u-c) i at hsub
  have hh := exact_mul h2 hc h0
  rw [sq_sub_sq] at h
  by_cases hi : E+t ≤ i
  · have hplus : u+c ∈ Q^(E+t) := by
      rw [show u+c=u-c+2*c by ring]
      exact (Q^(E+t)).add_mem (lower hsub.1 hi) hh.1
    have := v_ge h (prod hplus hsub.1)
    omega
  have hplus : V Q (u+c) i := by
    apply vtransfer hsub
    rw [show u+c-(u-c)=2*c by ring]
    exact lower hh.1 (by omega)
  have heq := exact_unique h (exact_mul hplus hsub h0)
  obtain ⟨j,hj⟩ := hf i hsub
  obtain ⟨k,hk⟩ := hδ
  have heq' : d*(2*k+1) = d*(2*j) := by
    rw [hk,hj] at heq
    rw [show d*(2*k+1) = 2*(d*k)+d by ring, show d*(2*j) = d*j+d*j by ring]
    exact heq
  have := Nat.eq_of_mul_eq_mul_left hd heq'
  omega

lemma extend_gap (h0 : Q ≠ ⊥) (hd : 0 < d)
    (hc : V Q c t) (h : V Q (u^2-c^2) (2*t+d))
    (ha : V Q a s) (hv : v^2-a^2 ∈ Q^(2*s+d+1)) :
    V Q ((u*v)^2-(c*a)^2) (2*(t+s)+d) := by
  have hu : V Q (u^2) (2*t) :=
    vtransfer (exact_pow hc h0 2) (lower h.1 (by omega))
  have hg := exact_mul h (exact_pow ha h0 2) h0
  rw [show 2*t+d+2*s=2*(t+s)+d by omega] at hg
  rw [show (u*v)^2-(c*a)^2=(u^2-c^2)*a^2+u^2*(v^2-a^2) by ring]
  exact exact_add_hi hg (lower (prod hu.1 hv) (by omega))

def SignCharacter (B : Type) [Group B] [MulSemiringAction B R] (u : R) :=
  ∀ σ : B, σ • u = u ∨ σ • u = -u

omit [IsDedekindDomain R] in
lemma sign_mul (hu : SignCharacter B u) (hv : SignCharacter B v) :
    SignCharacter B (u*v) := by
  intro σ
  rw [smul_mul']
  rcases hu σ with h|h <;> rcases hv σ with h'|h' <;> simp [h,h']

def FixedBy (B : Type) [Group B] [MulSemiringAction B R] (u : R) :=
  ∀ σ : B, σ • u = u

omit [IsDedekindDomain R] in
lemma fixed_mul (hu : FixedBy B u) (hv : FixedBy B v) :
    FixedBy B (u*v) := by
  intro σ;rw [smul_mul',hu σ,hv σ]

lemma separates {A : Type} (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hd : 0 < d) (he : d < E)
    (hf : ∀ (z : R) (i : ℕ), FixedBy B z → V Q z i → d ∣ i)
    (w : A → R) (S : Finset A)
    (hw : ∀ i ∈ S, SignCharacter B (w i))
    (happ : ∀ i ∈ S, ∃ (r : R) (j : ℕ),
      FixedBy B r ∧ V Q r j ∧ (w i)^2-r^2 ∈ Q^(2*j+d+1))
    (hc : V Q c t) (hcf : FixedBy B c)
    (h : V Q (u^2-c^2) (2*t+d)) (hu : SignCharacter B u) :
    ∃ σ : B, σ • u ≠ u ∧ ∀ i ∈ S, σ • w i = w i := by
  induction S using Finset.induction_on generalizing t u c with
  | empty =>
    by_contra! hfix
    apply odd_gap h0 h2 hd he hc (hf c t hcf hc) h
    intro i hi
    apply hf _ _ _ hi
    intro σ
    rw [smul_sub,hcf σ]
    have hu' : σ • u = u := by
      by_contra ne
      simpa using hfix σ ne
    rw [hu']
  | @insert i S hi ih =>
    have hw' := hw i (mem_insert_self i _)
    obtain ⟨a,s,ha,hav,ha'⟩ := happ i (mem_insert_self i _)
    have hw0 (j) (hj : j ∈ S) := hw j (mem_insert_of_mem hj)
    have hp0 (j) (hj : j ∈ S) := happ j (mem_insert_of_mem hj)
    obtain ⟨σ,hs,hs'⟩ := ih hw0 hp0 hc hcf h hu
    by_cases hsi : σ • w i = w i
    · exact ⟨σ,hs,by rw [forall_mem_insert];exact ⟨hsi,hs'⟩⟩
    obtain ⟨τ,ht,ht'⟩ := ih hw0 hp0 (exact_mul hc hav h0) (fixed_mul hcf ha)
      (extend_gap h0 hd hc h hav ha') (sign_mul hu hw')
    by_cases hti : τ • w i = w i
    · refine ⟨τ,fun e => ht (by rw [smul_mul',e,hti]),?_⟩
      rw [forall_mem_insert];exact ⟨hti,ht'⟩
    have htu : τ • u = u := (hu τ).resolve_right (fun e => ht
      (by rw [smul_mul',e,(hw' τ).resolve_left hti,neg_mul_neg]))
    refine ⟨σ*τ,by rw [mul_smul,htu];exact hs,?_⟩
    rw [forall_mem_insert]
    constructor
    · rw [mul_smul,(hw' τ).resolve_left hti,smul_neg,(hw' σ).resolve_left hsi,neg_neg]
    intro j hj
    rw [mul_smul,ht' j hj,hs' j hj]

end SunMersenne

/- A substitute for adjoining all 2-power roots of unity. Powers of a
   largest-layer root already give representatives to the precision needed. -/
namespace SunMersenne
open SunNewton

section
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {x y u θ : R} {E w t j l : ℕ}

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma high_one (h : x-1 ∈ Q^j) (l : ℕ) : x^l-1 ∈ Q^j := by
  simpa only [one_pow] using high_pow h l

omit [IsDedekindDomain R] in
lemma power_positive (h2 : (2:R) ∈ Q) (l : ℕ) (h : x^(2^l)-1 ∈ Q) :
    x-1 ∈ Q := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    apply ih
    rw [pow_succ,pow_mul,show (x^(2^l))^2-1=(x^(2^l)+1)*(x^(2^l)-1) by ring] at h
    rcases ‹Q.IsMaximal›.isPrime.mem_or_mem h with hh|hh
    · convert Q.sub_mem hh h2 using 1
      ring
    exact hh

lemma first_powers (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hx : V Q (x-1) w) (hw : 0 < w) (l : ℕ) (hl : 2^l*w ≤ E) :
    V Q (x^(2^l)-1) (2^l*w) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    have hpos : 0 < 2^l*w := by positivity
    rw [pow_succ,Nat.mul_right_comm] at hl
    have hh := vsquare h0 (ih (by omega)) h2.1 (by omega)
    rw [pow_succ,pow_mul,Nat.mul_right_comm,Nat.mul_comm (2^l*w)]
    simpa using hh

lemma split_sign (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (h : x^2-1 ∈ Q^(E+j)) :
    x-1 ∈ Q^j ∨ x+1 ∈ Q^j := by
  rw [show x^2-1=(x+1)*(x-1) by ring] at h
  by_cases hx : x-1 ∈ Q^(E+1)
  · have hv : V Q (x+1) E := by
      apply vtransfer h2
      rwa [show x+1-2=x-1 by ring]
    exact Or.inl (div_high h0 hv h)
  have hn : x-1 ≠ 0 := by intro e; exact hx (by rw [e];simp)
  have hv := exact_ord Q hn
  have ht : multiplicity Q (Ideal.span {x-1}) ≤ E := by
    by_contra! hlt;exact hx (lower hv.1 hlt)
  rw [mul_comm] at h
  exact Or.inr (div_high h0 hv (lower h (Nat.add_le_add_right ht _)))

lemma descend (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (l : ℕ) (hu : u^(2^(l+1))-1 ∈ Q^((l+1)*E+1))
    (hx : x^(2^l)+1 ∈ Q^(l*E+1)) :
    ∃ b < 2^l, (u*x^b)^2-1 ∈ Q^(E+1) := by
  induction l generalizing u x with
  | zero =>
    exact ⟨0,by simp,by simpa using hu⟩
  | succ l ih =>
    have hh : (x^2)^(2^l)+1 ∈ Q^(l*E+1) := by
      rw [←pow_mul,Nat.mul_comm 2,←pow_succ]
      exact lower hx (by rw [Nat.succ_mul];omega)
    rw [pow_succ _ (l+1),pow_mul,
        show (l+1+1)*E+1=E+((l+1)*E+1) by rw [Nat.succ_mul];omega] at hu
    rcases split_sign h0 h2 hu with h|h
    · obtain ⟨b,hb,hb'⟩ := ih h hh
      refine ⟨2*b,by rw [pow_succ];omega,?_⟩
      rwa [pow_mul]
    · have h' : (u*x)^(2^(l+1))-1 ∈ Q^((l+1)*E+1) := by
        rw [mul_pow]
        have h1 : u^(2^(l+1))-(-1) ∈ Q^((l+1)*E+1) := by simpa using h
        have h2' : x^(2^(l+1))-(-1) ∈ Q^((l+1)*E+1) := by simpa using hx
        simpa using high_mul h1 h2'
      obtain ⟨b,hb,hb'⟩ := ih h' hh
      refine ⟨2*b+1,by rw [pow_succ];omega,?_⟩
      rwa [show u*x^(2*b+1)=u*x*(x^2)^b by rw [pow_succ,pow_mul];ring]

lemma first_approx (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E) (hx0 : x ∉ Q)
    (hw : 0 < w) (hl : 2^l*w = E) (hx : V Q (x-1) w)
    (hpow : x^(2^(l+1))-1 ∈ Q^((l+1)*E+w))
    (ht : 0 < t) (ht' : 2*t ≤ E) (hy : V Q (y-1) t)
    (hyp : y^(2^(l+1))-1 ∈ Q^((l+1)*E+t))
    (hθ : x^2-θ ∈ Q^(E+w)) :
    ∃ j, 0 < j ∧ j < 2^l ∧ y^2-θ^j ∈ Q^(E+1) := by
  have hxp := first_powers h0 h2 hx hw l hl.le
  rw [hl] at hxp
  rw [pow_succ,pow_mul,show (x^(2^l))^2-1=(x^(2^l)-1)*(x^(2^l)+1) by ring] at hpow
  have hplus : x^(2^l)+1 ∈ Q^(l*E+1) :=
    div_high h0 hxp (lower hpow (by rw [Nat.succ_mul];omega))
  obtain ⟨b,hb,h⟩ := descend h0 h2 l (lower hyp (by omega)) hplus
  let j := 2^l-b
  have hj : 0 < j := by unfold j;omega
  have hj' : b+j=2^l := by unfold j;omega
  have h1 : (x^2)^b*(y^2-(x^2)^j) ∈ Q^(E+1) := by
    rw [mul_sub,←pow_add,hj',show (x^2)^b*y^2=(y*x^b)^2 by rw [←pow_mul,mul_pow,←pow_mul,Nat.mul_comm,mul_comm],
      ←pow_mul,Nat.mul_comm 2, pow_mul]
    apply high_trans h
    apply minus_flip
    rw [show (x^(2^l))^2-1=(x^(2^l)-1)*(x^(2^l)+1) by ring]
    exact lower hpow (by rw [Nat.succ_mul];omega)
  have hunit := exact_pow (unit hx0) h0 2
  have hu := exact_pow hunit h0 b
  rw [Nat.mul_zero] at hu
  have h2' := div_high h0 hu (y:=y^2-(x^2)^j) (j:=E+1) (by rwa [Nat.zero_add])
  have h3 := high_trans h2' (high_pow (lower hθ (by omega : E+1 ≤ E+w)) j)
  refine ⟨j,hj,?_,h3⟩
  by_contra! hn
  have he : j=2^l := by omega
  have h4 : θ^j-1 ∈ Q^(E+1) := by
    apply high_trans (minus_flip (high_pow (lower hθ (by omega : E+1 ≤ E+w)) j))
    rw [he,←pow_mul,Nat.mul_comm 2,pow_mul,show (x^(2^l))^2-1=(x^(2^l)-1)*(x^(2^l)+1) by ring]
    exact lower hpow (by rw [Nat.succ_mul];omega)
  have hh : V Q (y^2-1) (2*t) := by
    simpa using vsquare h0 hy h2.1 (by omega)
  exact hh.2 (lower (high_trans h3 h4) (by omega))
end
end SunMersenne

/- Repeated difference of squares determines the discriminant of a pair
   to one more order than is needed to tell the two odd classes apart. -/
namespace SunMersenne
open SunNewton

section
variable {R : Type} [CommRing R] {Q : Ideal R} {x y θ : R} {E w t j l : ℕ}

lemma divided_power (h2 : (2:R) ∈ Q^E) (h : y-x ∈ Q^(2*E+w)) (l : ℕ) :
    ∃ F : R, y^(2^l)-x^(2^l) = (y-x)*F ∧
      F - 2^l*x^(2^l-1) ∈ Q^((l+1)*E+w) := by
  induction l with
  | zero => exact ⟨1,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨F,hF,hF'⟩ := ih
    let a := y^(2^l)
    let b := x^(2^l)
    let C : R := 2^l*x^(2^l-1)
    have hab : a-b ∈ Q^(2*E+w) := high_pow h _
    have hp : a+b ∈ Q^E := by
      rw [show a+b=(a-b)+b*2 by ring]
      exact (Q^E).add_mem (lower hab (by omega)) ((Q^E).mul_mem_left _ h2)
    have hc : C ∈ Q^(l*E) := (Q^(l*E)).mul_mem_right _ (pw h2 l)
    refine ⟨F*(a+b),?_,?_⟩
    · rw [pow_succ,pow_mul,pow_mul]
      change a^2-b^2=(y-x)*(F*(a+b))
      rw [show a^2-b^2=(a-b)*(a+b) by ring,←mul_assoc]
      exact congrArg (·*(a+b)) hF
    have hc' : (2:R)^(l+1)*x^(2^(l+1)-1)=C*(2*b) := by
      have ht : 2^(l+1)-1=2^l-1+2^l := by
        have hp : 0 < (2:ℕ)^l := by positivity
        rw [pow_succ];omega
      rw [ht,pow_add,pow_succ]
      unfold C b;ring
    rw [hc',show F*(a+b)-C*(2*b)=(F-C)*(a+b)+C*(a-b) by ring]
    apply Ideal.add_mem
    · exact lower (prod hF' hp) (by rw [Nat.succ_mul (l+1)];omega)
    exact lower (prod hc hab) (by rw [Nat.succ_mul (l+1),Nat.succ_mul];omega)

variable [IsDedekindDomain R] [Q.IsMaximal]

lemma pair_sum (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hl : 1 ≤ l) (hz : V Q (y-x) (E+w))
    (hr : y^(2^(l+1))-x^(2^(l+1))=(y-x)*2^(l+1))
    (hx : x^(2^(l+1))-1 ∈ Q^((l+1)*E+w)) :
    y+x-2*x^2 ∈ Q^(2*E+w) := by
  have hp : y+x ∈ Q^E := by
    rw [show y+x=(y-x)+x*2 by ring]
    exact (Q^E).add_mem (lower hz.1 (by omega)) ((Q^E).mul_mem_left _ h2.1)
  have he : y^2-x^2 ∈ Q^(2*E+w) := by
    rw [sq_sub_sq,show 2*E+w=E+(E+w) by omega]
    exact prod hp hz.1
  obtain ⟨F,hF,hF'⟩ := divided_power h2.1 he l
  have hmul : (y+x)*F=(2:R)^(l+1) := by
    apply mul_left_cancel₀ (exact_nz hz)
    rw [← mul_assoc,show (y-x)*(y+x)=y^2-x^2 by ring,←hF,←pow_mul,←pow_mul,
        Nat.mul_comm 2 (2^l),←pow_succ]
    exact hr
  have hq : (y+x)*(x^2)^(2^l-1)-2 ∈ Q^(2*E+w) := by
    apply div_high h0 (exact_pow h2 h0 l)
    have hc : (2:R)^l*((y+x)*(x^2)^(2^l-1)-2) =
        -(y+x)*(F-2^l*(x^2)^(2^l-1)) := by
      linear_combination hmul
    rw [hc]
    exact lower (prod ((Q^E).neg_mem hp) hF') (by rw [Nat.succ_mul l];omega)
  have hq' := (Q^(2*E+w)).mul_mem_left (x^2) hq
  have hpx : x^2*((x^2)^(2^l-1)) = x^(2^(l+1)) := by
    rw [←pow_succ',Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ (2:ℕ)^l),
        ←pow_mul,Nat.mul_comm 2 (2^l),←pow_succ]
  rw [show y+x-2*x^2=x^2*((y+x)*(x^2)^(2^l-1)-2) -
      (y+x)*(x^(2^(l+1))-1) by rw [← hpx];ring]
  exact (Q^(2*E+w)).sub_mem hq' ((Q^(2*E+w)).mul_mem_left _
    (lower hx (Nat.add_le_add_right (Nat.mul_le_mul_right E (by omega)) _)))

lemma pair_square (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hl : 1 ≤ l) (hz : V Q (y-x) (E+w))
    (hr : y^(2^(l+1))-x^(2^(l+1))=(y-x)*2^(l+1))
    (hx : x^(2^(l+1))-1 ∈ Q^((l+1)*E+w))
    (hθ : x^2-θ ∈ Q^(E+w)) :
    (y-x)^2-4*θ*(θ-1) ∈ Q^(3*E+w) := by
  have hs := pair_sum h0 h2 hl hz hr hx
  have hq : (y+x)^2-(2*θ)^2 ∈ Q^(E+(2*E+w)) := by
    apply high_square _ h2.1 (by omega)
    rw [show y+x-2*θ=(y+x-2*x^2)+2*(x^2-θ) by ring]
    exact (Q^(2*E+w)).add_mem hs (lower (prod h2.1 hθ) (by omega))
  have hxy : y*x-θ ∈ Q^(E+w) := by
    rw [show y*x-θ=x*(y-x)+(x^2-θ) by ring]
    exact (Q^(E+w)).add_mem ((Q^(E+w)).mul_mem_left _ hz.1) hθ
  rw [show (y-x)^2-4*θ*(θ-1)=((y+x)^2-(2*θ)^2)-2^2*(y*x-θ) by ring]
  exact (Q^(3*E+w)).sub_mem (lower hq (by omega)) (lower (prod (pw h2.1 2) hxy) (by omega))

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma theta_power (h2 : V Q (2:R) E)
    (hθ : x^2-θ ∈ Q^(E+w)) (hx : x^(2^(l+1))-1 ∈ Q^((l+1)*E+w)) :
    θ^(2^l)-1 ∈ Q^((l+1)*E+w) := by
  apply high_trans _ hx
  rw [pow_succ,Nat.mul_comm (2^l),pow_mul]
  exact lower (high_sqpow (minus_flip hθ) h2.1 (by omega) l) (by rw [Nat.succ_mul l];omega)

lemma level_odd (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E) (hw : 0 < w) (hw' : 2*w < E)
    (hθ : V Q (θ-1) (2*w)) (hj : Odd j) : V Q (θ^j-1) (2*w) := by
  obtain ⟨k,rfl⟩ := hj
  have hh : V Q (θ^2-1) (2*(2*w)) := by simpa using vsquare h0 hθ h2.1 hw'
  apply vtransfer hθ
  rw [pow_succ θ (2*k),pow_mul θ 2 k,show (θ^2)^k*θ-1-(θ-1)=θ*((θ^2)^k-1) by ring]
  exact (Q^(2*w+1)).mul_mem_left _ (lower (high_one hh.1 k) (by omega))

lemma sharpen (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hw : 0 < w) (hw' : 2*w < E) (ht' : 2*t ≤ E)
    (hθ : V Q (θ-1) (2*w)) (hθ0 : θ ∉ Q)
    (hθe : θ^(2^l)-1 ∈ Q^((l+1)*E+w))
    (hy : V Q (y-1) t) (hyp : y^(2^(l+1))-1 ∈ Q^((l+1)*E+t))
    (h : y^2-θ^j ∈ Q^(E+1)) :
    y^2-θ^j ∈ Q^(E+t) ∧ V Q (θ^j-1) (2*t) := by
  have h2t : V Q (y^2-1) (2*t) := by simpa using vsquare h0 hy h2.1 (by omega)
  have hv : V Q (θ^j-1) (2*t) := by
    apply vtransfer' h2t
    rw [sub_sub_sub_cancel_right]
    exact lower h (by omega)
  refine ⟨?_,hv⟩
  apply undo_sqpow h0 h h2 (fun he => hθ0 (‹Q.IsMaximal›.isPrime.mem_of_pow_mem _ he)) l
  rw [pow_succ 2 l,Nat.mul_comm (2^l) 2,pow_mul y 2 _,Nat.succ_mul l] at hyp
  apply high_trans (lower hyp (by omega))
  apply minus_flip
  rw [←pow_mul,Nat.mul_comm j,pow_mul]
  rcases Nat.even_or_odd j with ⟨q,rfl⟩|hj
  · rw [←two_mul,pow_mul]
    have h' := high_square hθe h2.1 (by rw [Nat.succ_mul l];omega)
    rw [one_pow] at h'
    exact lower (high_one h' q) (by rw [Nat.succ_mul l];omega)
  have he := exact_unique hv (level_odd h0 h2 hw hw' hθ hj)
  exact lower (high_one hθe j) (by rw [Nat.succ_mul l];omega)

end
end SunMersenne

/- Compare squareclasses. Among the odd labels there are exactly two
   relevant residue classes. Their product has odd leading defect. -/
namespace SunMersenne
open SunNewton

section
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {B : Type} [Group B] [MulSemiringAction B R]
    {θ u v : R} {E w t j r : ℕ}

omit [IsDedekindDomain R] in
lemma fixed_two : FixedBy B (2:R) := by
  intro σ
  rw [←one_add_one_eq_two,smul_add,smul_one]

omit [IsDedekindDomain R] in
lemma fixed_sq (h : SignCharacter B u) : FixedBy B (u^2) := by
  intro σ
  rw [smul_pow']
  rcases h σ with e|e <;> simp [e]

lemma undo_level (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (ht : 2*t ≤ E) (he : 0 < E) (h : V Q (u^2-1) (2*t)) :
    V Q (u-1) t := by
  have hn : u-1 ∉ Q^E := by
    intro hn
    have hh := high_square hn h2.1 le_rfl
    rw [one_pow] at hh
    have := v_ge h hh
    omega
  have hv := exact_ord Q (show u-1 ≠ 0 from fun e => hn (by rw [e];simp))
  have hi := lt_of_not_ge (fun e => hn (lower hv.1 e))
  have h' := vsquare h0 hv h2.1 hi
  rw [one_pow] at h'
  have := exact_unique h h'
  rwa [show t = multiplicity Q (Ideal.span {u-1}) by omega]

lemma even_approx (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hw : 0 < w) (he : 8*(2*w) ≤ E) (hθ : θ ∉ Q) (hθf : FixedBy B θ)
    (ht : 2*t ≤ E) (hv : V Q (θ^j-1) (2*t)) (hj : Even j)
    (hu : u^2-4*θ^j*(θ^j-1) ∈ Q^(3*E+t)) :
    ∃ (c : R) (i : ℕ), FixedBy B c ∧ V Q c i ∧ u^2-c^2 ∈ Q^(2*i+2*w+1) := by
  obtain ⟨k,rfl⟩ := hj
  rw [←two_mul,Nat.mul_comm 2 k,pow_mul] at hv hu
  let a := θ^k
  have ha : V Q (a-1) t := undo_level h0 h2 ht (by omega) hv
  have ha' : V Q a 0 := unit (fun e => hθ (‹Q.IsMaximal›.isPrime.mem_of_pow_mem _ e))
  have haf : FixedBy B a := by intro σ;unfold a;rw [smul_pow',hθf σ]
  refine ⟨2*a*(a-1),E+t,?_,?_,?_⟩
  · intro σ
    rw [smul_mul',smul_mul',smul_sub,smul_one,fixed_two σ,haf σ]
  · simpa only [add_zero] using exact_mul (exact_mul h2 ha' h0) ha h0
  apply high_trans (lower hu (by omega))
  change 4*a^2*(a^2-1)-(2*a*(a-1))^2 ∈ _
  rw [show 4*a^2*(a^2-1)-(2*a*(a-1))^2=a^2*(2^3*(a-1)) by ring]
  exact Ideal.mul_mem_left _ _ (lower (prod (pw h2.1 3) ha.1) (by omega))

lemma same_residue (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hw : 0 < w) (he : 8*(2*w) ≤ E) (hθ : V Q (θ-1) (2*w)) (hj : j%4=r) :
    θ^j-θ^r ∈ Q^(4*(2*w)) := by
  have hv := first_powers h0 h2 hθ (by omega) 2 (by norm_num;omega)
  norm_num only [show (2:ℕ)^2=4 by decide] at hv
  rw [show j=r+4*(j/4) by omega,pow_add,pow_mul θ 4 _]
  rw [show θ^r*(θ^4)^(j/4)-θ^r=θ^r*((θ^4)^(j/4)-1) by ring]
  exact Ideal.mul_mem_left _ _ (high_one hv.1 _)

lemma odd_approx (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hw : 0 < w) (he : 8*(2*w) ≤ E) (hθ : V Q (θ-1) (2*w)) (hj : j%4=r)
    (hu : u^2-4*θ^j*(θ^j-1) ∈ Q^(3*E+w))
    (hv : v^2-4*θ^r*(θ^r-1) ∈ Q^(3*E+w)) (hv' : V Q v (E+w))
    (hs : SignCharacter B v) :
    ∃ (c : R) (i : ℕ), FixedBy B c ∧ V Q c i ∧ (u*v)^2-c^2 ∈ Q^(2*i+2*w+1) := by
  have hh : u^2-v^2 ∈ Q^(2*E+4*w+1) := by
    apply high_trans (lower hu (by omega))
    refine high_trans ?_ (minus_flip (lower hv (by omega)))
    have hd := same_residue h0 h2 hw he hθ hj
    rw [show 4*θ^j*(θ^j-1)-4*θ^r*(θ^r-1)=(θ^j+θ^r-1)*(2^2*(θ^j-θ^r)) by ring]
    exact Ideal.mul_mem_left _ _ (lower (prod (pw h2.1 2) hd) (by omega))
  have hq := exact_pow hv' h0 2
  refine ⟨v^2,_,fixed_sq hs,hq,?_⟩
  rw [show (u*v)^2-(v^2)^2=(u^2-v^2)*v^2 by ring]
  exact lower (prod hh hq.1) (by omega)

lemma obstruction (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hw : 0 < w) (he : 8*(2*w) ≤ E) (hθ : V Q (θ-1) (2*w))
    (hθ0 : θ ∉ Q) (hθf : FixedBy B θ)
    (hu : u^2-4*θ*(θ-1) ∈ Q^(3*E+w))
    (hv : v^2-4*θ^3*(θ^3-1) ∈ Q^(3*E+w)) (hv' : V Q v (E+w)) :
    ∃ (C : R) (i : ℕ), FixedBy B C ∧ V Q C i ∧ V Q ((u*v)^2-C^2) (2*i+2*w) := by
  let C := (2:R)^2*θ^2*(θ-1)
  have hc : V Q C (2*E+2*w) := by
    simpa only [Nat.mul_zero,add_zero] using
      exact_mul (exact_mul (exact_pow h2 h0 2) (exact_pow (unit hθ0) h0 2) h0) hθ h0
  refine ⟨C,_,?_,hc,?_⟩
  · intro σ;unfold C
    rw [smul_mul',smul_mul',smul_pow',smul_pow',smul_sub,smul_one,fixed_two σ,hθf σ]
  have hmain := exact_mul (exact_pow hc h0 2)
    (exact_mul (unit hθ0) (plus_two hθ h2.1 (by omega)) h0) h0
  rw [zero_add] at hmain
  apply vtransfer hmain
  have ha : (4:R)*θ*(θ-1) ∈ Q^(2*E+2*w) := by
    rw [show (4:R)*θ*(θ-1)=θ*(2^2*(θ-1)) by ring]
    exact Ideal.mul_mem_left _ _ (prod (pw h2.1 2) hθ.1)
  rw [show (u*v)^2-C^2-C^2*(θ*(θ+1)) =
      (u^2-4*θ*(θ-1))*v^2+4*θ*(θ-1)*(v^2-4*θ^3*(θ^3-1)) by unfold C;ring]
  exact Ideal.add_mem _ (lower (prod hu (pw hv'.1 2)) (by omega))
    (lower (prod ha hv) (by omega))

end
end SunMersenne

namespace SunMersenne
open SunNewton

variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {B : Type} [Group B] [MulSemiringAction B R]
    {θ : R} {E w : ℕ}

lemma sparse_sign (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hw : 0 < w) (he : 8*(2*w) ≤ E) (hθ : V Q (θ-1) (2*w))
    (hθ0 : θ ∉ Q) (hθf : FixedBy B θ)
    (hf : ∀ (u : R) (i : ℕ), FixedBy B u → V Q u i → 2*w ∣ i)
    (S : Finset ℕ) (h1 : 1 ∈ S) (h3 : 3 ∈ S) (z : ℕ → R)
    (hs : ∀ j ∈ S, SignCharacter B (z j))
    (hz : ∀ j ∈ S, ∃ t, 2*t ≤ E ∧ V Q (θ^j-1) (2*t) ∧ V Q (z j) (E+t) ∧
      (z j)^2-4*θ^j*(θ^j-1) ∈ Q^(3*E+t)) :
    ∃ (σ : B) (r : ℕ), (r=1 ∨ r=3) ∧ σ • z r ≠ z r ∧
      ∀ j ∈ S, j%4 ≠ r → σ • z j = z j := by
  have ho (j) (hj : j ∈ S) (hj' : Odd j) :
      V Q (z j) (E+w) ∧ (z j)^2-4*θ^j*(θ^j-1) ∈ Q^(3*E+w) := by
    obtain ⟨t,_,hv,hv',hu⟩ := hz j hj
    have := exact_unique hv (level_odd h0 h2 hw (by omega) hθ hj')
    rwa [show w=t by omega, and_iff_right hv']
  have hr (j : ℕ) (hj : j%2 ≠ 0) : j%4 ∈ S := by
    rcases (show j%4 = 1 ∨ j%4 = 3 by omega) with e|e
    · rwa [e]
    rwa [e]
  let test := fun j : ℕ => if j%2=0 then z j else z j*z (j%4)
  have hc (j) (hj : j ∈ S) : SignCharacter B (test j) := by
    unfold test
    split
    · exact hs j hj
    next h => exact sign_mul (hs j hj) (hs _ (hr j h))
  have happ (j) (hj : j ∈ S) : ∃ (a : R) (i : ℕ), FixedBy B a ∧ V Q a i ∧
      test j ^ 2 - a^2 ∈ Q^(2*i+2*w+1) := by
    unfold test
    split
    next h =>
      obtain ⟨t,ht,hv,_,hu⟩ := hz j hj
      exact even_approx h0 h2 hw he hθ0 hθf ht hv (Nat.even_iff.mpr h) hu
    next h =>
      have h' := hr j h
      have hh := ho _ h' (Nat.odd_iff.mpr (by omega))
      exact odd_approx h0 h2 hw he hθ rfl (ho j hj (Nat.odd_iff.mpr (by omega))).2
        hh.2 hh.1 (hs _ h')
  have hz1 := ho 1 h1 (by decide)
  have hz3 := ho 3 h3 (by decide)
  rw [pow_one] at hz1
  obtain ⟨C,i,hCf,hC,h⟩ := obstruction h0 h2 hw he hθ hθ0 hθf hz1.2 hz3.2 hz3.1
  obtain ⟨σ,hσ,hσ'⟩ := separates h0 h2 (by omega) (by omega) hf test S hc happ hC hCf h
    (sign_mul (hs 1 h1) (hs 3 h3))
  obtain ⟨r,hr',hrσ,hr''⟩ : ∃ r : ℕ, (r=1 ∨ r=3) ∧ σ • z r ≠ z r ∧
      ∀ j : ℕ, (j=1 ∨ j=3) → j ≠ r → σ • z j = z j := by
    by_cases hσ1 : σ • z 1 = z 1
    · refine ⟨3,Or.inr rfl,fun e => hσ (by rw [smul_mul',hσ1,e]),?_⟩
      intro j hj hj';rw [hj.resolve_right hj',hσ1]
    refine ⟨1,Or.inl rfl,hσ1,?_⟩
    intro j hj hj'
    rw [hj.resolve_left hj']
    exact (hs 3 h3 σ).resolve_right (fun e => hσ
      (by rw [smul_mul',(hs 1 h1 σ).resolve_left hσ1,e,neg_mul_neg]))
  refine ⟨σ,r,hr',hrσ,?_⟩
  intro j hj hj'
  have hu := hσ' j hj
  unfold test at hu
  by_cases h : j%2 = 0
  · rwa [if_pos h] at hu
  rw [if_neg h,smul_mul',hr'' _ (by omega) hj'] at hu
  have hv := ho _ (hr j h) (Nat.odd_iff.mpr (by omega))
  exact mul_right_cancel₀ (exact_nz hv.1) hu

end SunMersenne

/- Label the pairs. A cover by the right number of sets of size at most
   two is automatically a cover by pairs; uniqueness is not needed. -/
namespace SunMersenne
open SunNewton Finset
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {m : ℕ}
    {B : Type} [Group B] [MulAction B A]
    {R : Type} [CommRing R] [MulSemiringAction B R]

lemma fibers_full (hc : Fintype.card A + 2 = 4*m) (T : ℕ → Finset A)
    (hcover : ∀ i, ∃ j ∈ Ico 1 (2*m), i ∈ T j) (ht : ∀ j, (T j).card ≤ 2) :
    ∀ j ∈ Ico 1 (2*m), (T j).card = 2 := by
  let S := Ico 1 (2*m)
  have heq : S.biUnion T = univ := eq_univ_of_forall (fun i => mem_biUnion.mpr (hcover i))
  have hs : Fintype.card A ≤ ∑ j ∈ S, (T j).card := by
    simpa only [heq,card_univ] using (card_biUnion_le (s:=S) (t:=T))
  intro j hj
  by_contra hn
  have hh : ∑ j ∈ S, (T j).card < ∑ _j ∈ S, (2:ℕ) :=
    sum_lt_sum (fun k _ => ht k) ⟨j,hj,lt_of_le_of_ne (ht j) hn⟩
  rw [sum_const_nat (m:=2) (fun _ _ => rfl),show S=Ico 1 (2*m) from rfl,Nat.card_Ico] at hh
  unfold S at hs
  omega

lemma residue_count (hm : Even m) (r : ℕ) :
    ((Ico 1 (2*m)).filter (fun j => j%4=r)).card ≤ m/2 := by
  rw [← card_range (m/2)]
  apply card_le_card_of_injOn (fun j => j/4)
  · intro j hj
    obtain ⟨hj,_⟩ := mem_filter.mp hj
    have := (mem_Ico.mp hj).2
    rw [Nat.even_iff] at hm
    exact mem_range.mpr (show j/4 < m/2 by omega)
  intro j hj k hk he
  have := (mem_filter.mp hj).2
  have := (mem_filter.mp hk).2
  change j/4=k/4 at he
  omega

omit [Fintype A] in
lemma pair_action {i k : A} (hik : i ≠ k) (σ : B)
    (h : ∀ a ∈ ({i,k} : Finset A), σ • a ∈ ({i,k} : Finset A)) :
    (σ • i = i ∧ σ • k = k) ∨ (σ • i = k ∧ σ • k = i) := by
  have hne := (MulAction.injective σ).ne hik
  have hi := h i (by simp)
  have hk := h k (by simp)
  simp only [mem_insert,mem_singleton] at hi hk
  rcases hi with a|a <;> rcases hk with b|b <;> simp_all

lemma few_moved (hm : Even m) (hc : Fintype.card A + 2 = 4*m)
    (T : ℕ → Finset A) (hcover : ∀ i, ∃ j ∈ Ico 1 (2*m), i ∈ T j)
    (ht : ∀ j, (T j).card ≤ 2) (σ : B) (r : ℕ)
    (h : ∀ j ∈ Ico 1 (2*m), j%4 ≠ r → ∀ i ∈ T j, σ • i = i) :
    (univ.filter fun i : A => σ • i ≠ i).card ≤ m := by
  let F := (Ico 1 (2*m)).filter fun j => j%4=r
  have hs : (univ.filter fun i : A => σ • i ≠ i) ⊆ F.biUnion T := by
    intro i hi
    obtain ⟨j,hj,hi'⟩ := hcover i
    refine mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,?_⟩,hi'⟩
    exact by_contra (fun he => (mem_filter.mp hi).2 (h j hj he i hi'))
  have hsum : ∑ j ∈ F, (T j).card = F.card*2 :=
    sum_const_nat (fun j hj => fibers_full hc T hcover ht j (mem_filter.mp hj).1)
  have hle := (card_le_card hs).trans card_biUnion_le
  rw [hsum] at hle
  have hF : F.card ≤ m/2 := residue_count hm r
  omega

variable [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal] {E w : ℕ} {θ : R}

lemma pair_support (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hw : 0 < w) (he : 8*(2*w) ≤ E) (hθ : V Q (θ-1) (2*w))
    (hθ0 : θ ∉ Q) (hθf : FixedBy B θ)
    (hf : ∀ (u : R) (i : ℕ), FixedBy B u → V Q u i → 2*w ∣ i)
    (hm : Even m) (hc : Fintype.card A + 2 = 4*m) (hm8 : 8 ≤ m)
    (x : A → R) (hx : Function.Injective x) (hxe : ∀ (σ : B) i, x (σ • i) = σ • x i)
    (T : ℕ → Finset A) (hcover : ∀ i, ∃ j ∈ Ico 1 (2*m), i ∈ T j)
    (ht : ∀ j, (T j).card ≤ 2) (hT : ∀ (σ : B) j i, i ∈ T j → σ • i ∈ T j)
    (hv : ∀ j ∈ Ico 1 (2*m), ∀ i ∈ T j, ∀ k ∈ T j, i ≠ k →
        ∃ t, 2*t ≤ E ∧ V Q (θ^j-1) (2*t) ∧ V Q (x k-x i) (E+t) ∧
        (x k-x i)^2-4*θ^j*(θ^j-1) ∈ Q^(3*E+t)) :
    ∃ σ : B, (∃ i : A, σ • i ≠ i) ∧ (univ.filter fun i : A => σ • i ≠ i).card ≤ m := by
  let S := Ico 1 (2*m)
  have h1 : 1 ∈ S := mem_Ico.mpr (by omega)
  have h3 : 3 ∈ S := mem_Ico.mpr (by omega)
  have hn : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hp (j) (hj : j ∈ S) := card_eq_two.mp (fibers_full hc T hcover ht j hj)
  choose! a b hab heq using hp
  let z := fun j => x (b j)-x (a j)
  have hact (σ : B) (j) (hj : j ∈ S) :
      (σ • a j = a j ∧ σ • b j = b j) ∨ (σ • a j = b j ∧ σ • b j = a j) := by
    apply pair_action (hab j hj)
    rw [←heq j hj]
    exact hT σ j
  have hs (j) (hj : j ∈ S) : SignCharacter B (z j) := by
    intro σ;unfold z
    rw [smul_sub,←hxe,←hxe]
    rcases hact σ j hj with h|h
    · exact Or.inl (by rw [h.1,h.2])
    exact Or.inr (by rw [h.1,h.2,neg_sub])
  have hz (j) (hj : j ∈ S) := hv j hj (a j) (by rw [heq j hj];simp)
    (b j) (by rw [heq j hj];simp) (hab j hj)
  obtain ⟨σ,r,hr,hrσ,hr'⟩ := sparse_sign h0 h2 hw he hθ hθ0 hθf hf S h1 h3 z hs hz
  refine ⟨σ,?_,few_moved hm hc T hcover ht σ r ?_⟩
  · by_contra! h
    apply hrσ
    unfold z
    rw [smul_sub,←hxe,←hxe,h,h]
  intro j hj hj' i hi
  rcases hact σ j hj with h|h
  · rw [heq j hj,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact h.1
    exact h.2
  have he := hr' j hj hj'
  unfold z at he
  rw [smul_sub,←hxe,←hxe,h.1,h.2] at he
  exact False.elim ((mul_ne_zero (exact_nz h2) (sub_ne_zero.mpr (hx.ne (hab j hj))))
    (by linear_combination he))

end SunMersenne

namespace SunMersenne
open SunNewton Finset MulAction
open scoped Classical Pointwise

variable {A : Type} [Fintype A] [DecidableEq A] {m : ℕ}
    {B : Type} [Group B] [MulAction B A]
    {R : Type} [CommRing R] {Q : Ideal R} {E : ℕ} {x : A → R}

lemma orbit_pairs {i k : A} (hik : i ≠ k) (hk : k ∈ orbit B i)
    (hc : (orbit B i).ncard = 2*m)
    (hnear : ∀ a, ∃ T : Finset A, T.card = 2 ∧ ∀ b, x a^2-x b^2 ∈ Q^(E+1) → b ∈ T)
    (hclose : ∀ σ : B, x (σ • i)^2-x (σ • k)^2 ∈ Q^(E+1)) :
    (orbit B ({i,k} : Finset A)).ncard = m := by
  let P : Finset A := {i,k}
  let O := (Set.toFinite (orbit B P)).toFinset
  have hmem (T : Finset A) : T ∈ O ↔ ∃ σ : B, σ • P = T := by
    rw [Set.Finite.mem_toFinset,mem_orbit_iff]
  have hP (σ : B) : σ • P = ({σ • i, σ • k} : Finset A) := by
    rw [smul_finset_def];simp [P]
  have htwo (T) (hT : T ∈ O) : T.card = 2 := by
    obtain ⟨σ,rfl⟩ := (hmem T).mp hT
    rw [card_smul_finset];simp [P,hik]
  have hrel (T) (hT : T ∈ O) (a : A) (ha : a ∈ T) (b : A) (hb : b ∈ T) :
      x a^2-x b^2 ∈ Q^(E+1) := by
    obtain ⟨σ,rfl⟩ := (hmem T).mp hT
    rw [hP,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · simp
    · exact hclose σ
    · exact minus_flip (hclose σ)
    simp
  have hdis : (↑O : Set (Finset A)).PairwiseDisjoint id := by
    intro T hT U hU hne
    refine disjoint_left.mpr ?_
    intro a ha ha'
    obtain ⟨S,hS,hS'⟩ := hnear a
    have hu (W) (hW : W ∈ O) (h : a ∈ W) : W = S :=
      eq_of_subset_of_card_le (fun b hb => hS' b (hrel W hW a h b hb))
        (by rw [htwo W hW,hS])
    exact hne ((hu T hT ha).trans (hu U hU ha').symm)
  have heq : (↑(O.biUnion id) : Set A) = orbit B i := by
    ext a
    rw [mem_coe,mem_biUnion,mem_orbit_iff]
    constructor
    · rintro ⟨T,hT,ha⟩
      obtain ⟨σ,rfl⟩ := (hmem T).mp hT
      change a ∈ σ • P at ha
      rw [hP,mem_insert,mem_singleton] at ha
      obtain ⟨τ,rfl⟩ := mem_orbit_iff.mp hk
      rcases ha with rfl|rfl
      · exact ⟨σ,rfl⟩
      exact ⟨σ*τ,mul_smul _ _ _⟩
    rintro ⟨σ,rfl⟩
    refine ⟨σ • P,(hmem _).mpr ⟨σ,rfl⟩,?_⟩
    exact smul_mem_smul_finset (by simp [P])
  rw [←heq,Set.ncard_coe_finset,card_biUnion hdis] at hc
  simp only [id_eq,sum_const_nat htwo] at hc
  change (orbit B P).ncard = m
  rw [Set.ncard_eq_toFinset_card]
  change O.card = m
  omega

end SunMersenne

namespace SunMersenne
open SunNewton Finset
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {m l : ℕ}
    {B : Type} [Group B] [MulAction B A]
    {R : Type} [CommRing R] [MulSemiringAction B R]
    [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal] {E w : ℕ} {θ : R}

lemma labels (h0 : Q ≠ ⊥) (h2 : V Q (2:R) E)
    (hm : Even m) (hc : Fintype.card A + 2 = 4*m) (hm8 : 8 ≤ m)
    (hl : 1 ≤ l) (hlm : 2^l = 2*m)
    (x : A → R) (hx : Function.Injective x) (hxe : ∀ (σ : B) i, x (σ • i) = σ • x i)
    (hQ : ∀ (σ : B) (u : R), u ∈ Q^(E+1) → σ • u ∈ Q^(E+1))
    (t : A → ℕ) (ht : ∀ i, 0 < t i) (ht' : ∀ i, 2*t i ≤ E)
    (hv : ∀ i, V Q (x i-1) (t i))
    (hroot : ∀ i, (x i)^(2^(l+1))-1 = (x i-1)*2^(l+1))
    (hnear : ∀ i, ∃ T : Finset A, T.card = 2 ∧ ∀ k, x i^2-x k^2 ∈ Q^(E+1) → k ∈ T)
    (hclose : ∀ i k, i ≠ k → x i^2-x k^2 ∈ Q^(E+1) → V Q (x k-x i) (E+t i))
    (b : A) (hb : m*(2*t b) = E) (hb0 : x b ∉ Q)
    (hθ : x b^2-θ ∈ Q^(E+t b)) (hθ0 : θ ∉ Q) (hθf : FixedBy B θ)
    (hf : ∀ (u : R) (i : ℕ), FixedBy B u → V Q u i → 2*t b ∣ i) :
    ∃ σ : B, (∃ i : A, σ • i ≠ i) ∧ (univ.filter fun i : A => σ • i ≠ i).card ≤ m := by
  have hw := ht b
  have he := (Nat.mul_le_mul_right (2*t b) hm8).trans hb.le
  have hb' : 2^l*t b = E := by rw [hlm,Nat.mul_comm 2 m,Nat.mul_assoc,hb]
  have hp (i : A) : x i^(2^(l+1))-1 ∈ Q^((l+1)*E+t i) := by
    rw [hroot,mul_comm (x i-1)]
    exact prod (pw h2.1 (l+1)) (hv i).1
  have hθv : V Q (θ-1) (2*t b) := by
    have h' := vsquare h0 (hv b) h2.1 (by omega)
    rw [one_pow] at h'
    apply vtransfer' h'
    rw [sub_sub_sub_cancel_right]
    exact lower hθ (by omega)
  have hθe := theta_power h2 hθ (hp b)
  let T (j : ℕ) := univ.filter fun i => x i^2-θ^j ∈ Q^(E+1)
  have hT (j : ℕ) (i : A) : i ∈ T j ↔ x i^2-θ^j ∈ Q^(E+1) := by simp [T]
  have hnear' (j : ℕ) (i k : A) (hi : i ∈ T j) (hk : k ∈ T j) :
      x i^2-x k^2 ∈ Q^(E+1) := high_trans ((hT j i).mp hi) (minus_flip ((hT j k).mp hk))
  apply pair_support h0 h2 hw he hθv hθ0 hθf hf hm hc hm8 x hx hxe T
  · intro i
    obtain ⟨j,hj,hj',hu⟩ := first_approx h0 h2 hb0 hw hb' (hv b) (hp b)
      (ht i) (ht' i) (hv i) (hp i) hθ
    rw [hlm] at hj'
    exact ⟨j,mem_Ico.mpr ⟨hj,hj'⟩,(hT j i).mpr hu⟩
  · intro j
    by_cases h : (T j).Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨U,hU,hU'⟩ := hnear i
      exact (card_le_card (show T j ⊆ U from fun k hk => hU' k (hnear' j i k hi hk))).trans hU.le
    rw [not_nonempty_iff_eq_empty.mp h,card_empty];omega
  · intro σ j i hi
    have hh := hQ σ _ ((hT j i).mp hi)
    rw [smul_sub,smul_pow',smul_pow',hθf σ,←hxe] at hh
    exact (hT j _).mpr hh
  intro j _ i hi k hk hik
  have hz := hclose i k hik (hnear' j i k hi hk)
  obtain ⟨ha,hv'⟩ := sharpen h0 h2 hw (by omega) (ht' i) hθv hθ0 hθe (hv i)
    (hp i) ((hT j i).mp hi)
  refine ⟨t i,ht' i,hv',hz,pair_square h0 h2 hl hz ?_ (hp i) ha⟩
  linear_combination hroot k - hroot i

end SunMersenne

/- Root valuations and the radius-one pairs come from the Newton
   polygons in the parent reduction. -/
namespace SunMersenne
open SunNewton NumberField Finset MulAction
open scoped Classical Pointwise

variable {L A : Type} [Field L] [NumberField L] [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
    {n l E : ℕ}

lemma root_data (he : Q.ramificationIdx ℤ = E)
    (ha : ((n+2)*(n+2-1)).factorization 2 = l+1) (hn : n+2 = 2^(l+1))
    (x : 𝓞 L) (hx : x ≠ 1)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    let t := multiplicity Q (Ideal.span {1-x})
    0 < t ∧ 2*t ≤ E ∧ x ∉ Q ∧ x^(2^(l+1))-1 = (x-1)*2^(l+1) := by
  let t := multiplicity Q (Ideal.span {1-x})
  have hv : V Q (1-x) t := exact_ord Q (sub_ne_zero.mpr hx.symm)
  have he0 : 0 < E := he ▸ Q.ramificationIdx_pos ℤ
  have hc : ((n+1 : ℕ) : 𝓞 L)+1 = 2^(l+1) := by
    rw [←Nat.cast_succ,show (n+1).succ=n+2 by omega,hn,Nat.cast_pow,Nat.cast_ofNat]
  have hr' : x^(2^(l+1))-1 = (x-1)*2^(l+1) := by
    rw [←hn,hr,←hc]
    ring
  have h2 : (2:𝓞 L) ∈ Q := by
    simpa using (under_nat (p:=2) Q).mpr (dvd_refl _)
  have hx' : x-1 ∈ Q := by
    apply power_positive h2 (l+1)
    rw [hr']
    exact Q.mul_mem_left _ (Ideal.mem_of_dvd Q (dvd_pow_self _ (by omega : l+1 ≠ 0)) h2)
  have ht := (exact_pos (vflip hv)).mpr hx'
  refine ⟨ht,?_,?_,hr'⟩
  · obtain ⟨r,_,h⟩ := SunBinary.root_order (p:=2) (by omega) he0 le_rfl ha he hr hv ht
    by_cases hr0 : r=0
    · simp [hr0] at h;omega
    simp [hr0] at h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r by omega)
    rw [pow_one] at hh
    exact (Nat.mul_le_mul_right _ hh).trans h.le
  intro h
  have hi := Q.sub_mem h hx'
  rw [sub_sub_cancel] at hi
  exact Q.one_notMem hi

lemma mates (he : Q.ramificationIdx ℤ = E)
    (ha : ((n+2)*(n+2-1)).factorization 2 = l+1)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hxi : x i ∉ Q) (t : ℕ) (hv : V Q (1-x i) t) (ht : t < E) :
    ∃ k, i ≠ k ∧ V Q (x k-x i) (E+t) ∧ multiplicity Q (Ideal.span {1-x k}) = t ∧
      ∀ a, x i^2-x a^2 ∈ Q^(E+1) → a = i ∨ a = k := by
  obtain ⟨T,hiT,hcT,hp,_,hout,hlev⟩ :=
    SunQuart.ball hc x hx hu hr ha (by omega : 0 < l+1) he i hv hxi (by simpa using ht)
  obtain ⟨k,hk⟩ := card_eq_one.mp (show (T.erase i).card = 1 by rw [card_erase_of_mem hiT,hcT];decide)
  have hkT : k ∈ T.erase i := by rw [hk];simp
  have hik := (mem_erase.mp hkT).1.symm
  have hT : T = {i,k} := by rw [← insert_erase hiT,hk]
  rw [hk,prod_singleton,zero_add,one_mul] at hp
  refine ⟨k,hik,vflip hp,hlev k (mem_erase.mp hkT).2,?_⟩
  intro a ha'
  by_contra hn
  have hne : a ≠ i := fun e => hn (Or.inl e)
  have hnT : a ∉ T := by rwa [hT,mem_insert,mem_singleton]
  have hle := hout a hnT
  norm_num at hle
  have h2 : V Q (2:𝓞 L) E := by
    rw [←he];simpa using ram_exact (p:=2) Q
  have hgt := high_half (over_ne 2 Q) (sub_ne_zero.mpr (hx.ne hne.symm)) ha' h2.1 (by omega)
  omega

omit [Q.LiesOver (Ideal.span {(2:ℤ)})] in
lemma inertia_preserves (σ : Q.inertia Gal(L/ℚ)) (u : 𝓞 L) (h : u ∈ Q^(E+1)) :
    σ.val • u ∈ Q^(E+1) := by
  by_cases hu : u = 0
  · simp [hu]
  have hv := exact_ord Q hu
  exact lower (exact_smul σ hv).1 (v_ge hv h)

end SunMersenne

namespace SunMersenne
open SunNewton NumberField Finset MulAction Equiv Equiv.Perm
open scoped Classical Pointwise

variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype A] [DecidableEq A] [MulAction Gal(L/ℚ) A] {n l m : ℕ}

set_option maxHeartbeats 1200000 in
theorem inertia_small (hl : 1 ≤ l) (hlm : 2^l = 2*m) (hm8 : 8 ≤ m) (hm : Even m)
    (ha : ((n+2)*(n+2-1)).factorization 2 = l+1) (hn : n+2 = 2^(l+1))
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] :
    ∃ g ∈ (toPermHom Gal(L/ℚ) A).range, g ≠ 1 ∧ g.support.card ≤ m := by
  let I := Q.inertia Gal(L/ℚ)
  let E := Q.ramificationIdx ℤ
  let t (i : A) := multiplicity Q (Ideal.span {1-x i})
  have h2 : V Q (2:𝓞 L) E := by simpa using ram_exact (p:=2) Q
  have hc' : Fintype.card A + 2 = 4*m := by rw [pow_succ,hlm] at hn;omega
  have hv (i : A) : V Q (1-x i) (t i) := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  have hd (i : A) := root_data (Q:=Q) rfl ha hn (x i) (hu i) (hr i)
  have ht (i : A) : 0 < t i := (hd i).1
  have ht' (i : A) : 2*t i ≤ E := (hd i).2.1
  have hx0 (i : A) : x i ∉ Q := (hd i).2.2.1
  have hop (i : A) := mates rfl ha hc x hx hu hr i (hx0 i) (t i) (hv i)
    (by have := ht i;have := ht' i;change t i < E;omega)
  have hnear (i : A) : ∃ T : Finset A, T.card = 2 ∧
      ∀ k, x i^2-x k^2 ∈ Q^(E+1) → k ∈ T := by
    obtain ⟨k,hik,_,_,hh⟩ := hop i
    exact ⟨{i,k},card_pair hik,fun a h => by rw [mem_insert,mem_singleton];exact hh a h⟩
  have hclose (i k : A) (hik : i ≠ k) (h : x i^2-x k^2 ∈ Q^(E+1)) :
      V Q (x k-x i) (E+t i) := by
    obtain ⟨a,_,hv',_,hh⟩ := hop i
    rwa [(hh k h).resolve_left hik.symm]
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p:=2) le_rfl ha hc x hx hu he hr
    (by omega : 0 < l) (by omega) Q
  simp only [if_neg (show l ≠ 0 by omega),show (2:ℕ)-1=1 by decide,mul_one,hlm] at hb hb'
  have hb0 : 2*m*t b = E := (hb' b).mp (mem_orbit_self _)
  have hbE : m*(2*t b) = E := by rw [←Nat.mul_assoc,Nat.mul_comm m 2,hb0]
  obtain ⟨c,hbc,hvbc,htc,_⟩ := hop b
  have hcI : c ∈ orbit I b := (hb' c).mpr (by rw [htc];exact hb0)
  let P : Finset A := {b,c}
  have horb : (orbit I P).ncard = m := by
    apply orbit_pairs hbc hcI hb hnear
    intro σ
    have hh := exact_smul σ (vflip hvbc)
    rw [smul_sub,←he,←he] at hh
    exact high_pow (lower hh.1 (by have := ht b;change E+1 ≤ E+t b;omega)) 2
  let U := stabilizer I P
  let θ := x b*x c
  have hθ : x b^2-θ ∈ Q^(E+t b) := by
    unfold θ
    rw [sq,←mul_sub]
    exact Ideal.mul_mem_left _ _ (vflip hvbc).1
  have hθ0 : θ ∉ Q := ‹Q.IsMaximal›.isPrime.mul_notMem (hx0 b) (hx0 c)
  have hθf : FixedBy U θ := by
    intro σ
    have hP : σ.val • P = P := mem_stabilizer_iff.mp σ.prop
    have hmem (i : A) (hi : i ∈ P) : σ.val • i ∈ P := hP ▸ smul_mem_smul_finset hi
    change σ.val.val • (x b*x c) = x b*x c
    rw [smul_mul',←he,←he]
    change x (σ.val • b)*x (σ.val • c) = x b*x c
    rcases pair_action hbc σ.val hmem with h|h
    · rw [h.1,h.2]
    rw [h.1,h.2,mul_comm]
  have hf (u : 𝓞 L) (i : ℕ) (huf : FixedBy U u) (hv : V Q u i) : 2*t b ∣ i := by
    apply SunTower.sub_order (p:=2) horb hbE (by omega) _ hv
    intro σ hσ
    exact huf ⟨σ,mem_stabilizer_iff.mpr hσ⟩
  obtain ⟨σ,⟨a,ha⟩,hs⟩ := labels (B:=↥U) (over_ne 2 Q) h2 hm hc' hm8 hl hlm x hx
    (fun σ i => he σ.val.val i) (fun σ u => inertia_preserves σ.val u)
    t ht ht' (fun i => vflip (hv i)) (fun i => (hd i).2.2.2) hnear hclose
    b hbE (hx0 b) hθ hθ0 hθf hf
  let g := toPermHom Gal(L/ℚ) A σ.val.val
  refine ⟨g,⟨σ.val.val,rfl⟩,?_,?_⟩
  · intro h
    change g a ≠ a at ha
    exact ha (by rw [h];rfl)
  have hg : g.support = univ.filter (fun i : A => σ • i ≠ i) := by
    ext i;rw [mem_support,mem_filter,and_iff_right (mem_univ i)];rfl
  rwa [hg]

end SunMersenne

namespace SunMersenne
open Polynomial NumberField MulAction OeisA217785
open scoped Classical

lemma parameters {n a : ℕ} (ha : 5 ≤ a) (hap : a.Prime) (hn : n+2=2^a) :
    ∃ l m : ℕ, 1 ≤ l ∧ 2^l = 2*m ∧ 8 ≤ m ∧ Even m ∧ m%3 = 2 ∧
      n+2 = 4*m ∧ ((n+2)*(n+2-1)).factorization 2 = l+1 ∧ n+2 = 2^(l+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, a=k+2 := ⟨a-2,by omega⟩
  let m := 2^k
  have hm8 : 8 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)
  have he : Even m := by
    obtain ⟨s,rfl⟩ : ∃ s, k=s+1 := ⟨k-1,by omega⟩
    exact even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
  have hpow : 2^(k+1) = 2*m := by rw [pow_succ,Nat.mul_comm]
  have h4 : n+2=4*m := by rw [hn,pow_succ,hpow];omega
  refine ⟨k+1,m,by omega,hpow,hm8,he,?_,h4,?_,hn⟩
  · have ho := Nat.odd_iff.mp (hap.odd_of_ne_two (by omega))
    obtain ⟨t,ht⟩ := Nat.odd_iff.mpr (show k%2=1 by omega)
    have hmod := Nat.ModEq.pow t (show 2^2 ≡ 1 [MOD 3] by decide)
    change (2^2)^t%3 = 1^t%3 at hmod
    rw [one_pow] at hmod
    unfold m
    rw [ht,pow_succ,pow_mul,Nat.mul_mod,hmod];decide
  have hn' : ¬2 ∣ n+2-1 := by omega
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn',Nat.add_zero,hn,Nat.factorization_pow,
      Finsupp.smul_apply,Nat.prime_two.factorization_self,smul_eq_mul,Nat.mul_one]

set_option maxHeartbeats 1200000 in
theorem mersenne_cycle {n a : ℕ} (ha : 5 ≤ a) (hap : a.Prime) (hn : n+2 = 2^a)
    (hp : (n+1).Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ)))
    (hprim : let f := (polyS n).map (Int.castRingHom ℚ)
              let A := f.rootSet f.SplittingField
              IsPreprimitive (toPermHom f.Gal A).range A) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  obtain ⟨l,m,hl,hlm,hm8,hm,hm3,h4,hfac,hn'⟩ := parameters ha hap hn
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (toPermHom f.Gal A).range
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [P] using hQP
  obtain ⟨g,hg,hne,hsp⟩ := inertia_small hl hlm hm8 hm hfac hn' hc x hx he hr hu Q
  obtain ⟨u,hu,hcy,hcard⟩ := SunNewton.neighbor_cycle (n:=n) hp (by omega) (Or.inl (dvd_refl _))
  have halt := alternating_of_quarter (G:=G) hprim hu hcy (by omega) hm8 hm3 (by omega) hg hne hsp
  have hsign := SunBasic.sign_obstruction
    (by omega : 1 ≤ n) (even_iff_two_dvd.mpr (by omega)) (by
      rintro ⟨k,_,hk⟩
      have hd : 4 ∣ n := hk.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) k) (k+1)
      omega)
  obtain ⟨v,hv,hv'⟩ := SunCycles.full_cycle halt (by omega) (fun _ => hsign)
  exact SunCycles.lift_cycle hv hv'

end SunMersenne

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R2_H2_R2_H3_R1.H1 := by
  intro n a ha hap hn hp
  exact SunMersenne.mersenne_cycle ha hap hn hp
