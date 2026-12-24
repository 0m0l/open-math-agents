import OMAReductions.R_OeisA217785_conjecture_4_R2_H2_R2_H3_R1

/-!
# Sun's fourth conjecture in the mixed even degrees `n + 2 = 2^a * 3^b` (`a ≥ 3, b ≥ 1`)

When `n + 2 = 2^a * 3^b` with `a ≥ 3`, `b ≥ 1`, and `n + 1` prime:
1. At a prime `Q ∣ 2` with ramification index `e = 2^(a-1) * w`, the outermost layer `O` of roots
   near `1` (`v_Q(1 - x) = w`) is a single inertia orbit of size `2^(a-1)`.
2. Every root `i` has a unique nearest mate `i'` at distance `v_Q(x i - x i') = e + v_Q(1 - x i)`.
   The inertia stabilizer `U` of one outermost pair `P₀ = {b₀, b₀'}` has index `2^(a-2)` in `I_Q`,
   so every element fixed by `U` has `Q`-valuation divisible by `2 * w`.
3. Putting `η = (x b₀ * x b₀')^(3^b)`, `U` fixes `η`, and `η^(2^(a-2)) + 1 ∈ Q^((a-1)*e)`.
   For every root `i`, descending `((x i)^(2*3^b))^(2^(a-1)) - 1 ∈ Q^(a*e)` against powers of `η`
   gives `(x i)^(2*3^b) * η^j - 1 ∈ Q^e`. Applying inertia (`SunQuart.deeper`) forces
   `x (σ • i)^2 - x i^2 ∈ Q^(e+1)`, so `U` stabilizes every pair `{i, i'}` across all roots.
4. Every pair outside `O` has difference valuation `e` or `e + e/2^j` (`1 ≤ j ≤ a - 2`), all
   divisible by `2 * w`, whereas `b₀ - b₀'` has valuation `e + w`, not divisible by `2 * w`.
   Separating `U`-characters yields `1 ≠ g ∈ G` supported inside `O`, so `|supp g| ≤ 2^(a-1) ≤ (n+2)/6`.
5. A commutator count against the `(n - 1)`-cycle reduces minimum support to `≤ 3`, whence
   `SunPair.small` gives `A_n ≤ G`, and the sign obstruction yields an `n`-cycle.
-/

namespace SunMixed

section GroupCount
open Equiv Equiv.Perm Finset MulAction
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {f g : Perm A} {b : A}

private lemma comm_support_le (g h : Perm A) :
    ((h * g)⁻¹ * (g * h)).support.card ≤ 3 * (g.support ∩ h.support).card := by
  let S := g.support ∩ h.support
  have hs : ((h * g)⁻¹ * (g * h)).support ⊆ S ∪ S.image (g⁻¹ : Perm A) ∪ S.image (h⁻¹ : Perm A) := by
    intro i hi
    have hne : g (h i) ≠ h (g i) := by
      rw [mem_support, mul_apply, Ne, inv_eq_iff_eq] at hi
      exact hi
    by_cases gi : g i = i
    · have hhi : h i ≠ i := fun e => hne (by rw [e, gi, e])
      have hm : h i ∈ S := mem_inter.mpr ⟨mem_support.mpr (by rwa [gi] at hne),
        mem_support.mpr (fun e => hhi (h.injective e))⟩
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨h i, hm, by simp⟩))
    by_cases hh : h i = i
    · have hm : g i ∈ S := mem_inter.mpr ⟨mem_support.mpr (fun e => gi (g.injective e)),
        mem_support.mpr (by rw [hh] at hne; exact hne.symm)⟩
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr ⟨g i, hm, by simp⟩))))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
      (mem_inter.mpr ⟨mem_support.mpr gi, mem_support.mpr hh⟩))))
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ (S.card + (S.image (g⁻¹ : Perm A)).card) + (S.image (h⁻¹ : Perm A)).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ S.card + S.card + S.card :=
      Nat.add_le_add (Nat.add_le_add_left card_image_le _) card_image_le
    _ = 3 * S.card := by omega

private lemma cycle_pow_inj (hf : f.IsCycle) {x : A} (hx : x ∈ f.support) :
    Function.Injective (fun i : Fin f.support.card => (f ^ (i : ℕ)) x) := by
  intro i j h
  have he := hf.pow_eq_pow_iff.mpr ⟨x, mem_support.mp hx, h⟩
  have he' := pow_eq_pow_iff_modEq.mp he
  rw [hf.orderOf] at he'
  exact Fin.ext (he'.eq_of_lt_of_lt i.isLt j.isLt)

private lemma min_support_bound (hf : f.IsCycle) (hb : f.supportᶜ = {b})
    (hg : g b ≠ b) (hmin : ∀ q : Perm A, q ∈ G → q ≠ 1 → g.support.card ≤ q.support.card)
    (hgG : g ∈ G) (hfG : f ∈ G) :
    (Fintype.card A - g.support.card) * ((g.support.card - 1) / 3) ≤
      (g.support.card - 1) * (g.support.card - 2) := by
  let S := g.support.erase b
  have hbg : b ∈ g.support := mem_support.mpr hg
  have hS : S.card = g.support.card - 1 := card_erase_of_mem hbg
  have gu : g b ∈ S := mem_erase.mpr ⟨hg, mem_support.mpr (fun e => hg (g.injective e))⟩
  have hbs : f b = b := notMem_support.mp (mem_compl.mp (by rw [hb]; simp))
  have hs : S ⊆ f.support := by
    intro x hx
    by_contra ht
    have hx' := mem_compl.mpr ht
    rw [hb, mem_singleton] at hx'
    exact (mem_erase.mp hx).1 hx'
  let I := Fin f.support.card
  let P (i : I) := f ^ (i : ℕ)
  let L := univ.filter fun i : I => P i (g b) ∉ S
  let T (i : I) := S.filter fun x => P i x ∈ S
  have hfb : Fintype.card A = f.support.card + 1 := by
    have ht : f.supportᶜ.card = 1 := by rw [hb]; simp
    rw [card_compl] at ht
    omega
  have hcg : 0 < g.support.card := card_pos.mpr ⟨b, hbg⟩
  have hL : Fintype.card A - g.support.card ≤ L.card := by
    have ht : Lᶜ.card ≤ S.card := by
      apply card_le_card_of_injOn (fun i : I => P i (g b))
      · intro i hi
        by_contra hn
        exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, hn⟩)
      · exact (cycle_pow_inj hf (hs gu)).injOn
    rw [card_compl, Fintype.card_fin] at ht
    omega
  have hT (i : I) (hi : i ∈ L) : (g.support.card - 1) / 3 ≤ (T i).card := by
    let p := P i
    let h := p * g * p⁻¹
    have hp : p ∈ G := G.pow_mem hfG _
    have hh : h ∈ G := G.mul_mem (G.mul_mem hp hgG) (G.inv_mem hp)
    have hpb : p b = b := pow_apply_eq_self_of_apply_eq_self hbs _
    have hhb : h b = p (g b) := by
      simp only [h, mul_apply, inv_eq_iff_eq.mpr hpb.symm]
    have hno : p (g b) ∉ S := (mem_filter.mp hi).2
    have hfix : g (h b) = h b := by
      rw [hhb]
      apply notMem_support.mp
      exact fun he => hno (mem_erase.mpr ⟨fun e => hg (p.injective (e.trans hpb.symm)), he⟩)
    have hne : (h * g)⁻¹ * (g * h) ≠ 1 := by
      intro he
      have hh' : (g * h) b = (h * g) b := by
        have h1 := congrArg (fun u : Perm A => u b) he
        change ((h * g)⁻¹ * (g * h)) b = b at h1
        rwa [mul_apply, inv_eq_iff_eq] at h1
      rw [mul_apply, hfix, mul_apply] at hh'
      exact hg (h.injective hh'.symm)
    have hsub : g.support ∩ h.support ⊆ insert b ((T i).image p) := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hxg, hxh⟩
      by_cases xb : x = b
      · exact mem_insert.mpr (Or.inl xb)
      have hmov : g (p⁻¹ x) ≠ p⁻¹ x := by
        intro he
        exact mem_support.mp hxh (by simp only [h, mul_apply, he]; simp)
      refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨p⁻¹ x, ?_, by simp⟩))
      apply mem_filter.mpr
      refine ⟨mem_erase.mpr ⟨fun e => xb ((inv_eq_iff_eq.mp e).trans hpb), mem_support.mpr hmov⟩, ?_⟩
      change p (p⁻¹ x) ∈ S
      simpa [S] using (mem_erase.mpr ⟨xb, hxg⟩ : x ∈ S)
    have hc : (g.support ∩ h.support).card ≤ (T i).card + 1 :=
      (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
    have hm := (hmin _ (G.mul_mem (G.inv_mem (G.mul_mem hh hgG)) (G.mul_mem hgG hh)) hne).trans
      ((comm_support_le g h).trans (Nat.mul_le_mul_left 3 hc))
    omega
  have upper : (L.sigma T).card ≤ ((S.erase (g b)) ×ˢ S).card := by
    apply card_le_card_of_injOn (fun z : (i : I) × A => (z.2, P z.1 z.2))
    · rintro ⟨i, x⟩ h
      rcases mem_sigma.mp h with ⟨hi, hx⟩
      rcases mem_filter.mp hx with ⟨hxs, hxi⟩
      refine mem_product.mpr ⟨mem_erase.mpr ⟨?_, hxs⟩, hxi⟩
      exact fun h => (mem_filter.mp hi).2 (by rw [← h]; exact hxi)
    · rintro ⟨i, x⟩ hi ⟨j, y⟩ hj h
      change (x, P i x) = (y, P j y) at h
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      have hx : x ∈ S := (mem_filter.mp (mem_sigma.mp hi).2).1
      have he := cycle_pow_inj hf (hs hx) h
      exact he ▸ rfl
  rw [card_sigma, card_product, card_erase_of_mem gu, hS, Nat.sub_sub, Nat.mul_comm] at upper
  calc
    _ ≤ L.card * ((g.support.card - 1) / 3) := Nat.mul_le_mul_right _ hL
    _ = ∑ _i ∈ L, ((g.support.card - 1) / 3) := by simp
    _ ≤ _ := sum_le_sum hT
    _ ≤ _ := upper

private lemma sixth_implies_le_three {n k : ℕ} (hn : 22 ≤ n) (hk : 6 * k ≤ n + 2)
    (hc : (n - k) * ((k - 1) / 3) ≤ (k - 1) * (k - 2)) : k ≤ 3 := by
  by_contra! h4
  by_cases h7 : k ≤ 6
  · interval_cases k <;> omega
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
  have hnk : 5 * t + 13 ≤ n - (t + 3) := by omega
  have hq : t ≤ 3 * ((t + 2) / 3) := by omega
  have hmul := Nat.mul_le_mul hnk hq
  have h3 := Nat.mul_le_mul_left 3 hc
  have h3' : 3 * ((n - (t + 3)) * ((t + 2) / 3)) ≤ 3 * ((t + 2) * (t + 1)) := by
    simpa only [show t + 3 - 1 = t + 2 by omega, show t + 3 - 2 = t + 1 by omega] using h3
  have hchain : (5 * t + 13) * t ≤ 3 * ((t + 2) * (t + 1)) := by
    calc (5 * t + 13) * t ≤ (n - (t + 3)) * (3 * ((t + 2) / 3)) := hmul
      _ = 3 * ((n - (t + 3)) * ((t + 2) / 3)) := by ring
      _ ≤ 3 * ((t + 2) * (t + 1)) := h3'
  nlinarith

private theorem alternating_of_sixth (hpr : IsPreprimitive G A)
    (hf : f ∈ G) (hcy : f.IsCycle) (hl : f.support.card + 1 = Fintype.card A)
    (hn : 22 ≤ Fintype.card A)
    (hg : g ∈ G) (hne : g ≠ 1) (hs : 6 * g.support.card ≤ Fintype.card A + 2) :
    alternatingGroup A ≤ G := by
  let R (k : ℕ) := ∃ u ∈ G, u ≠ (1 : Perm A) ∧ u.support.card = k
  have he : ∃ k, R k := ⟨_, g, hg, hne, rfl⟩
  obtain ⟨u, hu, hu', huc⟩ := Nat.find_spec he
  have hmin (q : Perm A) (hq : q ∈ G) (hqne : q ≠ 1) :
      u.support.card ≤ q.support.card :=
    huc.le.trans (Nat.find_min' he ⟨q, hq, hqne, rfl⟩)
  have hule : u.support.card ≤ g.support.card := hmin g hg hne
  obtain ⟨b, hb⟩ := card_eq_one.mp (show f.supportᶜ.card = 1 by rw [card_compl]; omega)
  obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (two_le_card_support_of_ne_one hu'))
  obtain ⟨s, hse⟩ := exists_smul_eq G x b
  have hsb : s.val x = b := hse
  let v := s.val * u * s.val⁻¹
  have hv : v ∈ G := G.mul_mem (G.mul_mem s.prop hu) (G.inv_mem s.prop)
  have hvb : v b ≠ b := by
    rw [← hsb]
    simpa [v] using s.val.injective.ne (mem_support.mp hx)
  have hvc : v.support.card = u.support.card := by
    have hsup : v.support = u.support.image s.val := by
      ext y
      simp only [mem_support, mem_image, v, mul_apply]
      constructor
      · intro hy
        refine ⟨s.val⁻¹ y, ?_, by simp⟩
        intro heq
        exact hy (by rw [heq]; simp)
      · rintro ⟨z, hz, rfl⟩
        simpa using s.val.injective.ne hz
    rw [hsup, card_image_of_injective _ s.val.injective]
  have hmin' (q : Perm A) (hq : q ∈ G) (hqne : q ≠ 1) :
      v.support.card ≤ q.support.card := hvc ▸ hmin q hq hqne
  have hbound := min_support_bound hcy hb hvb hmin' hv hf
  have hle3 : v.support.card ≤ 3 :=
    sixth_implies_le_three hn (by omega) hbound
  have hvne : v ≠ 1 := fun h => hvb (by rw [h]; rfl)
  apply SunPair.small hpr hf hcy hl hv hvne
  have hsq : (v.support.card - 1) * (v.support.card - 1) ≤ 4 := by
    have : v.support.card - 1 ≤ 2 := by omega
    nlinarith
  omega

end GroupCount

section Valuation
open SunNewton

variable {R : Type} [CommRing R] {Q : Ideal R} {x y : R} {i j e : ℕ}

private abbrev V (Q : Ideal R) (x : R) (i : ℕ) : Prop := x ∈ Q ^ i ∧ x ∉ Q ^ (i + 1)

private lemma lower (h : x ∈ Q ^ i) (hji : j ≤ i) : x ∈ Q ^ j :=
  Ideal.pow_le_pow_right hji h

private lemma ideal_mul (hx : x ∈ Q ^ i) (hy : y ∈ Q ^ j) : x * y ∈ Q ^ (i + j) := by
  rw [pow_add]
  exact Ideal.mul_mem_mul hx hy

private lemma v_le_of_mem (h : V Q x i) (h' : x ∈ Q ^ j) : j ≤ i := by
  by_contra! hlt
  exact h.2 (lower h' hlt)

private lemma v_transfer (h : V Q x i) (hxy : y - x ∈ Q ^ (i + 1)) : V Q y i := by
  constructor
  · have := (Q ^ i).add_mem h.1 (lower hxy (Nat.le_succ i))
    simpa [add_sub_cancel] using this
  · intro hy
    exact h.2 (by simpa [sub_sub_cancel] using (Q ^ (i + 1)).sub_mem hy hxy)

private lemma high_pow (h : x - y ∈ Q ^ i) (m : ℕ) : x ^ m - y ^ m ∈ Q ^ i :=
  Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow x y m) h

private lemma high_square (h : x - y ∈ Q ^ i) (h2 : (2 : R) ∈ Q ^ e) (hei : e ≤ i) :
    x ^ 2 - y ^ 2 ∈ Q ^ (e + i) := by
  rw [sq_sub_sq]
  have hp : x + y ∈ Q ^ e := by
    rw [show x + y = (x - y) + y * 2 by ring]
    exact (Q ^ e).add_mem (lower h hei) ((Q ^ e).mul_mem_left _ h2)
  exact ideal_mul hp h

private lemma high_sqpow (h : x - y ∈ Q ^ i) (h2 : (2 : R) ∈ Q ^ e) (hei : e ≤ i) (l : ℕ) :
    x ^ (2 ^ l) - y ^ (2 ^ l) ∈ Q ^ (l * e + i) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    rw [pow_succ, pow_mul, pow_mul, Nat.succ_mul, show l * e + e + i = e + (l * e + i) by omega]
    exact high_square ih h2 (by omega)

variable [IsDedekindDomain R] [Q.IsMaximal]

private lemma div_high (h0 : Q ≠ ⊥) (hx : V Q x i) (h : x * y ∈ Q ^ (i + j)) : y ∈ Q ^ j := by
  by_cases hy : y = 0
  · simp [hy]
  have hv := exact_ord Q hy
  exact lower hv.1 (Nat.le_of_add_le_add_left (v_le_of_mem (exact_mul hx hv h0) h))

private lemma v_square (h0 : Q ≠ ⊥) (h : V Q (x - y) i) (h2 : (2 : R) ∈ Q ^ e) (hie : i < e) :
    V Q (x ^ 2 - y ^ 2) (2 * i) := by
  rw [sq_sub_sq, two_mul]
  have hp : V Q (x + y) i := by
    apply v_transfer h
    rw [show x + y - (x - y) = y * 2 by ring]
    exact (Q ^ (i + 1)).mul_mem_left _ (lower h2 hie)
  exact exact_mul hp h h0

private lemma first_powers (h0 : Q ≠ ⊥) (h2 : V Q (2 : R) e)
    (hx : V Q (x - 1) i) (hi : 0 < i) (l : ℕ) (hl : 2 ^ l * i ≤ e) :
    V Q (x ^ (2 ^ l) - 1) (2 ^ l * i) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    have hpos : 0 < 2 ^ l * i := by positivity
    rw [pow_succ, Nat.mul_right_comm] at hl
    have hh := v_square h0 (ih (by omega)) h2.1 (by omega)
    rw [pow_succ, pow_mul, Nat.mul_right_comm, Nat.mul_comm (2 ^ l * i)]
    simpa using hh

private lemma high_half (h0 : Q ≠ ⊥) (hne : x - y ≠ 0) (h : x ^ 2 - y ^ 2 ∈ Q ^ (e + 1))
    (h2 : (2 : R) ∈ Q ^ e) (he : 0 < e) :
    e < 2 * multiplicity Q (Ideal.span {x - y}) := by
  by_contra! hle
  have hx := exact_ord Q hne
  have hlt : multiplicity Q (Ideal.span {x - y}) < e := by omega
  have hc := v_square h0 hx h2 hlt
  exact (Nat.not_lt_of_ge hle) (v_le_of_mem hc h)

private lemma split_sign (h0 : Q ≠ ⊥) (h2 : V Q (2 : R) e) (h : x ^ 2 - 1 ∈ Q ^ (e + j)) :
    x - 1 ∈ Q ^ j ∨ x + 1 ∈ Q ^ j := by
  rw [show x ^ 2 - 1 = (x + 1) * (x - 1) by ring] at h
  by_cases hx : x - 1 ∈ Q ^ (e + 1)
  · have hv : V Q (x + 1) e := by
      apply v_transfer h2
      rwa [show x + 1 - 2 = x - 1 by ring]
    exact Or.inl (div_high h0 hv h)
  have hn : x - 1 ≠ 0 := by intro e0; exact hx (by rw [e0]; simp)
  have hv := exact_ord Q hn
  have ht : multiplicity Q (Ideal.span {x - 1}) ≤ e := by
    by_contra! hlt
    exact hx (lower hv.1 hlt)
  rw [mul_comm] at h
  exact Or.inr (div_high h0 hv (lower h (Nat.add_le_add_right ht _)))

private lemma descend_mod_e (h0 : Q ≠ ⊥) (h2 : V Q (2 : R) e) :
    ∀ (k : ℕ) (u η : R),
      u ^ (2 ^ (k + 1)) - 1 ∈ Q ^ ((k + 2) * e) →
      η ^ (2 ^ k) + 1 ∈ Q ^ ((k + 1) * e) →
      ∃ j : ℕ, (u * η ^ j) ^ 2 - 1 ∈ Q ^ (2 * e) := by
  intro k
  induction k with
  | zero =>
    intro u η hu _
    exact ⟨0, by simpa using hu⟩
  | succ k ih =>
    intro u η hu hη
    have hη' : (η ^ 2) ^ (2 ^ k) + 1 ∈ Q ^ ((k + 1) * e) := by
      rw [← pow_mul, ← pow_succ']
      exact lower hη (Nat.mul_le_mul_right e (by omega))
    have hu' : (u ^ (2 ^ (k + 1))) ^ 2 - 1 ∈ Q ^ (e + (k + 2) * e) := by
      rw [← pow_mul, ← pow_succ]
      convert hu using 2
      ring
    rcases split_sign h0 h2 hu' with hminus | hplus
    · obtain ⟨j, hj⟩ := ih u (η ^ 2) hminus hη'
      exact ⟨2 * j, by rwa [← pow_mul] at hj⟩
    · have hprod : (u * η) ^ (2 ^ (k + 1)) - 1 ∈ Q ^ ((k + 2) * e) := by
        rw [mul_pow, show u ^ (2 ^ (k + 1)) * η ^ (2 ^ (k + 1)) - 1 =
          (u ^ (2 ^ (k + 1)) + 1) * η ^ (2 ^ (k + 1)) - (η ^ (2 ^ (k + 1)) + 1) by ring]
        exact (Q ^ ((k + 2) * e)).sub_mem (Ideal.mul_mem_right _ _ hplus) hη
      obtain ⟨j, hj⟩ := ih (u * η) (η ^ 2) hprod hη'
      refine ⟨2 * j + 1, ?_⟩
      simpa [pow_succ', pow_mul, mul_assoc] using hj

end Valuation

section Separate
open SunNewton Finset
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {B : Type} [Group B] [MulSemiringAction B R]

private lemma separate_div {A : Type} (h0 : Q ≠ ⊥) {step : ℕ}
    (hfix : ∀ (z : R) (d : ℕ), (∀ σ : B, σ • z = z) → V Q z d → step ∣ d)
    (S : Finset A) (z : A → R)
    (hv : ∀ i ∈ S, ∃ d, step ∣ d ∧ V Q (z i) d)
    (hz : ∀ i ∈ S, ∀ σ : B, σ • z i = z i ∨ σ • z i = -z i)
    {d : ℕ} {y : R} (he : V Q y d) (hd : ¬ step ∣ d)
    (hy : ∀ σ : B, σ • y = y ∨ σ • y = -y) :
    ∃ σ : B, σ • y ≠ y ∧ ∀ i ∈ S, σ • z i = z i := by
  induction S using Finset.induction_on generalizing d y with
  | empty =>
    by_contra! h
    apply hd (hfix y d _ he)
    intro σ
    by_contra hh
    simpa using h σ hh
  | @insert i S hi ih =>
    have hz' := hz i (mem_insert_self i _)
    obtain ⟨di, hdi, hti⟩ := hv i (mem_insert_self i _)
    have hv0 (j) (hj : j ∈ S) := hv j (mem_insert_of_mem hj)
    have hz0 (j) (hj : j ∈ S) := hz j (mem_insert_of_mem hj)
    obtain ⟨σ, hσ, hσ'⟩ := ih hv0 hz0 he hd hy
    by_cases hs : σ • z i = z i
    · exact ⟨σ, hσ, by simpa only [forall_mem_insert] using And.intro hs hσ'⟩
    have hp : ∀ τ : B, τ • (y * z i) = y * z i ∨ τ • (y * z i) = -(y * z i) := by
      intro τ
      rw [smul_mul']
      rcases hy τ with h | h <;> rcases hz' τ with h' | h' <;> simp [h, h']
    have hnd : ¬ step ∣ d + di := fun h => hd ((Nat.dvd_add_left hdi).mp h)
    obtain ⟨τ, hτ, hτ'⟩ := ih hv0 hz0 (exact_mul he hti h0) hnd hp
    by_cases ht' : τ • z i = z i
    · refine ⟨τ, fun h => hτ (by rw [smul_mul', h, ht']), ?_⟩
      simpa only [forall_mem_insert] using And.intro ht' hτ'
    have hty : τ • y = y := (hy τ).resolve_right (fun h =>
      hτ (by rw [smul_mul', h, (hz' τ).resolve_left ht', neg_mul_neg]))
    refine ⟨σ * τ, ?_, ?_⟩
    · rw [mul_smul, hty]; exact hσ
    rw [forall_mem_insert]
    constructor
    · rw [mul_smul, (hz' τ).resolve_left ht', smul_neg, (hz' σ).resolve_left hs, neg_neg]
    intro j hj
    rw [mul_smul, hτ' j hj, hσ' j hj]

end Separate

section LocalElement
open SunNewton SunTower SunBinary SunQuart NumberField Finset MulAction Equiv Equiv.Perm
open scoped Classical Pointwise

variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype A] [MulAction Gal(L/ℚ) A]

private lemma pair_orbit_card {I : Type} [Group I] [MulAction I A] {b₀ b₀' : A}
    (hne : b₀ ≠ b₀') (hb' : b₀' ∈ orbit I b₀) {k : ℕ}
    (hcard : (orbit I b₀).ncard = 2 * k)
    (hdisj : ∀ σ τ : I, σ • b₀ ∈ ({τ • b₀, τ • b₀'} : Finset A) →
      σ • ({b₀, b₀'} : Finset A) = τ • ({b₀, b₀'} : Finset A)) :
    (orbit I ({b₀, b₀'} : Finset A)).ncard = k := by
  let P₀ : Finset A := {b₀, b₀'}
  let O := (Set.toFinite (orbit I P₀)).toFinset
  let OB := (Set.toFinite (orbit I b₀)).toFinset
  have hP (σ : I) : σ • P₀ = ({σ • b₀, σ • b₀'} : Finset A) := by
    rw [smul_finset_def]; simp [P₀]
  have hmemO (T : Finset A) : T ∈ O ↔ ∃ σ : I, σ • P₀ = T := by
    rw [Set.Finite.mem_toFinset, mem_orbit_iff]
  have htwo (T : Finset A) (hT : T ∈ O) : T.card = 2 := by
    obtain ⟨σ, rfl⟩ := (hmemO T).mp hT
    rw [card_smul_finset]; simp [P₀, hne]
  have hpair_disj : (O : Set (Finset A)).PairwiseDisjoint id := by
    intro T₁ hT₁ T₂ hT₂ hneT
    obtain ⟨σ, rfl⟩ := (hmemO T₁).mp hT₁
    obtain ⟨τ, rfl⟩ := (hmemO T₂).mp hT₂
    apply disjoint_left.mpr
    intro y hy₁ hy₂
    rw [hP] at hy₁ hy₂
    obtain ⟨ρ, hρ⟩ := mem_orbit_iff.mp hb'
    have hcases : ∀ α : I, y ∈ ({α • b₀, α • b₀'} : Finset A) →
        ∃ γ : I, γ • b₀ = y ∧ γ • P₀ = α • P₀ := by
      intro α hy
      rcases mem_insert.mp hy with rfl | hy'
      · exact ⟨α, rfl, rfl⟩
      · rw [mem_singleton] at hy'
        subst hy'
        refine ⟨α * ρ, by rw [mul_smul, hρ], ?_⟩
        apply hdisj (α * ρ) α
        rw [mul_smul, hρ]
        exact mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨γ₁, hγ₁, hP₁⟩ := hcases σ hy₁
    obtain ⟨γ₂, hγ₂, hP₂⟩ := hcases τ hy₂
    apply hneT
    rw [← hP₁, ← hP₂]
    apply hdisj γ₁ γ₂
    rw [hγ₁, ← hγ₂]
    exact mem_insert_self _ _
  have hunion : O.biUnion id = OB := by
    ext y
    simp only [mem_biUnion, id_eq, hmemO, OB, Set.Finite.mem_toFinset, mem_orbit_iff]
    constructor
    · rintro ⟨_, ⟨σ, rfl⟩, hy⟩
      rw [hP, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ⟨σ, rfl⟩
      · obtain ⟨ρ, hρ⟩ := mem_orbit_iff.mp hb'
        exact ⟨σ * ρ, by rw [mul_smul, hρ]⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ • P₀, ⟨σ, rfl⟩, by rw [hP]; exact mem_insert_self _ _⟩
  have hsum : OB.card = O.card * 2 := by
    rw [← hunion, card_biUnion hpair_disj]
    exact sum_const_nat htwo
  have hOB : OB.card = 2 * k :=
    (Set.ncard_eq_toFinset_card (orbit I b₀) (Set.toFinite _)).symm.trans hcard
  have hO : O.card = (orbit I P₀).ncard :=
    (Set.ncard_eq_toFinset_card (orbit I P₀) (Set.toFinite _)).symm
  change (orbit I P₀).ncard = k
  omega

set_option maxHeartbeats 1200000 in
private theorem small_inertia_element {n a b : ℕ}
    (ha3 : 3 ≤ a) (_hb0 : 0 < b) (hn : n + 2 = 2 ^ a * 3 ^ b)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n + 2) = (((n + 1 : ℕ) : 𝓞 L) + 1) * x i - ((n + 1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2 : ℤ)})] :
    ∃ g ∈ (toPermHom Gal(L/ℚ) A).range, g ≠ 1 ∧ g.support.card ≤ 2 ^ (a - 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  let m := 3 ^ b
  have h0 : Q ≠ ⊥ := over_ne 2 Q
  have h2 : V Q (2 : 𝓞 L) e := by simpa [e] using ram_exact (p := 2) Q
  have he0 : 0 < e := (exact_pos h2).mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  have hm_odd : ¬ 2 ∣ m := ((by decide : Odd 3).pow (n := b)).not_two_dvd_nat
  have hm_pos : 0 < m := by positivity
  have hfac : ((n + 2) * (n + 2 - 1)).factorization 2 = a := by
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    have hodd1 : ¬ 2 ∣ n + 1 := by
      have : 2 ∣ 2 ^ a * 3 ^ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      omega
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd1, add_zero, hn,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hm_odd, add_zero,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  have hx0 (i : A) : x i ∉ Q := by
    intro h
    have h' := Q.sub_mem (Ideal.mul_mem_left _ (((n + 1 : ℕ) : 𝓞 L) + 1) h)
      (Ideal.mem_of_dvd Q (dvd_pow_self _ (by omega : n + 2 ≠ 0)) h)
    rw [hr, sub_sub_cancel] at h'
    have h2dvd := (under_nat (p := 2) Q).mp h'
    have h2n : 2 ∣ 2 ^ a * 3 ^ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    omega
  have hval (i : A) : V Q (1 - x i) (multiplicity Q (Ideal.span {1 - x i})) :=
    exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  -- Outermost layer of G₀: single inertia orbit of size 2^(a-1)
  obtain ⟨b₀, hb_card, hb_mem⟩ := SunBinary.level_orbit (p := 2) le_rfl hfac hc x hx hu he hr
    (by omega : 0 < a - 1) (by omega : a - 1 < a) Q
  have hpow_simp : (if a - 1 = 0 then 2 - 2 else 2 ^ (a - 1) * (2 - 1)) = 2 ^ (a - 1) := by
    rw [if_neg (by omega)]; ring
  rw [hpow_simp] at hb_card hb_mem
  let w := multiplicity Q (Ideal.span {1 - x b₀})
  have hew : 2 ^ (a - 1) * w = e := (hb_mem b₀).mp (mem_orbit_self _)
  have hw0 : 0 < w := by
    by_contra! h
    have : w = 0 := by omega
    rw [this, mul_zero] at hew
    omega
  have h4w : 4 * w ≤ e := by
    have h2p : 4 ≤ 2 ^ (a - 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_right w h2p).trans hew.le
  -- Every root has v_Q(1 - x i) < e, and if not in orbit I b₀ then 2*w ∣ e + v_Q(1 - x i)
  have hord_lt (i : A) : multiplicity Q (Ideal.span {1 - x i}) < e := by
    by_cases hz : multiplicity Q (Ideal.span {1 - x i}) = 0
    · omega
    obtain ⟨r, hr_lt, hreq⟩ := SunBinary.root_order (p := 2) (by omega : 0 < a) he0
      le_rfl hfac rfl (hr i) (hval i) (Nat.pos_of_ne_zero hz)
    by_cases hr0 : r = 0
    · simp [hr0] at hreq; omega
    rw [if_neg hr0, show 2 - 1 = 1 by decide, mul_one] at hreq
    have h2r : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have hwi : 0 < multiplicity Q (Ideal.span {1 - x i}) := Nat.pos_of_ne_zero hz
    nlinarith
  have h2w_e : 2 * w ∣ e := by
    refine ⟨2 ^ (a - 2), ?_⟩
    rw [← hew, show a - 1 = (a - 2) + 1 by omega, pow_succ]
    ring
  have h2w_other (i : A) (hi : i ∉ orbit I b₀) :
      2 * w ∣ e + multiplicity Q (Ideal.span {1 - x i}) := by
    apply Nat.dvd_add h2w_e
    by_cases hz : multiplicity Q (Ideal.span {1 - x i}) = 0
    · simp [hz]
    obtain ⟨r, hr_lt, hreq⟩ := SunBinary.root_order (p := 2) (by omega : 0 < a) he0
      le_rfl hfac rfl (hr i) (hval i) (Nat.pos_of_ne_zero hz)
    by_cases hr0 : r = 0
    · simp [hr0] at hreq; omega
    rw [if_neg hr0, show 2 - 1 = 1 by decide, mul_one] at hreq
    have hne_top : r ≠ a - 1 := by
      intro hEq
      subst hEq
      exact hi ((hb_mem i).mpr hreq)
    have hr_le : r ≤ a - 2 := by omega
    refine ⟨2 ^ (a - 2 - r), ?_⟩
    have hmul : 2 ^ r * (2 * w * 2 ^ (a - 2 - r)) = 2 ^ r * multiplicity Q (Ideal.span {1 - x i}) := by
      rw [hreq, ← hew]
      have hexp : r + 1 + (a - 2 - r) = a - 1 := by omega
      calc 2 ^ r * (2 * w * 2 ^ (a - 2 - r))
          = (2 ^ r * 2 ^ 1 * 2 ^ (a - 2 - r)) * w := by ring
        _ = 2 ^ (r + 1 + (a - 2 - r)) * w := by rw [← pow_add, ← pow_add]
        _ = 2 ^ (a - 1) * w := by rw [hexp]
    exact (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ r) hmul).symm
  -- Unique nearest mate for every root via SunQuart.ball (l = 0)
  have hpair_all (i : A) : ∃ j : A, j ≠ i ∧
      V Q (x i - x j) (e + multiplicity Q (Ideal.span {1 - x i})) ∧
      (∀ k : A, k ≠ i → k ≠ j → 2 * multiplicity Q (Ideal.span {x i - x k}) ≤ e) ∧
      multiplicity Q (Ideal.span {1 - x j}) = multiplicity Q (Ideal.span {1 - x i}) := by
    obtain ⟨B, hiB, hcB, hprodB, hBmem, houtB, hsameB⟩ :=
      SunQuart.ball hc x hx hu hr hfac (by omega : 0 < a) rfl i (hval i) (hx0 i)
        (by simpa using hord_lt i)
    obtain ⟨j, hj⟩ := card_eq_one.mp (show (B.erase i).card = 1 by rw [card_erase_of_mem hiB, hcB]; decide)
    have hji : j ≠ i := (mem_erase.mp (show j ∈ B.erase i by rw [hj]; simp)).1
    have hjB : j ∈ B := mem_of_mem_erase (by rw [hj]; simp)
    rw [hj, prod_singleton, zero_add, one_mul] at hprodB
    refine ⟨j, hji, hprodB, ?_, hsameB j hjB⟩
    intro k hki hkj
    apply houtB k
    intro hkB
    have hke : k ∈ B.erase i := mem_erase.mpr ⟨hki, hkB⟩
    rw [hj, mem_singleton] at hke
    exact hkj hke
  choose mate hmate_ne hmate_val hmate_out hmate_ord using hpair_all
  -- Symmetry of mate: if e < 2 * v_Q(x i - x k) and k ≠ i, then k = mate i
  have hmate_eq_of_close {i k : A} (hki : k ≠ i)
      (hclose : e < 2 * multiplicity Q (Ideal.span {x i - x k})) : k = mate i := by
    by_contra hne
    have := hmate_out i k hki hne
    omega
  have hmate_symm (i : A) : mate (mate i) = i := by
    have hneg : V Q (x (mate i) - x i) (e + multiplicity Q (Ideal.span {1 - x i})) := by
      have h := hmate_val i
      constructor
      · simpa using (Q ^ _).neg_mem h.1
      · intro hh; exact h.2 (by simpa using (Q ^ _).neg_mem hh)
    have hord := exact_eq hneg
    symm
    apply hmate_eq_of_close (hmate_ne i).symm
    rw [hord]
    omega
  -- Inertia preserves mate
  have hmate_smul (σ : I) (i : A) : σ • mate i = mate (σ • i) := by
    have hne' : σ • mate i ≠ σ • i := fun h => hmate_ne i (MulAction.injective σ h)
    apply hmate_eq_of_close hne'
    have hsm := exact_smul σ (hmate_val i)
    rw [smul_sub, ← he, ← he] at hsm
    have hord := exact_eq hsm
    change multiplicity Q (Ideal.span {x (σ • i) - x (σ • mate i)}) = _ at hord
    rw [hord]
    omega
  -- Outermost pair P₀ = {b₀, b₀'} and its stabilizer U ≤ I
  let b₀' := mate b₀
  have hb₀_ne : b₀ ≠ b₀' := (hmate_ne b₀).symm
  have hb₀'_mem : b₀' ∈ orbit I b₀ := by
    apply (hb_mem b₀').mpr
    rw [hmate_ord b₀]
    exact hew
  let P₀ : Finset A := {b₀, b₀'}
  have horb_P₀ : (orbit I P₀).ncard = 2 ^ (a - 2) := by
    apply pair_orbit_card hb₀_ne hb₀'_mem
    · rw [hb_card, show a - 1 = (a - 2) + 1 by omega, pow_succ, mul_comm]
    · intro σ τ hmem
      rw [smul_finset_def, smul_finset_def]
      simp only [image_insert, image_singleton]
      rcases mem_insert.mp hmem with h1 | h2
      · have h1' : σ • b₀' = τ • b₀' := by
          dsimp [b₀']
          rw [hmate_smul, hmate_smul, h1]
        rw [h1, h1']
      · rw [mem_singleton] at h2
        have h2' : σ • b₀' = τ • b₀ := by
          dsimp [b₀']
          rw [hmate_smul, h2, ← hmate_smul, hmate_symm]
        rw [h2, h2', pair_comm]
  let U := MulAction.stabilizer I P₀
  have hU_fix_dvd : ∀ (z : 𝓞 L) (d : ℕ), (∀ σ : U, σ.val.val • z = z) → V Q z d → 2 * w ∣ d := by
    intro z d hz hzd
    apply SunTower.sub_order (p := 2) (C := P₀) (s := 2 ^ (a - 2)) (w := 2 * w)
      horb_P₀ ?_ (by positivity) (fun σ hσ => hz ⟨σ, hσ⟩) hzd
    change 2 ^ (a - 2) * (2 * w) = e
    rw [← hew, show a - 1 = (a - 2) + 1 by omega, pow_succ]
    ring
  -- Define θ = x b₀ * x b₀' and η = θ ^ m, fixed by U
  let θ : 𝓞 L := x b₀ * x b₀'
  let η : 𝓞 L := θ ^ m
  have hθ_fix (σ : U) : σ.val.val • θ = θ := by
    dsimp [θ]
    rw [smul_mul', ← he, ← he]
    have hst : σ.val • P₀ = P₀ := σ.prop
    have hb_in : σ.val • b₀ ∈ P₀ := by
      rw [← hst]; exact smul_mem_smul_finset (mem_insert_self b₀ _)
    have hb'_in : σ.val • b₀' ∈ P₀ := by
      rw [← hst]; exact smul_mem_smul_finset (mem_insert_of_mem (mem_singleton_self b₀'))
    have hne_s : σ.val • b₀ ≠ σ.val • b₀' := fun h => hb₀_ne (MulAction.injective σ.val h)
    rcases mem_insert.mp hb_in with h1 | h1 <;> rcases mem_insert.mp hb'_in with h2 | h2
    · exact (hne_s (h1.trans h2.symm)).elim
    · rw [mem_singleton] at h2
      change x (σ.val • b₀) * x (σ.val • b₀') = x b₀ * x b₀'
      rw [h1, h2]
    · rw [mem_singleton] at h1
      change x (σ.val • b₀) * x (σ.val • b₀') = x b₀ * x b₀'
      rw [h1, h2, mul_comm]
    · rw [mem_singleton] at h1 h2
      exact (hne_s (h1.trans h2.symm)).elim
  have hη_fix (σ : U) : σ.val.val • η = η := by
    dsimp [η]; rw [smul_pow', hθ_fix σ]
  -- V Q (η - 1) (2 * w)
  have h1θ : V Q (1 - θ) (2 * w) := by
    have hprod : V Q ((1 - x b₀) * (1 - x b₀')) (2 * w) := by
      have h1 := hval b₀
      have h2' := hval b₀'
      rw [hmate_ord b₀] at h2'
      simpa [two_mul, w] using exact_mul h1 h2' h0
    have hneg : V Q (-((1 - x b₀) * (1 - x b₀'))) (2 * w) := by
      constructor
      · exact (Q ^ _).neg_mem hprod.1
      · intro h; exact hprod.2 (by simpa using (Q ^ _).neg_mem h)
    have hdiff_mem : x b₀' - x b₀ ∈ Q ^ (e + w) := by
      have h := (hmate_val b₀).1
      simpa using (Q ^ (e + w)).neg_mem h
    have h2b' : (2 : 𝓞 L) * (1 - x b₀') ∈ Q ^ (e + w) := by
      have h2' := (hval b₀').1
      rw [hmate_ord b₀] at h2'
      exact ideal_mul h2.1 h2'
    apply v_transfer hneg
    rw [show 1 - θ - -((1 - x b₀) * (1 - x b₀')) = (x b₀' - x b₀) + 2 * (1 - x b₀') by dsimp [θ]; ring]
    exact (Q ^ (2 * w + 1)).add_mem (lower hdiff_mem (by omega)) (lower h2b' (by omega))
  have hθ1 : V Q (θ - 1) (2 * w) := by
    constructor
    · simpa using (Q ^ _).neg_mem h1θ.1
    · intro h; exact h1θ.2 (by simpa using (Q ^ _).neg_mem h)
  have hθ_unit : θ ∉ Q := fun h => hx0 b₀ ((hQ.isPrime.mem_or_mem h).resolve_right (hx0 b₀'))
  have hη1 : V Q (η - 1) (2 * w) := by
    have hgs : η - 1 = (θ - 1) * (∑ k ∈ range m, θ ^ k * (1 : 𝓞 L) ^ (m - 1 - k)) := by
      dsimp [η]; rw [mul_comm, geom_sum₂_mul, one_pow]
    rw [hgs]
    have hθ_q : θ - 1 ∈ Q := by simpa using lower hθ1.1 (by omega : 1 ≤ 2 * w)
    have hslope := SunLayer.slope (p := 2) (Q := Q) hm_odd hθ_unit hθ_q
    simpa [add_zero] using exact_mul hθ1 (unit hslope) h0
  have hη_unit : η ∉ Q := fun h => hθ_unit (hQ.isPrime.mem_of_pow_mem m h)
  -- η^(2^(a-1)) - 1 ∈ Q^(a*e + w) and η^(2^(a-2)) + 1 ∈ Q^((a-1)*e)
  have hη_high : η ^ (2 ^ (a - 1)) - 1 ∈ Q ^ (a * e + w) := by
    have hstep0 : x b₀ ^ 2 - θ ∈ Q ^ (e + w) := by
      rw [show x b₀ ^ 2 - θ = x b₀ * (x b₀ - x b₀') by dsimp [θ]; ring]
      exact (Q ^ (e + w)).mul_mem_left _ (hmate_val b₀).1
    have hstepm : (x b₀ ^ 2) ^ m - η ∈ Q ^ (e + w) := high_pow hstep0 m
    have hsq := high_sqpow hstepm h2.1 (by omega : e ≤ e + w) (a - 1)
    have hexp_x : ((x b₀ ^ 2) ^ m) ^ (2 ^ (a - 1)) = x b₀ ^ (n + 2) := by
      rw [← pow_mul, ← pow_mul, hn]
      congr 1
      have : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      calc 2 * (m * 2 ^ (a - 1)) = (2 * 2 ^ (a - 1)) * 3 ^ b := by dsimp [m]; ring
        _ = 2 ^ a * 3 ^ b := by rw [this]
    have hpow_idx : (a - 1) * e + (e + w) = a * e + w := by
      have : (a - 1) * e + e = a * e := by
        calc (a - 1) * e + e = (a - 1 + 1) * e := by ring
          _ = a * e := by rw [Nat.sub_add_cancel (by omega)]
      omega
    rw [hexp_x, hpow_idx] at hsq
    have hxb_eq : x b₀ ^ (n + 2) - 1 = ((n + 2 : ℕ) : 𝓞 L) * (x b₀ - 1) := by
      rw [hr b₀]; push_cast; ring
    have hn2_mem : ((n + 2 : ℕ) : 𝓞 L) ∈ Q ^ (a * e) := by
      rw [hn]; push_cast
      exact Ideal.mul_mem_right _ _ (exact_pow h2 h0 a).1
    have hxb_mem : x b₀ ^ (n + 2) - 1 ∈ Q ^ (a * e + w) := by
      rw [hxb_eq]
      have hsub1 : x b₀ - 1 ∈ Q ^ w := by simpa using (Q ^ w).neg_mem (hval b₀).1
      exact ideal_mul hn2_mem hsub1
    simpa using (Q ^ (a * e + w)).sub_mem hxb_mem hsq
  have hη_minus : V Q (η ^ (2 ^ (a - 2)) - 1) e := by
    have heq : 2 ^ (a - 2) * (2 * w) = e := by
      rw [← hew, show a - 1 = (a - 2) + 1 by omega, pow_succ]; ring
    have hfp := first_powers h0 h2 hη1 (by omega) (a - 2) heq.le
    rwa [heq] at hfp
  have hη_plus : η ^ (2 ^ (a - 2)) + 1 ∈ Q ^ ((a - 1) * e) := by
    apply div_high h0 hη_minus
    rw [show (η ^ (2 ^ (a - 2)) - 1) * (η ^ (2 ^ (a - 2)) + 1) = η ^ (2 ^ (a - 1)) - 1 by
      rw [mul_comm, ← sq_sub_sq, one_pow, ← pow_mul, ← pow_succ, show a - 2 + 1 = a - 1 by omega]]
    apply lower hη_high
    have : e + (a - 1) * e = a * e := by
      calc e + (a - 1) * e = (a - 1 + 1) * e := by ring
        _ = a * e := by rw [Nat.sub_add_cancel (by omega)]
    omega
  -- Every σ ∈ U stabilizes every pair {i, mate i}
  have hU_pair (σ : U) (i : A) : σ.val • i = i ∨ σ.val • i = mate i := by
    let y : 𝓞 L := (x i) ^ (2 * m)
    have hy_pow : y ^ (2 ^ (a - 1)) - 1 ∈ Q ^ (a * e) := by
      have hexp : y ^ (2 ^ (a - 1)) = x i ^ (n + 2) := by
        dsimp [y]; rw [← pow_mul, hn]
        congr 1
        have : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
        calc 2 * m * 2 ^ (a - 1) = (2 * 2 ^ (a - 1)) * 3 ^ b := by dsimp [m]; ring
          _ = 2 ^ a * 3 ^ b := by rw [this]
      rw [hexp, hr i, show (((n + 1 : ℕ) : 𝓞 L) + 1) * x i - ((n + 1 : ℕ) : 𝓞 L) - 1 =
          ((n + 2 : ℕ) : 𝓞 L) * (x i - 1) by push_cast; ring]
      have hn2_mem : ((n + 2 : ℕ) : 𝓞 L) ∈ Q ^ (a * e) := by
        rw [hn]; push_cast
        exact Ideal.mul_mem_right _ _ (exact_pow h2 h0 a).1
      exact Ideal.mul_mem_right _ _ hn2_mem
    obtain ⟨j, hj⟩ := descend_mod_e h0 h2 (a - 2) y η
      (by rwa [show a - 2 + 1 = a - 1 by omega, show a - 2 + 2 = a by omega])
      (by rwa [show a - 2 + 1 = a - 1 by omega])
    have hz_e : y * η ^ j - 1 ∈ Q ^ e := SunQuart.high rfl hj
    have hz_deep : σ.val.val • (y * η ^ j - 1) - (y * η ^ j - 1) ∈ Q ^ (e + 1) :=
      SunQuart.deeper rfl hz_e σ.val
    have hηj_fix : σ.val.val • η ^ j = η ^ j := by rw [smul_pow', hη_fix σ]
    rw [smul_sub, smul_one, smul_mul', hηj_fix,
      show σ.val.val • y * η ^ j - 1 - (y * η ^ j - 1) = η ^ j * (σ.val.val • y - y) by ring] at hz_deep
    have hηj_unit : η ^ j ∉ Q := fun h => hη_unit (hQ.isPrime.mem_of_pow_mem j h)
    have hy_deep : σ.val.val • y - y ∈ Q ^ (e + 1) := by
      have := div_high h0 (unit hηj_unit) (by simpa [zero_add] using hz_deep)
      exact this
    -- Cancel odd power m: σ(x i)^2 - (x i)^2 ∈ Q^(e+1)
    have hx_sq : (x (σ.val • i)) ^ 2 - (x i) ^ 2 ∈ Q ^ (e + 1) := by
      have hfactor : σ.val.val • y - y =
          ((x (σ.val • i)) ^ 2 - (x i) ^ 2) *
            (∑ k ∈ range m, ((x (σ.val • i)) ^ 2) ^ k * ((x i) ^ 2) ^ (m - 1 - k)) := by
        have hxσ : σ.val.val • x i = x (σ.val • i) := (he σ.val.val i).symm
        dsimp [y]
        rw [smul_pow', hxσ, pow_mul, pow_mul, mul_comm, geom_sum₂_mul]
      rw [hfactor] at hy_deep
      have hxi_s : x (σ.val • i) ∉ Q := hx0 (σ.val • i)
      have hxi_sq : (x (σ.val • i)) ^ 2 ∉ Q := fun h => hxi_s (hQ.isPrime.mem_of_pow_mem 2 h)
      have hsq_inQ : (x (σ.val • i)) ^ 2 - (x i) ^ 2 ∈ Q := by
        have hin : x (σ.val • i) - x i ∈ Q := by
          change x (σ.val.val • i) - x i ∈ Q
          rw [he]
          exact σ.val.prop (x i)
        rw [sq_sub_sq]; exact Ideal.mul_mem_left _ _ hin
      have hslope := SunLayer.slope (p := 2) (Q := Q) hm_odd hxi_sq hsq_inQ
      rw [mul_comm] at hy_deep
      exact div_high h0 (unit hslope) (by simpa [zero_add] using hy_deep)
    by_cases hfix : σ.val • i = i
    · exact Or.inl hfix
    right
    have hclose := high_half h0 (sub_ne_zero.mpr (hx.ne hfix)) hx_sq h2.1 he0
    have hsym : multiplicity Q (Ideal.span {x i - x (σ.val • i)}) =
        multiplicity Q (Ideal.span {x (σ.val • i) - x i}) := by
      have hord := exact_ord Q (sub_ne_zero.mpr (hx.ne hfix))
      apply exact_eq
      constructor
      · simpa using (Q ^ _).neg_mem hord.1
      · intro hh; exact hord.2 (by simpa using (Q ^ _).neg_mem hh)
    rw [← hsym] at hclose
    exact hmate_eq_of_close hfix hclose
  -- Action of U on pair differences z i = x i - x (mate i)
  let z (i : A) : 𝓞 L := x i - x (mate i)
  have hU_sign (i : A) : ∀ σ : U, σ.val.val • z i = z i ∨ σ.val.val • z i = -z i := by
    intro σ
    dsimp [z]
    rw [smul_sub, ← he, ← he]
    rcases hU_pair σ i with h1 | h1
    · left
      have h2' : σ.val • mate i = mate i := by rw [hmate_smul, h1]
      change x (σ.val • i) - x (σ.val • mate i) = x i - x (mate i)
      rw [h1, h2']
    · right
      have h2' : σ.val • mate i = i := by rw [hmate_smul, h1, hmate_symm]
      change x (σ.val • i) - x (σ.val • mate i) = -(x i - x (mate i))
      rw [h1, h2', neg_sub]
  have hU_fix_iff (i : A) (σ : U) : σ.val.val • z i = z i ↔ σ.val • i = i := by
    constructor
    · intro h
      rcases hU_pair σ i with h1 | h1
      · exact h1
      · exfalso
        have h2' : σ.val • mate i = i := by rw [hmate_smul, h1, hmate_symm]
        dsimp [z] at h
        rw [smul_sub, ← he, ← he] at h
        change x (σ.val • i) - x (σ.val • mate i) = x i - x (mate i) at h
        rw [h1, h2'] at h
        have h2z : (2 : 𝓞 L) * (x i - x (mate i)) = 0 := by linear_combination -h
        exact (exact_nz (hmate_val i)) ((mul_eq_zero.mp h2z).resolve_left (by norm_num))
    · intro h
      have h2' : σ.val • mate i = mate i := by rw [hmate_smul, h]
      dsimp [z]
      rw [smul_sub, ← he, ← he]
      change x (σ.val • i) - x (σ.val • mate i) = x i - x (mate i)
      rw [h, h2']
  -- Separate z b₀ (valuation e + w, not divisible by 2*w) from all i ∉ orbit I b₀
  let S := (orbit I b₀).toFinsetᶜ
  have hnd : ¬ 2 * w ∣ e + w := by
    intro h
    have hwd : 2 * w ∣ w := by
      have := Nat.dvd_sub h h2w_e
      simpa using this
    have := Nat.le_of_dvd hw0 hwd
    omega
  obtain ⟨σ, hσ_move, hσ_fix⟩ := separate_div (B := U) h0 hU_fix_dvd S z
    (fun i hi => ⟨e + multiplicity Q (Ideal.span {1 - x i}),
      h2w_other i (fun hm => (mem_compl.mp hi) (Set.mem_toFinset.mpr hm)), hmate_val i⟩)
    (fun i _ => hU_sign i)
    (hmate_val b₀) hnd (hU_sign b₀)
  let g := toPermHom Gal(L/ℚ) A σ.val.val
  have hgb : g b₀ ≠ b₀ := fun h => hσ_move ((hU_fix_iff b₀ σ).mpr h)
  have hsub : g.support ⊆ (orbit I b₀).toFinset := by
    intro i hi
    by_contra hnot
    have hiS : i ∈ S := mem_compl.mpr hnot
    exact mem_support.mp hi ((hU_fix_iff i σ).mp (hσ_fix i hiS))
  refine ⟨g, ⟨σ.val.val, rfl⟩, fun h => hgb (by rw [h]; rfl), ?_⟩
  exact (card_le_card hsub).trans (by rw [← Set.ncard_eq_toFinset_card', hb_card])

end LocalElement

section MainCycle
open Polynomial NumberField MulAction OeisA217785
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem mixed_cycle {n a b : ℕ} (ha : 3 ≤ a) (hb : 0 < b) (hn : n + 2 = 2 ^ a * 3 ^ b)
    (hp : (n + 1).Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ)))
    (hprim : let f := (polyS n).map (Int.castRingHom ℚ)
             let A := f.rootSet f.SplittingField
             IsPreprimitive (toPermHom f.Gal A).range A) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (toPermHom f.Gal A).range
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  have h8 : 8 ∣ n + 2 := by
    rw [hn]
    exact dvd_mul_of_dvd_left (show 2 ^ 3 ∣ 2 ^ a from pow_dvd_pow 2 ha) _
  have h3b : 3 ≤ 3 ^ b := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb
  have h2a : 8 ≤ 2 ^ a := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hn22 : 22 ≤ n := by nlinarith
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [P] using hQP
  obtain ⟨x, hx, he, hr, _, ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi1
    have ht : ∏ i, (1 - x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi1.symm)
    rw [ht, mul_zero] at ho
    exact (show ((n + 1 : ℕ) : 𝓞 L) * ((n + 2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n + 1) * (n + 2) ≠ 0 by positivity)) ho.symm
  obtain ⟨g, hg, hne, hsp⟩ := small_inertia_element ha hb hn hc x hx he hr hu Q
  obtain ⟨u, huG, hcy, hcard⟩ := SunNewton.neighbor_cycle (n := n) hp (by omega) (Or.inl (dvd_refl _))
  have hsixth : 6 * g.support.card ≤ Fintype.card A + 2 := by
    rw [hc, hn]
    have hpow2 : 2 * 2 ^ (a - 1) = 2 ^ a := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    calc 6 * g.support.card ≤ 6 * 2 ^ (a - 1) := by convert Nat.mul_le_mul_left 6 hsp
      _ = 3 * (2 * 2 ^ (a - 1)) := by ring
      _ = 3 * 2 ^ a := by rw [hpow2]
      _ = 2 ^ a * 3 := by ring
      _ ≤ 2 ^ a * 3 ^ b := Nat.mul_le_mul_left _ h3b
  have halt : alternatingGroup A ≤ G :=
    alternating_of_sixth (G := G) hprim huG hcy (by omega) (by omega) hg hne hsixth
  have hsign := SunBasic.sign_obstruction (by omega : 1 ≤ n)
    (even_iff_two_dvd.mpr (by omega)) (by
      rintro ⟨k, _, hk⟩
      have hd8 : 8 ∣ n := hk.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 8) k) (k + 1)
      omega)
  obtain ⟨v, hvG, hvcy⟩ := SunCycles.full_cycle halt (by omega) (fun _ => hsign)
  exact SunCycles.lift_cycle hvG hvcy

end MainCycle

end SunMixed

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R2_H2_R2_H3_R1.H2 := by
  intro n a b ha hb _ hn hp
  exact SunMixed.mixed_cycle ha hb hn hp
