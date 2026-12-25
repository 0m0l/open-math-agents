import OMAStatements.S_mo_30823
import Mathlib

namespace OMA_H_S
open MvPolynomial OMA.S_mo_30823

lemma key {R : Type*} [CommMonoid R] {α β : Type*} [DecidableEq α] [DecidableEq β] (z : α → β → R)
    (h : ∀ a b c d, z a b * z c d = z a d * z c b) :
    ∀ (N : ℕ) (s t : Multiset (α × β)), Multiset.card s = N → s.map Prod.fst = t.map Prod.fst →
      s.map Prod.snd = t.map Prod.snd →
      (s.map fun p => z p.1 p.2).prod = (t.map fun p => z p.1 p.2).prod := by
  intro N
  induction N with
  | zero =>
    intro s t hs h1 _
    rw [Multiset.card_eq_zero] at hs
    subst hs
    have : t = 0 := by simpa [eq_comm] using h1
    rw [this]
  | succ N ih =>
    intro s t hs h1 h2
    obtain ⟨⟨a, b⟩, hp⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card s)
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hp
    have hs' : Multiset.card s' = N := by simpa using hs
    simp only [Multiset.map_cons] at h1 h2
    by_cases hm : (a, b) ∈ t
    · obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hm
      simp only [Multiset.map_cons, Multiset.cons_inj_right] at h1 h2
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [ih s' t' hs' h1 h2]
    · have ha : a ∈ t.map Prod.fst := h1 ▸ Multiset.mem_cons_self _ _
      obtain ⟨⟨a1, b'⟩, hq, e⟩ := Multiset.mem_map.mp ha
      simp only at e; subst a1
      obtain ⟨t1, rfl⟩ := Multiset.exists_cons_of_mem hq
      have hb : b ∈ (Multiset.map Prod.snd ((a, b') ::ₘ t1)) := h2 ▸ Multiset.mem_cons_self _ _
      obtain ⟨⟨a', b1⟩, hr, e⟩ := Multiset.mem_map.mp hb
      simp only at e; subst b1
      have hr' : (a', b) ∈ t1 := by
        rcases Multiset.mem_cons.mp hr with h' | h'
        · exfalso; apply hm; rw [Prod.mk.injEq] at h'; rw [h'.2]; exact Multiset.mem_cons_self _ _
        · exact h'
      obtain ⟨t2, rfl⟩ := Multiset.exists_cons_of_mem hr'
      simp only [Multiset.map_cons, Multiset.cons_inj_right] at h1 h2
      rw [Multiset.cons_swap, Multiset.cons_inj_right] at h2
      have := ih s' ((a', b') ::ₘ t2) hs' (by simpa using h1) (by simpa [Function.id_def] using h2)
      simp only [Multiset.map_cons, Multiset.prod_cons] at this ⊢
      rw [this, ← mul_assoc, ← mul_assoc, h a b' a' b]

lemma part {R : Type*} [CommMonoid R] {α β : Type*} (h : α ⊕ β → R) (s : Multiset (α ⊕ β)) :
    (s.map h).prod = ((s.filterMap Sum.getLeft?).map fun a => h (Sum.inl a)).prod *
      ((s.filterMap Sum.getRight?).map fun b => h (Sum.inr b)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    cases a with
    | inl a =>
      rw [Multiset.filterMap_cons_some Sum.getLeft? (Sum.inl a) s (b := a) rfl,
        Multiset.filterMap_cons_none (f := Sum.getRight?) (Sum.inl a) s rfl]
      simp [ih, mul_assoc]
    | inr a =>
      rw [Multiset.filterMap_cons_some Sum.getRight? (Sum.inr a) s (b := a) rfl,
        Multiset.filterMap_cons_none (f := Sum.getLeft?) (Sum.inr a) s rfl]
      simp [ih, mul_left_comm]

lemma mono {σ k : Type*} [CommRing k] (d : σ →₀ ℕ) :
    ((Finsupp.toMultiset d).map fun v => (X v : MvPolynomial σ k)).prod = monomial d 1 := by
  classical
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index
    (by simp) (by intros; simp [pow_add]), monomial_eq]
  simp

lemma fl {α β : Type*} (s : Multiset α) : (s.map Sum.inl).filterMap (Sum.getLeft? : α ⊕ β → Option α) = s ∧
    (s.map Sum.inl).filterMap (Sum.getRight? : α ⊕ β → Option β) = 0 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.filterMap_cons_some Sum.getLeft? (Sum.inl a) _ (b := a) rfl,
      Multiset.filterMap_cons_none (f := Sum.getRight?) (Sum.inl a) _ rfl, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

lemma fr {α β : Type*} (s : Multiset β) : (s.map Sum.inr).filterMap (Sum.getRight? : α ⊕ β → Option β) = s ∧
    (s.map Sum.inr).filterMap (Sum.getLeft? : α ⊕ β → Option α) = 0 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.filterMap_cons_some Sum.getRight? (Sum.inr a) _ (b := a) rfl,
      Multiset.filterMap_cons_none (f := Sum.getLeft?) (Sum.inr a) _ rfl, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

variable {k : Type*} [CommRing k] {m n : ℕ}

noncomputable def cl (d : Fin m ⊕ Fin n →₀ ℕ) := (Finsupp.toMultiset d).filterMap Sum.getLeft?
noncomputable def cr (d : Fin m ⊕ Fin n →₀ ℕ) := (Finsupp.toMultiset d).filterMap Sum.getRight?

noncomputable def zp (xs : List (Fin m)) (ys : List (Fin n)) : MvPolynomial (Fin m × Fin n) k :=
  ((xs.zip ys).map X).prod

noncomputable def T (d : Fin m ⊕ Fin n →₀ ℕ) : MvPolynomial (Fin m × Fin n) k :=
  if (cl d).toList.length = (cr d).toList.length then zp (cl d).toList (cr d).toList else 0

noncomputable def τ : MvPolynomial (Fin m ⊕ Fin n) k →ₗ[k] MvPolynomial (Fin m × Fin n) k :=
  (basisMonomials (Fin m ⊕ Fin n) k).constr k T

lemma τm (d : Fin m ⊕ Fin n →₀ ℕ) : τ (monomial d (1:k)) = T d := by
  have := (basisMonomials (Fin m ⊕ Fin n) k).constr_basis k (T (k := k)) d
  simpa [τ, coe_basisMonomials] using this

lemma σz (xs : List (Fin m)) (ys : List (Fin n)) (h : xs.length = ys.length) :
    segreMap k m n (zp xs ys) = (xs.map fun a => X (Sum.inl a)).prod * (ys.map fun b => X (Sum.inr b)).prod := by
  have e : segreMap k m n (zp xs ys) = ((xs.zip ys).map fun p => X (Sum.inl p.1) * X (Sum.inr p.2)).prod := by
    simp [zp, map_list_prod, segreMap, Function.comp_def]
  rw [e, List.prod_map_mul]
  congr 1
  · conv_rhs => rw [← List.map_fst_zip (l₁ := xs) (l₂ := ys) h.le]
    rw [List.map_map]; rfl
  · conv_rhs => rw [← List.map_snd_zip (l₁ := xs) (l₂ := ys) h.ge]
    rw [List.map_map]; rfl

lemma monoxy (d : Fin m ⊕ Fin n →₀ ℕ) : (monomial d (1:k)) =
    ((cl d).toList.map fun a => X (Sum.inl a)).prod * ((cr d).toList.map fun b => X (Sum.inr b)).prod := by
  rw [← mono, part]
  simp only [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, cl, cr]

lemma στ (F : MvPolynomial (Fin m × Fin n) k) :
    F - τ (segreMap k m n F) ∈ Ideal.span { g | ∃ i₁ i₂ j₁ j₂, g = segreMinor k m n i₁ i₂ j₁ j₂ } := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]; exact add_mem hp hq
  | monomial e c =>
    have hc : monomial e c = c • monomial e (1:k) := by simp [smul_monomial]
    rw [hc, map_smul, map_smul, ← smul_sub]
    apply Submodule.smul_of_tower_mem
    rw [← mono]
    generalize Finsupp.toMultiset e = s
    set M : Multiset (Fin m ⊕ Fin n) := (s.map Prod.fst).map Sum.inl + (s.map Prod.snd).map Sum.inr with hM
    set d := Multiset.toFinsupp M with hd
    have hdM : Finsupp.toMultiset d = M := by rw [hd]; exact Multiset.toFinsupp_toMultiset M
    have h1 : segreMap k m n (s.map fun v => X v).prod = monomial d 1 := by
      rw [← mono, hdM, hM, map_multiset_prod, Multiset.map_map, Multiset.map_add, Multiset.prod_add]
      simp only [Multiset.map_map]
      rw [← Multiset.prod_map_mul]
      congr 1
      apply Multiset.map_congr rfl
      intro p _
      simp [segreMap]
    have l1 : cl d = s.map Prod.fst := by
      unfold cl; rw [hdM, hM, Multiset.filterMap_add, (fl _).1, (fr _).2, add_zero]
    have l2 : cr d = s.map Prod.snd := by
      unfold cr; rw [hdM, hM, Multiset.filterMap_add, (fl _).2, (fr _).1, zero_add]
    have hl : (cl d).toList.length = (cr d).toList.length := by simp [l1, l2]
    rw [h1, τm, T, if_pos hl, ← Ideal.Quotient.eq]
    unfold zp
    rw [map_list_prod, List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, map_multiset_prod, Multiset.map_map]
    refine key (fun a b => Ideal.Quotient.mk _ (X (a, b))) ?_ _ s _ rfl ?_ ?_
    · intro a b c d'
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨a, c, b, d', rfl⟩
    · rw [Multiset.map_coe, List.map_fst_zip hl.le, Multiset.coe_toList, l1]
    · rw [Multiset.map_coe, List.map_snd_zip hl.ge, Multiset.coe_toList, l2]

lemma zl {D : ℕ} (f : MvPolynomial (Fin m) k) (hf : f.IsHomogeneous D) (α : Fin D → Fin n) :
    segreMap k m n (zLiftX f α) = (∏ r, X (Sum.inr (α r))) * rename Sum.inl f ∧ (zLiftX f α).IsHomogeneous D := by
  have hlen : ∀ d ∈ f.support, (d.sum fun i e => Multiset.replicate e i).toList.length = D ∧
      (d.sum fun i e => Multiset.replicate e i) = Finsupp.toMultiset d := by
    intro d hd
    have e : (d.sum fun i e => Multiset.replicate e i) = Finsupp.toMultiset d := by
      rw [Finsupp.toMultiset_apply]; simp [Multiset.nsmul_singleton]
    refine ⟨?_, e⟩
    rw [e, Multiset.length_toList, Finsupp.card_toMultiset]
    have := hf (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply] at this
    simpa [Function.id_def] using this
  constructor
  · conv_rhs => rw [f.as_sum]
    rw [zLiftX, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨h1, h2⟩ := hlen d hd
    simp only [dif_pos h1, map_mul, map_prod]
    have e1 : segreMap k m n (C (coeff d f)) = C (coeff d f) := (segreMap k m n).commutes _
    have e2 : ∀ p, segreMap k m n (X p) = X (Sum.inl p.1) * X (Sum.inr p.2) := fun p => by simp [segreMap]
    simp only [e1, e2, Finset.prod_mul_distrib]
    have e3 : ∀ (L : List (Fin m)) (h : L.length = D),
        (∏ r : Fin D, (X (Sum.inl (L.get (r.cast h.symm))) : MvPolynomial (Fin m ⊕ Fin n) k)) =
        (L.map fun a => X (Sum.inl a)).prod := by
      intro L h; subst h
      rw [← Fin.prod_univ_fun_getElem]; rfl
    rw [e3 _ h1, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, h2]
    have e4 : ((Finsupp.toMultiset d).map fun a => (X (Sum.inl a) : MvPolynomial (Fin m ⊕ Fin n) k)).prod
        = rename Sum.inl (monomial d (1:k)) := by
      rw [← mono, map_multiset_prod, Multiset.map_map]; simp [Function.comp_def]
    have e5 : (monomial d (coeff d f)) = C (coeff d f) * monomial d 1 := by rw [C_mul_monomial, mul_one]
    rw [e4, e5, map_mul, rename_C]; ring
  · rw [zLiftX]
    refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    obtain ⟨h1, _⟩ := hlen d hd
    simp only [dif_pos h1]
    refine IsHomogeneous.C_mul ?_ _
    have := IsHomogeneous.prod (Finset.univ : Finset (Fin D))
      (fun r => (X ((d.sum fun i e => Multiset.replicate e i).toList.get (r.cast h1.symm), α r) : MvPolynomial (Fin m × Fin n) k))
      (fun _ => 1) (fun _ _ => isHomogeneous_X _ _)
    simpa using this

lemma clcr (a : Fin m →₀ ℕ) (w : Fin m ⊕ Fin n →₀ ℕ) :
    cl (a.mapDomain Sum.inl + w) = Finsupp.toMultiset a + cl w ∧ cr (a.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin n) + w) = cr w := by
  unfold cl cr
  rw [map_add, ← Finsupp.toMultiset_map, Multiset.filterMap_add, Multiset.filterMap_add,
    (fl _).1, (fl _).2, zero_add]
  exact ⟨rfl, rfl⟩

lemma gen (K : Ideal (MvPolynomial (Fin m × Fin n) k))
    (hK : ∀ F, F - τ (segreMap k m n F) ∈ K) (g : MvPolynomial (Fin m ⊕ Fin n) k) (a b : ℕ)
    (hg : ∀ v ∈ g.support, (cl v).card = a ∧ (cr v).card = b)
    (H : ∀ u : Fin m ⊕ Fin n →₀ ℕ, (cl u).card + a = (cr u).card + b →
      ∃ F ∈ K, segreMap k m n F = monomial u 1 * g)
    (q : MvPolynomial (Fin m ⊕ Fin n) k) : τ (q * g) ∈ K := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add]; exact add_mem hp hq
  | monomial u c =>
    have hc : monomial u c = c • monomial u (1:k) := by simp [smul_monomial]
    rw [hc, smul_mul_assoc, map_smul]
    apply Submodule.smul_of_tower_mem
    by_cases h : (cl u).card + a = (cr u).card + b
    · obtain ⟨F, hF, e⟩ := H u h
      rw [← e]
      have := K.sub_mem hF (hK F)
      simpa using this
    · have : τ (monomial u 1 * g) = 0 := by
        conv_lhs => rw [g.as_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun v hv => ?_
        have e : monomial u (1:k) * monomial v (coeff v g) = coeff v g • monomial (u+v) 1 := by
          rw [monomial_mul, smul_monomial]; simp
        rw [e, map_smul, τm, T, if_neg, smul_zero]
        have h1 : cl (u+v) = cl u + cl v := by simp [cl, Multiset.filterMap_add]
        have h2 : cr (u+v) = cr u + cr v := by simp [cr, Multiset.filterMap_add]
        rw [Multiset.length_toList, Multiset.length_toList, h1, h2, Multiset.card_add, Multiset.card_add,
          (hg v hv).1, (hg v hv).2]
        exact h
      rw [this]; exact K.zero_mem

end OMA_H_S

open MvPolynomial OMA.S_mo_30823 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_30823.main := by
  classical
  intro k _ m n s t dI f dA A hf hA K J σ
  have hMK : Ideal.span { g | ∃ i₁ i₂ j₁ j₂, g = segreMinor k m n i₁ i₂ j₁ j₂ } ≤ K :=
    Ideal.span_mono (fun x hx => Or.inl (Or.inl (Or.inl hx)))
  have hτ : ∀ F, F - τ (segreMap k m n F) ∈ K := fun F => hMK (στ F)
  have hf0 : ∀ l j, dA l = 0 → A l j = C (coeff 0 (A l j)) := by
    intro l j h
    have := hA l j
    rw [h] at this
    exact totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr this)
  have σX : ∀ i j, segreMap k m n (X (i,j)) = X (Sum.inl i) * X (Sum.inr j) := fun i j => by simp [segreMap]
  have σC : ∀ c, segreMap k m n (C c) = C c := fun c => (segreMap k m n).commutes c
  have r0 : ∀ l i, dA l = 0 → segreMap k m n (∑ j, C (coeff 0 (A l j)) * X (i, j)) =
      X (Sum.inl i) * ∑ j, rename Sum.inl (A l j) * X (Sum.inr j) := by
    intro l i h
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [hf0 l j h]
    rw [map_mul, σC, σX, rename_C]; ring
  have r1 : ∀ l (β : Fin (dA l - 1) → Fin n), 1 ≤ dA l →
      segreMap k m n (∑ j, zLiftX (D := dA l) (A l j)
        (fun r => if hr : r.1 = 0 then j else β ⟨r.1 - 1, by omega⟩)) =
      (∏ r, X (Sum.inr (β r))) * ∑ j, rename Sum.inl (A l j) * X (Sum.inr j) := by
    intro l β h
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(zl _ (hA l j) _).1]
    have : ∀ (D : ℕ) (hD : 1 ≤ D) (β : Fin (D-1) → Fin n),
        (∏ r : Fin D, (X (Sum.inr (if hr : r.1 = 0 then j else β ⟨r.1 - 1, by omega⟩)) : MvPolynomial (Fin m ⊕ Fin n) k))
        = X (Sum.inr j) * ∏ r, X (Sum.inr (β r)) := by
      intro D hD β
      obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D-1, by omega⟩
      rw [Fin.prod_univ_succ]
      simp

    rw [this _ h]; ring
  have hker : K = RingHom.ker (((Ideal.Quotient.mkₐ k J).comp σ).toRingHom) := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      intro g hg
      change Ideal.Quotient.mk J (segreMap k m n g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have J1 : ∀ p, rename Sum.inl (f p) ∈ J := fun p => Ideal.subset_span (Or.inl ⟨p, rfl⟩)
      have J2 : ∀ l, (∑ j, rename Sum.inl (A l j) * X (Sum.inr j)) ∈ J :=
        fun l => Ideal.subset_span (Or.inr ⟨l, rfl⟩)
      rcases hg with ((⟨a, b, c, d, rfl⟩ | ⟨p, α, rfl⟩) | ⟨l, i, h, rfl⟩) | ⟨l, β, h, rfl⟩
      · have : segreMap k m n (segreMinor k m n a b c d) = 0 := by
          simp only [segreMinor, map_sub, map_mul, σX]; ring
        rw [this]; exact J.zero_mem
      · rw [(zl _ (hf p) _).1]; exact J.mul_mem_left _ (J1 p)
      · rw [r0 l i h]; exact J.mul_mem_left _ (J2 l)
      · rw [r1 l β h]; exact J.mul_mem_left _ (J2 l)
    · intro F hF
      have hF' : segreMap k m n F ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hF
      have main : ∀ h ∈ J, ∀ q, τ (q * h) ∈ K := by
        intro h hh
        refine Submodule.span_induction (p := fun h _ => ∀ q, τ (q * h) ∈ K) ?_ ?_ ?_ ?_ hh
        · rintro g (⟨p, rfl⟩ | ⟨l, rfl⟩) q
          · refine gen K hτ _ (dI p) 0 ?_ ?_ q
            · intro v hv
              rw [support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hv
              obtain ⟨d, hd, rfl⟩ := hv
              have := clcr (n := n) d 0
              rw [add_zero] at this
              rw [this.1, this.2]
              have h2 := hf p (mem_support_iff.mp hd)
              rw [Finsupp.weight_apply] at h2
              simp [cl, cr, Finsupp.card_toMultiset]
              simpa [Function.id_def] using h2
            · intro u hu
              have hlen : dI p ≤ (cr u).toList.length := by rw [Multiset.length_toList]; omega
              have ht : ((cr u).toList.take (dI p)).length = dI p := by rw [List.length_take]; omega
              let α : Fin (dI p) → Fin n := fun r => ((cr u).toList.take (dI p)).get (r.cast ht.symm)
              have hl : (cl u).toList.length = ((cr u).toList.drop (dI p)).length := by
                rw [List.length_drop, Multiset.length_toList, Multiset.length_toList]; omega
              refine ⟨zp (cl u).toList ((cr u).toList.drop (dI p)) * zLiftX (f p) α, ?_, ?_⟩
              · exact K.mul_mem_left _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨p, α, rfl⟩))))
              · have e3 : ∀ (L : List (Fin n)) (D : ℕ) (h : L.length = D),
                    (∏ r : Fin D, (X (Sum.inr (L.get (r.cast h.symm))) : MvPolynomial (Fin m ⊕ Fin n) k)) =
                    (L.map fun a => X (Sum.inr a)).prod := by
                  intro L D h; subst h
                  rw [← Fin.prod_univ_fun_getElem]; rfl
                have e4 : (∏ r, (X (Sum.inr (α r)) : MvPolynomial (Fin m ⊕ Fin n) k)) =
                    (((cr u).toList.take (dI p)).map fun a => X (Sum.inr a)).prod := e3 _ _ ht
                rw [map_mul, σz _ _ hl, (zl _ (hf p) _).1, e4, monoxy u]
                conv_rhs => rw [← List.take_append_drop (dI p) (cr u).toList]
                rw [List.map_append, List.prod_append]; ring
          · refine gen K hτ _ (dA l) 1 ?_ ?_ q
            · intro v hv
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (support_sum hv)
              rw [mul_comm] at hj
              rw [support_X_mul, Finset.mem_map] at hj
              obtain ⟨w, hw, rfl⟩ := hj
              rw [support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hw
              obtain ⟨d, hd, rfl⟩ := hw
              rw [addLeftEmbedding_apply, add_comm]
              have := clcr (n := n) d (Finsupp.single (Sum.inr j) 1)
              rw [this.1, this.2]
              have h2 := hA l j (mem_support_iff.mp hd)
              rw [Finsupp.weight_apply] at h2
              have c1 : cl (Finsupp.single (Sum.inr j : Fin m ⊕ Fin n) 1) = 0 := by
                simp [cl, Finsupp.toMultiset_single]
                exact Multiset.filterMap_cons_none _ _ rfl
              have c2 : cr (Finsupp.single (Sum.inr j : Fin m ⊕ Fin n) 1) = {j} := by
                simp [cr, Finsupp.toMultiset_single]
                exact Multiset.filterMap_cons_some _ _ _ rfl
              rw [c1, c2]
              simp [Finsupp.card_toMultiset]
              simpa [Function.id_def] using h2
            · intro u hu
              by_cases h0 : dA l = 0
              · have hlen : (cl u).toList.length = (cr u).toList.length + 1 := by
                  rw [Multiset.length_toList, Multiset.length_toList]; omega
                obtain ⟨i, L, hL⟩ : ∃ i L, (cl u).toList = i :: L := by
                  cases hc : (cl u).toList with
                  | nil => rw [hc] at hlen; simp at hlen
                  | cons i L => exact ⟨i, L, rfl⟩
                have hl : L.length = (cr u).toList.length := by rw [hL] at hlen; simpa using hlen
                refine ⟨zp L (cr u).toList * ∑ j, C (coeff 0 (A l j)) * X (i, j), ?_, ?_⟩
                · exact K.mul_mem_left _ (Ideal.subset_span (Or.inl (Or.inr ⟨l, i, h0, rfl⟩)))
                · rw [map_mul, σz _ _ hl, r0 l i h0, monoxy u, hL, List.map_cons, List.prod_cons]; ring
              · have h1 : 1 ≤ dA l := by omega
                have hlen : dA l - 1 ≤ (cr u).toList.length := by rw [Multiset.length_toList]; omega
                have ht : ((cr u).toList.take (dA l - 1)).length = dA l - 1 := by rw [List.length_take]; omega
                let β : Fin (dA l - 1) → Fin n := fun r => ((cr u).toList.take (dA l - 1)).get (r.cast ht.symm)
                have hl : (cl u).toList.length = ((cr u).toList.drop (dA l - 1)).length := by
                  rw [List.length_drop, Multiset.length_toList, Multiset.length_toList]; omega
                refine ⟨zp (cl u).toList ((cr u).toList.drop (dA l - 1)) * ∑ j, zLiftX (D := dA l) (A l j)
                  (fun r => if hr : r.1 = 0 then j else β ⟨r.1 - 1, by omega⟩), ?_, ?_⟩
                · exact K.mul_mem_left _ (Ideal.subset_span (Or.inr ⟨l, β, h1, rfl⟩))
                · have e3 : ∀ (L : List (Fin n)) (D : ℕ) (h : L.length = D),
                      (∏ r : Fin D, (X (Sum.inr (L.get (r.cast h.symm))) : MvPolynomial (Fin m ⊕ Fin n) k)) =
                      (L.map fun a => X (Sum.inr a)).prod := by
                    intro L D h; subst h
                    rw [← Fin.prod_univ_fun_getElem]; rfl
                  have e4 : (∏ r, (X (Sum.inr (β r)) : MvPolynomial (Fin m ⊕ Fin n) k)) =
                      (((cr u).toList.take (dA l - 1)).map fun a => X (Sum.inr a)).prod := e3 _ _ ht
                  rw [map_mul, σz _ _ hl, r1 l β h1, e4, monoxy u]
                  conv_rhs => rw [← List.take_append_drop (dA l - 1) (cr u).toList]
                  rw [List.map_append, List.prod_append]; ring
        · intro q; simp
        · intro x y _ _ hx hy q; rw [mul_add, map_add]; exact add_mem (hx q) (hy q)
        · intro a x _ hx q; rw [smul_eq_mul, ← mul_assoc]; exact hx _
      have := main _ hF' 1
      rw [one_mul] at this
      simpa using K.add_mem (hτ F) this
  have surj : ∀ (D : ℕ) (g : MvPolynomial (Fin m ⊕ Fin n) k), IsBihom g D D →
      ∃ F : MvPolynomial (Fin m × Fin n) k, F.IsHomogeneous D ∧ σ F = g := by
    intro D g hg
    have cnt : ∀ d : Fin m ⊕ Fin n →₀ ℕ,
        (cl d).card = (d.sum fun v e => match v with | Sum.inl _ => e | Sum.inr _ => 0) ∧
        (cr d).card = (d.sum fun v e => match v with | Sum.inl _ => 0 | Sum.inr _ => e) := by
      intro d
      induction d using Finsupp.induction with
      | zero => simp [cl, cr]
      | single_add a b d _ _ ih =>
        have h1 : cl (Finsupp.single a b + d) = cl (Finsupp.single a b) + cl d := by simp [cl, Multiset.filterMap_add]
        have h2 : cr (Finsupp.single a b + d) = cr (Finsupp.single a b) + cr d := by simp [cr, Multiset.filterMap_add]
        rw [h1, h2, Multiset.card_add, Multiset.card_add, ih.1, ih.2,
          Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v e₁ e₂ => by cases v <;> rfl),
          Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v e₁ e₂ => by cases v <;> rfl),
          Finsupp.sum_single_index (by cases a <;> rfl), Finsupp.sum_single_index (by cases a <;> rfl)]
        have s1 : ∀ (x : Fin m ⊕ Fin n) (c : ℕ), (cl (Finsupp.single x c)).card = (match x with | Sum.inl _ => c | Sum.inr _ => 0)
            ∧ (cr (Finsupp.single x c)).card = (match x with | Sum.inl _ => 0 | Sum.inr _ => c) := by
          intro x c
          unfold cl cr
          rw [Finsupp.toMultiset_single, Multiset.nsmul_singleton]
          induction c with
          | zero => cases x <;> simp
          | succ c ih =>
            rw [Multiset.replicate_succ]
            cases x with
            | inl x =>
              rw [Multiset.filterMap_cons_some Sum.getLeft? (Sum.inl x) _ (b := x) rfl,
                Multiset.filterMap_cons_none (f := Sum.getRight?) (Sum.inl x) _ rfl]
              simpa using ih
            | inr x =>
              rw [Multiset.filterMap_cons_some Sum.getRight? (Sum.inr x) _ (b := x) rfl,
                Multiset.filterMap_cons_none (f := Sum.getLeft?) (Sum.inr x) _ rfl]
              simpa using ih
        rw [(s1 a b).1, (s1 a b).2]
        exact ⟨rfl, rfl⟩
    have each : ∀ d ∈ g.support, (cl d).toList.length = D ∧ (cr d).toList.length = D := by
      intro d hd
      rw [Multiset.length_toList, Multiset.length_toList, (cnt d).1, (cnt d).2]
      exact hg d hd
    refine ⟨∑ d ∈ g.support, C (coeff d g) * zp (cl d).toList (cr d).toList, ?_, ?_⟩
    · refine IsHomogeneous.sum _ _ _ fun d hd => IsHomogeneous.C_mul ?_ _
      have hz : ∀ L : List (Fin m × Fin n), (L.map fun p => (X p : MvPolynomial (Fin m × Fin n) k)).prod.IsHomogeneous L.length := by
        intro L
        induction L with
        | nil => exact isHomogeneous_one _ _
        | cons a L ih =>
          rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
          exact (isHomogeneous_X _ _).mul ih
      have := hz ((cl d).toList.zip (cr d).toList)
      rw [List.length_zip, (each d hd).1, (each d hd).2, min_self] at this
      exact this
    · change segreMap k m n _ = g
      conv_rhs => rw [g.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [map_mul, σC, σz _ _ (by rw [(each d hd).1, (each d hd).2]), ← monoxy, C_mul_monomial, mul_one]
  refine ⟨?_, hker, surj, ?_⟩
  · letI := MvPolynomial.gradedAlgebra (σ := Fin m × Fin n) (R := k)
    have hh : Ideal.IsHomogeneous (homogeneousSubmodule (Fin m × Fin n) k) K := by
      refine Ideal.homogeneous_span _ _ ?_
      rintro g (((⟨a, b, c, d, rfl⟩ | ⟨p, α, rfl⟩) | ⟨l, i, h, rfl⟩) | ⟨l, β, h, rfl⟩)
      · refine ⟨2, ?_⟩
        rw [mem_homogeneousSubmodule]
        exact ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
      · exact ⟨dI p, (zl _ (hf p) _).2⟩
      · exact ⟨1, IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.C_mul (isHomogeneous_X _ _) _⟩
      · exact ⟨dA l, IsHomogeneous.sum _ _ _ fun j _ => (zl _ (hA l j) _).2⟩
    intro g hg D
    have := hh D hg
    rwa [← decomposition.decompose'_apply]
  · intro i j
    let φ : (MvPolynomial (Fin m × Fin n) k ⧸ K) →ₐ[k] (MvPolynomial (Fin m ⊕ Fin n) k ⧸ J) :=
      Ideal.Quotient.liftₐ K ((Ideal.Quotient.mkₐ k J).comp σ) (fun a ha => by rw [hker] at ha; exact ha)
    have φm : ∀ g, φ (Ideal.Quotient.mk K g) = Ideal.Quotient.mk J (σ g) := fun g => rfl
    have φi : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Ideal.Quotient.eq_zero_iff_mem, hker]
      exact ha
    have φx : φ (Ideal.Quotient.mk K (X (i,j))) = Ideal.Quotient.mk J (X (Sum.inl i) * X (Sum.inr j)) := by
      rw [φm]; exact congrArg _ (σX i j)
    have hle : Submonoid.powers (Ideal.Quotient.mk K (X (i,j))) ≤
        (Submonoid.powers (Ideal.Quotient.mk J (X (Sum.inl i) * X (Sum.inr j)))).comap φ.toRingHom := by
      rintro _ ⟨D, rfl⟩
      exact ⟨D, by simp [← φx]⟩
    let ψ : Localization.Away (Ideal.Quotient.mk K (X (i,j))) →+*
        Localization.Away (Ideal.Quotient.mk J (X (Sum.inl i) * X (Sum.inr j))) :=
      IsLocalization.map _ φ.toRingHom hle
    have ψi : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      obtain ⟨x, ⟨_, D, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (Ideal.Quotient.mk K (X (i,j)))) w
      simp only [ψ, IsLocalization.map_mk'] at hw
      rw [IsLocalization.mk'_eq_zero_iff] at hw ⊢
      obtain ⟨⟨_, E, rfl⟩, hc⟩ := hw
      refine ⟨⟨_, E, rfl⟩, φi ?_⟩
      rw [map_mul, map_pow, map_zero, φx]
      exact hc
    have ψm : ∀ (D : ℕ) (g : MvPolynomial (Fin m × Fin n) k),
        ψ (Localization.mk (Ideal.Quotient.mk K g)
          ⟨(Ideal.Quotient.mk K (X (i, j))) ^ D, (Submonoid.mem_powers_iff _ _).mpr ⟨D, rfl⟩⟩) =
        Localization.mk (Ideal.Quotient.mk J (σ g))
          ⟨(Ideal.Quotient.mk J (X (Sum.inl i) * X (Sum.inr j))) ^ D, (Submonoid.mem_powers_iff _ _).mpr ⟨D, rfl⟩⟩ := by
      intro D g
      rw [Localization.mk_eq_mk', Localization.mk_eq_mk']
      simp only [ψ, IsLocalization.map_mk']
      congr 1
      exact Subtype.ext (by simp [← φx])
    have ψk : ∀ c : k, ψ (algebraMap k _ c) = algebraMap k _ c := by
      intro c
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin m × Fin n) k ⧸ K) (Localization.Away (Ideal.Quotient.mk K (X (i,j)))),
        IsScalarTower.algebraMap_apply k (MvPolynomial (Fin m ⊕ Fin n) k ⧸ J) (Localization.Away (Ideal.Quotient.mk J (X (Sum.inl i) * X (Sum.inr j))))]
      simp only [ψ, IsLocalization.map_eq]
      congr 1
      exact φ.commutes c
    have into : ∀ w ∈ chartB K i j, ψ w ∈ chartR J i j := by
      rintro _ ⟨D, g, hg, rfl⟩
      refine ⟨D, σ g, ?_, ψm D g⟩
      have hb : ∀ d ∈ (σ g).support, (d.sum fun v e => match v with | Sum.inl _ => e | Sum.inr _ => 0) = D ∧
          (d.sum fun v e => match v with | Sum.inl _ => 0 | Sum.inr _ => e) = D := by
        intro d hd
        have e : σ g = ∑ x ∈ g.support, C (coeff x g) * segreMap k m n (monomial x 1) := by
          conv_lhs => rw [g.as_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← σC, ← map_mul, C_mul_monomial, mul_one]
        rw [e] at hd
        obtain ⟨x, hx, hx'⟩ := Finset.mem_biUnion.mp (support_sum hd)
        have hdeg : x.sum (fun _ c => c) = D := by
          have := hg (mem_support_iff.mp hx)
          rw [Finsupp.weight_apply] at this
          simpa [Function.id_def] using this
        have e2 : segreMap k m n (monomial x 1) = monomial (x.sum fun p c => Finsupp.single (Sum.inl p.1) c + Finsupp.single (Sum.inr p.2) c) (1:k) := by
          rw [Finsupp.sum, monomial_sum_one, segreMap, aeval_monomial, map_one, one_mul]
          refine Finset.prod_congr rfl fun p _ => ?_
          dsimp only
          rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
        rw [e2, C_mul_monomial] at hx'
        have := Finset.mem_singleton.mp (support_monomial_subset hx')
        subst this
        rw [Finsupp.sum_sum_index (fun v => by cases v <;> rfl) (fun v e₁ e₂ => by cases v <;> rfl),
          Finsupp.sum_sum_index (fun v => by cases v <;> rfl) (fun v e₁ e₂ => by cases v <;> rfl)]
        constructor <;> (refine Eq.trans (Finsupp.sum_congr fun p _ => ?_) hdeg) <;>
          rw [Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v e₁ e₂ => by cases v <;> rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] <;> simp
      exact hb
    let E : chartB K i j →ₐ[k] chartR J i j :=
      { toFun := fun w => ⟨ψ w.1, into _ w.2⟩
        map_one' := Subtype.ext (map_one ψ)
        map_mul' := fun a b => Subtype.ext (map_mul ψ _ _)
        map_zero' := Subtype.ext (map_zero ψ)
        map_add' := fun a b => Subtype.ext (map_add ψ _ _)
        commutes' := fun c => Subtype.ext (ψk c) }
    have Eb : Function.Bijective E := by
      constructor
      · intro a b h
        exact Subtype.ext (ψi (congrArg Subtype.val h))
      · rintro ⟨_, D, g, hg, rfl⟩
        obtain ⟨F, hF, e⟩ := surj D g hg
        refine ⟨⟨_, D, F, hF, rfl⟩, Subtype.ext ?_⟩
        change ψ _ = _
        rw [ψm, e]
    refine ⟨AlgEquiv.ofBijective E Eb, fun D g hg => ?_⟩
    exact ψm D g
