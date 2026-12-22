import FormalConjectures.ErdosProblems.«651»
import Mathlib.Algebra.Module.Submodule.Union

open Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : type_of% @Erdos651.erdos_651.variants.antitone := by
  have hproj {k n N : ℕ} (hk : 1 ≤ k) (hN : N ∈ Erdos651.cardSet k n) : N ∈ Erdos651.cardSet (k + 1) n := by
    intro X hX hcard
    have hpb {α β : Type} [DecidableEq β] (L : α → β) (A : Finset α) (Z : Finset β)
        (hZ : Z ⊆ A.image L) (hL : Set.InjOn L (A : Set α)) : ∃ Y ⊆ A, Y.image L = Z ∧ Y.card = Z.card := by
      let Y := A.filter (L · ∈ Z)
      have hYZ : Y.image L = Z := by
        ext z; exact ⟨fun hz => let ⟨_, hy, e⟩ := mem_image.1 hz; e ▸ (mem_filter.1 hy).2,
          fun hz => let ⟨y, hy, e⟩ := mem_image.1 (hZ hz); mem_image.2 ⟨y, mem_filter.2 ⟨hy, e.symm ▸ hz⟩, e⟩⟩
      exact ⟨Y, filter_subset _ _, hYZ, by rw [← hYZ, card_image_of_injOn (hL.mono (filter_subset _ _))]⟩
    let E := ℝ^(k + 1)
    let T := X.powerset.filter (·.card ≤ k + 1)
    let W (Y : T) : Submodule ℝ E := vectorSpan ℝ (Y.1 : Set E)
    have hW (Y : T) : W Y ≠ ⊤ := fun htop => by
      have hsmall : Y.1.card ≤ k + 1 := (mem_filter.1 Y.2).2
      have hdim : Module.finrank ℝ (W Y) ≤ k := by
        rcases Y.1.eq_empty_or_nonempty with hY | hY
        · change Module.finrank ℝ (vectorSpan ℝ (Y.1 : Set E)) ≤ k
          rw [hY, coe_empty, vectorSpan_empty, finrank_bot]; exact Nat.zero_le _
        · have h := finrank_vectorSpan_image_finset_le ℝ id Y.1 (by have := card_pos.2 hY; omega : Y.1.card = Y.1.card - 1 + 1)
          rw [image_id] at h; exact h.trans (by omega)
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hdim; omega
    obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hW
    have hv0 : v ≠ 0 := fun h => hv ⟨∅, by simp [T]⟩ (h.symm ▸ (W ⟨∅, by simp [T]⟩).zero_mem)
    let U := ℝ ∙ v
    have hdim : Module.finrank ℝ (E ⧸ U) = Module.finrank ℝ (ℝ^k) := by
      have h := U.finrank_quotient_add_finrank
      rw [show Module.finrank ℝ U = 1 from finrank_span_singleton hv0, finrank_euclideanSpace_fin] at h
      rw [finrank_euclideanSpace_fin]; omega
    let e := LinearEquiv.ofFinrankEq _ _ hdim
    let L : E →ₗ[ℝ] ℝ^k := e.toLinearMap.comp U.mkQ
    have hker (Y : Finset E) (hYX : Y ⊆ X) (hY : Y.card ≤ k + 1) :
        Disjoint (vectorSpan ℝ (Y : Set E)) (LinearMap.ker L) :=
      Submodule.disjoint_def.2 fun u hu hlu => by
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 <|
          Submodule.ker_mkQ U ▸ LinearMap.mem_ker.2 (e.injective ((LinearMap.mem_ker.1 hlu).trans e.map_zero.symm))
        by_cases ha0 : a = 0
        · simpa [ha0] using ha.symm
        · exact (hv ⟨Y, mem_filter.2 ⟨mem_powerset.2 hYX, hY⟩⟩ (((W ⟨Y, _⟩).smul_mem_iff ha0).1 (ha ▸ hu))).elim
    have hL : Set.InjOn L (X : Set E) := fun a ha b hb hab => sub_eq_zero.1 <|
      Submodule.disjoint_def.1 (hker {a, b} (insert_subset ha (singleton_subset_iff.2 hb)) (card_le_two.trans (by omega))) _
        (vsub_mem_vectorSpan ℝ (by simp) (by simp)) (LinearMap.mem_ker.2 (by rw [map_sub, hab, sub_self]))
    have hgp : Erdos651.IsInGeneralPosition (X.image L) := fun Z hZ hc => by
      obtain ⟨Y, hYX, hYZ, hcY⟩ := hpb L X Z hZ hL
      let p : ↥(Y : Set E) → E := Subtype.val
      suffices h : AffineIndependent ℝ (L ∘ p) by
        rw [← show Set.range (L ∘ p) = (Z : Set (ℝ^k)) by rw [Set.range_comp, Subtype.range_coe, ← coe_image, hYZ]]; exact h.range
      rcases isEmpty_or_nonempty ↥(Y : Set E) with hE | hne
      · exact affineIndependent_of_subsingleton _ (L ∘ p)
      · obtain ⟨y⟩ := hne
        have hd := (affineIndependent_iff_linearIndependent_vsub ℝ p y).1 (hX Y hYX (by omega))
        apply (affineIndependent_iff_linearIndependent_vsub ℝ (L ∘ p) y).2
        have hs : Submodule.span ℝ (Set.range fun i : {i // i ≠ y} => p i -ᵥ p y) ≤ vectorSpan ℝ (Y : Set E) :=
          Submodule.span_le.2 fun _ ⟨i, e⟩ => e ▸ vsub_mem_vectorSpan ℝ i.1.2 y.2
        have hm := hd.map ((hker Y hYX (hcY.trans_le hc)).mono_left hs)
        change LinearIndependent ℝ (fun i : {i // i ≠ y} => L (p i - p y)) at hm
        simpa only [Function.comp_apply, vsub_eq_sub, map_sub] using hm
    obtain ⟨Z, hZ, hZn, hconv⟩ := hN _ hgp (by rwa [card_image_of_injOn hL])
    obtain ⟨Y, hYX, hYZ, hcY⟩ := hpb L X Z hZ hL
    refine ⟨Y, hYX, hcY.trans hZn, ?_⟩
    rw [convexIndependent_set_iff_notMem_convexHull_sdiff] at hconv ⊢
    intro y hy h
    have hmem : L y ∈ convexHull ℝ (L '' ((Y : Set E) \ {y})) := by rw [← L.image_convexHull]; exact ⟨y, h, rfl⟩
    refine hconv (L y) (hYZ ▸ mem_image.2 ⟨y, hy, rfl⟩) <| convexHull_mono ?_ hmem
    rintro _ ⟨a, ha, rfl⟩; exact ⟨hYZ ▸ mem_image.2 ⟨a, ha.1, rfl⟩, fun he => ha.2 (hL (hYX ha.1) (hYX hy) he)⟩
  have hram {α : Type} [DecidableEq α] (r n : ℕ) : ∃ N, ∀ (X : Finset α), N ≤ X.card → ∀ c : Finset α → Bool,
      ∃ Y ⊆ X, Y.card = n ∧ ∃ b, ∀ A ⊆ Y, A.card = r → c A = b := by
    induction r generalizing n with
    | zero => exact ⟨n, fun X hX c => let ⟨Y, hY, hc⟩ := exists_subset_card_eq hX; ⟨Y, hY, hc, c ∅, fun A _ hA => by rw [card_eq_zero.1 hA]⟩⟩
    | succ r ih =>
      have stage (t : ℕ) : ∃ N, ∀ (X : Finset α), N ≤ X.card → ∀ c : Finset α → Bool,
          ∃ Y ⊆ X, Y.card = t ∧ ∃ lab : α → Bool, ∀ A ⊆ Y, A.card = r + 1 → ∃ a ∈ A, c A = lab a := by
        induction t with
        | zero => exact ⟨0, fun _ _ _ => ⟨∅, empty_subset _, rfl, fun _ => false, fun A hA hc => by simp [subset_empty.1 hA] at hc⟩⟩
        | succ t it =>
          obtain ⟨M, hM⟩ := it; obtain ⟨N, hN⟩ := ih M
          refine ⟨N + 1, fun X hX c => ?_⟩
          obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < X.card)
          obtain ⟨R, hR, hcR, b, hb⟩ := hN (X.erase x) (by rw [card_erase_of_mem hx]; omega) (c <| insert x ·)
          obtain ⟨Y, hY, hcY, lab, hlab⟩ := hM R hcR.ge c
          have hxY : x ∉ Y := fun h => (mem_erase.1 (hR (hY h))).1 rfl
          refine ⟨insert x Y, insert_subset hx (hY.trans (hR.trans (erase_subset x X))), by simp [hxY, hcY], Function.update lab x b, fun A hA hcA => ?_⟩
          by_cases hxA : x ∈ A
          · have hAY : A.erase x ⊆ Y := fun a ha => let ⟨hne, haA⟩ := mem_erase.1 ha; (mem_insert.1 (hA haA)).resolve_left hne
            exact ⟨x, hxA, by simpa [insert_erase hxA] using hb _ (hAY.trans hY) (by rw [card_erase_of_mem hxA, hcA]; simp)⟩
          · obtain ⟨a, ha, hc⟩ := hlab A (fun a ha => (mem_insert.1 (hA ha)).resolve_left fun he => hxA (he ▸ ha)) hcA
            exact ⟨a, ha, by rwa [Function.update_of_ne (fun h : a = x => hxA (h ▸ ha))]⟩
      obtain ⟨N, hN⟩ := stage (2 * n)
      refine ⟨N, fun X hX c => ?_⟩
      obtain ⟨Y, hYX, hcY, lab, hlab⟩ := hN X hX c
      let U := Y.filter (lab · = true); let V := Y.filter (lab · ≠ true)
      have hsum : U.card + V.card = 2 * n := (card_filter_add_card_filter_not (s := Y) _).trans hcY
      by_cases hU : n ≤ U.card
      · obtain ⟨Z, hZ, hcZ⟩ := exists_subset_card_eq hU; have hZY := hZ.trans (filter_subset _ _)
        exact ⟨Z, hZY.trans hYX, hcZ, true, fun A hA hcA => let ⟨a, ha, e⟩ := hlab A (hA.trans hZY) hcA; e.trans (mem_filter.1 (hZ (hA ha))).2⟩
      · obtain ⟨Z, hZ, hcZ⟩ := exists_subset_card_eq (by omega : n ≤ V.card); have hZY := hZ.trans (filter_subset _ _)
        exact ⟨Z, hZY.trans hYX, hcZ, false, fun A hA hcA => let ⟨a, ha, e⟩ := hlab A (hA.trans hZY) hcA
          e.trans (by have := (mem_filter.1 (hZ (hA ha))).2; cases h : lab a <;> simp_all)⟩
  have h2ne (n : ℕ) : (Erdos651.cardSet 2 n).Nonempty := by
    obtain ⟨N, hN⟩ := hram (α := ℝ^2) 3 n
    refine ⟨N, fun X hX hNX => ?_⟩
    obtain ⟨t, ht⟩ := ((X ×ˢ X).image fun uv : (ℝ^2) × (ℝ^2) => (uv.2 0 - uv.1 0) / (uv.1 1 - uv.2 1)).exists_notMem
    let x : (ℝ^2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + t • EuclideanSpace.projₗ 1
    let y : (ℝ^2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
    have hjoin (p q : ℝ^2) (hx : x p = x q) (hy : y p = y q) : p = q := by
      change p 0 + t * p 1 = q 0 + t * q 1 at hx; change p 1 = q 1 at hy
      refine PiLp.ext fun i => ?_; fin_cases i
      · change p 0 = q 0; rw [hy] at hx; exact add_right_cancel hx
      · exact hy
    have hxin : Set.InjOn x (X : Set (ℝ^2)) := fun p hp q hq hx => by
      by_cases hy : y p = y q
      · exact hjoin p q hx hy
      · refine (ht (mem_image.2 ⟨(p, q), mem_product.2 ⟨hp, hq⟩, ?_⟩)).elim
        change p 0 + t * p 1 = q 0 + t * q 1 at hx; change p 1 ≠ q 1 at hy
        exact (div_eq_iff (sub_ne_zero.2 hy)).2 (by nlinarith only [hx])
    let sl (y' : (ℝ^2) → ℝ) p q := (y' q - y' p) / (x q - x p)
    let color (A : Finset (ℝ^2)) : Bool := decide (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x a < x b ∧ x b < x c ∧ sl y a b < sl y b c)
    obtain ⟨Y, hYX, hcY, col, hcol⟩ := hN X hNX color
    refine ⟨Y, hYX, hcY, ?_⟩
    have hY a (ha : a ∈ Y) b (hb : b ∈ Y) c (hc : c ∈ Y) (hab : x a < x b) (hbc : x b < x c) :
        sl y a b < sl y b c ↔ col = true := by
      let A : Finset (ℝ^2) := {a, b, c}
      have hAY : A ⊆ Y := by simp [A, insert_subset_iff, ha, hb, hc]
      have hAc : A.card = 3 := card_triple_eq_three_iff.2 ⟨fun h => hab.ne (congrArg x h), fun h => (hab.trans hbc).ne (congrArg x h), fun h => hbc.ne (congrArg x h)⟩
      rw [← hcol A hAY hAc]; change _ ↔ decide _ = true; rw [decide_eq_true_eq]
      refine ⟨fun hs => ⟨a, by simp [A], b, by simp [A], c, by simp [A], hab, hbc, hs⟩, fun ⟨a', ha', b', hb', c', hc', hab', hbc', hs'⟩ => ?_⟩
      simp only [A, mem_insert, mem_singleton] at ha' hb' hc'
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
        first | exact hs' | linarith
    have hinc (y' : (ℝ^2) →ₗ[ℝ] ℝ) (hsp : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, x a < x b → x b < x c → sl y' a b < sl y' b c) :
        ConvexIndependent ℝ (Subtype.val : ↥(Y : Set (ℝ^2)) → ℝ^2) := by
      rw [convexIndependent_set_iff_notMem_convexHull_sdiff]; intro p hp h
      have hne q (hq : q ∈ Y) (hqp : q ≠ p) : x q < x p ∨ x p < x q := lt_or_gt_of_ne fun e => hqp (hxin (hYX hq) (hYX hp) e)
      obtain ⟨L, hL⟩ : ∃ L : (ℝ^2) →ₗ[ℝ] ℝ, ∀ q ∈ Y, q ≠ p → L p < L q := by
        let A := Y.filter (x · < x p); let B := Y.filter (x p < x ·)
        by_cases hA : A.Nonempty
        · by_cases hB : B.Nonempty
          · obtain ⟨a, ha, hmax⟩ := exists_max_image A (sl y' · p) hA
            obtain ⟨b, hb, hmin⟩ := exists_min_image B (sl y' p) hB
            obtain ⟨haY, hap⟩ := mem_filter.1 ha; obtain ⟨hbY, hpb⟩ := mem_filter.1 hb
            obtain ⟨s, h1, h2⟩ := exists_between (hsp a haY p hp b hbY hap hpb)
            refine ⟨y' - s • x, fun q hq hqp => ?_⟩; change y' p - s * x p < y' q - s * x q
            rcases hne q hq hqp with hlt | hgt
            · have := (div_lt_iff₀ (sub_pos.2 hlt)).1 ((hmax q (mem_filter.2 ⟨hq, hlt⟩)).trans_lt h1); linarith
            · have := (lt_div_iff₀ (sub_pos.2 hgt)).1 (h2.trans_le (hmin q (mem_filter.2 ⟨hq, hgt⟩))); linarith
          · exact ⟨-x, fun q hq hqp => (hne q hq hqp).elim neg_lt_neg fun hgt => (hB ⟨q, mem_filter.2 ⟨hq, hgt⟩⟩).elim⟩
        · exact ⟨x, fun q hq hqp => (hne q hq hqp).elim (fun hlt => (hA ⟨q, mem_filter.2 ⟨hq, hlt⟩⟩).elim) id⟩
      exact lt_irrefl (L p) ((convexHull_min (fun q hq => hL q hq.1 hq.2) (convex_halfSpace_gt L.isLinear (L p))) h)
    cases h : col with
    | true => exact hinc y fun a ha b hb c hc hab hbc => (hY a ha b hb c hc hab hbc).2 h
    | false =>
      refine hinc (-y) fun a ha b hb c hc hab hbc => ?_
      have hnot : ¬sl y a b < sl y b c := by rw [hY a ha b hb c hc hab hbc, h]; decide
      have hne : sl y a b ≠ sl y b c := fun he => by
        let r := (x b - x a) / (x c - x b)
        have hxb : x b - x a = r * (x c - x b) := by dsimp [r]; rw [div_mul_cancel₀ _ (sub_ne_zero.2 hbc.ne')]
        have hyb : y b - y a = r * (y c - y b) := by
          have hex := (div_eq_div_iff (sub_ne_zero.2 hab.ne') (sub_ne_zero.2 hbc.ne')).1 he
          dsimp [r]; rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 hbc.ne')]; exact hex.trans (mul_comm _ _)
        have hdiff : b - a = r • (c - b) := hjoin _ _ (by simpa only [map_sub, map_smul, smul_eq_mul] using hxb)
          (by simpa only [map_sub, map_smul, smul_eq_mul] using hyb)
        have hcol : Collinear ℝ ({a, b, c} : Set (ℝ^2)) := (collinear_iff_of_mem (by simp : b ∈ ({a, b, c} : Set _))).2
          ⟨c - b, fun p hp => by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
            rcases hp with rfl | rfl | rfl
            · exact ⟨-r, by change _ = (-r) • (c - b) + b; rw [neg_smul, ← hdiff]; abel⟩
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp⟩⟩
        let S : Finset (ℝ^2) := {a, b, c}
        have hSX : S ⊆ X := by simp [S, insert_subset_iff, hYX ha, hYX hb, hYX hc]
        have hnab : a ≠ b := fun e => hab.ne (congrArg x e)
        have hnac : a ≠ c := fun e => (hab.trans hbc).ne (congrArg x e)
        have hnbc : b ≠ c := fun e => hbc.ne (congrArg x e)
        let w : Fin 3 → (S : Set (ℝ^2)) := ![⟨a, by simp [S]⟩, ⟨b, by simp [S]⟩, ⟨c, by simp [S]⟩]
        have hw : Function.Injective w := fun i j hij => by
          have := congrArg Subtype.val hij; fin_cases i <;> fin_cases j <;> simp [w, hnab, hnac, hnbc, hnab.symm, hnac.symm, hnbc.symm] at this ⊢
        have hind : AffineIndependent ℝ ![a, b, c] := by
          convert (hX S hSX card_le_three).comp_embedding ⟨w, hw⟩ using 1; ext i; fin_cases i <;> rfl
        exact affineIndependent_iff_not_collinear_set.1 hind hcol
      have hflip u v : sl (⇑(-y)) u v = -sl y u v := by
        change (-y v - -y u) / (x v - x u) = -((y v - y u) / (x v - x u)); rw [show -y v - -y u = -(y v - y u) by ring, neg_div]
      rw [hflip, hflip]; exact neg_lt_neg (lt_of_le_of_ne (le_of_not_gt hnot) hne.symm)
  intro k hk n
  have hne : (Erdos651.cardSet k n).Nonempty := by
    induction k, hk using Nat.le_induction with
    | base => exact h2ne n
    | succ k hk ih => obtain ⟨N, hN⟩ := ih; exact ⟨N, hproj (by omega) hN⟩
  exact Erdos651.f_le (hproj (by omega) (Nat.sInf_mem hne))
