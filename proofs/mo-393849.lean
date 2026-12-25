import OMAStatements.S_mo_393849
import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# Solution to MathOverflow 393849

We answer Tyler Lawson's question affirmatively by constructing, functorially in
every group `G : GrpCat.{u}`, an augmented simplicial group resolution
`R(G) ⟶ const(G)` whose `q`-th simplicial level is the finite coproduct of
`q + 1` free groups on finite Cartesian powers of `G`:
`Free_{Grp}(G^{q+1}) * ∐_{l=1}^{q} Free_{Grp}(G^{q-l})`.

Conceptually, `R(G)` is obtained from Kan's loop group of the classifying space
`B_• G` (written in homogeneous coordinates) by replacing the quotient relation
killing degenerate basepoint simplices `(1, g_1, ..., g_q)` with an explicit
levelwise-finite free cone indexed by `1 ≤ l ≤ q`, and reversing simplex
orientation via `SimplexCategory.rev`. Exactness of the Moore complex in all
degrees follows from an explicit homogeneous extra degeneracy `hMap q` defined
via a group homomorphism into a semidirect product `R(G)_{q+1} ⋊ G`.
-/

namespace MO393849Proof

universe u

open CategoryTheory CategoryTheory.Limits Opposite SimplexCategory Simplicial

/-! ### Generators and homogeneous coordinates -/

private def arity (q : ℕ) (l : Fin (q + 1)) : ℕ :=
  if l.val = 0 then q + 1 else q - l.val

private abbrev Gen (G : Type u) (q : ℕ) : Type u :=
  Σ l : Fin (q + 1), (Fin (arity q l) → G)

private lemma arity_of_eq_zero {q : ℕ} {l : Fin (q + 1)} (hl : l.val = 0) :
    arity q l = q + 1 := if_pos hl

private lemma arity_of_ne_zero {q : ℕ} {l : Fin (q + 1)} (hl : l.val ≠ 0) :
    arity q l = q - l.val := if_neg hl

private def mkA {G : Type u} {q : ℕ} (p : Fin (q + 1) → G) : FreeGroup (Gen G q) :=
  FreeGroup.of ⟨0, p⟩

private def valOf {G : Type u} [One G] {q : ℕ} (x : Gen G q) (i : Fin (q + 1)) : G :=
  if h0 : x.1.val = 0 then
    x.2 (i.cast (arity_of_eq_zero h0).symm)
  else if hi : x.1.val < i.val then
    x.2 (Fin.cast (arity_of_ne_zero h0).symm ⟨i.val - x.1.val - 1, by omega⟩)
  else
    1

private lemma valOf_zero {G : Type u} [One G] {q : ℕ} (p : Fin (q + 1) → G)
    (i : Fin (q + 1)) : valOf (⟨0, p⟩ : Gen G q) i = p i := rfl

private lemma valOf_self_ne_zero {G : Type u} [One G] {q : ℕ} (x : Gen G q)
    (h0 : x.1.val ≠ 0) : valOf x x.1 = 1 := by
  simp [valOf, h0]

private lemma gen_eq_of_valOf_zero {G : Type u} [One G] {q : ℕ} (x : Gen G q)
    (h0 : x.1.val = 0) : FreeGroup.of x = mkA (valOf x) := by
  rcases x with ⟨⟨lv, hlt⟩, t⟩
  simp only at h0
  subst h0
  rfl

private def elemP {G : Type u} [One G] {q : ℕ} (l : Fin (q + 1))
    (f : Fin (q + 1) → G) : FreeGroup (Gen G q) :=
  if h0 : l.val = 0 then
    mkA (fun i => if i.val = 0 then 1 else f i)
  else
    FreeGroup.of ⟨l, fun j =>
      f ⟨l.val + 1 + j.val, by
        have hj := j.isLt; simp only [arity, h0, ↓reduceIte] at hj; omega⟩⟩

private lemma elemP_zero_of_one {G : Type u} [One G] {q : ℕ} (f : Fin (q + 1) → G)
    (hf : f 0 = 1) : elemP 0 f = mkA f := by
  simp only [elemP, Fin.val_zero, ↓reduceDIte]
  congr 1
  funext i
  split_ifs with hi
  · rw [show i = 0 from Fin.ext hi, hf]
  · rfl

private lemma elemP_congr {G : Type u} [One G] {q : ℕ} (l : Fin (q + 1))
    {f₁ f₂ : Fin (q + 1) → G} (h : ∀ i : Fin (q + 1), l < i → f₁ i = f₂ i) :
    elemP l f₁ = elemP l f₂ := by
  unfold elemP
  split_ifs with h0
  · congr 1
    funext i
    split_ifs with hi
    · rfl
    · exact h i (Fin.lt_def.mpr (by omega))
  · congr 2
    funext j
    exact h _ (Fin.lt_def.mpr (by dsimp only; omega))

private lemma elemP_valOf_ne_zero {G : Type u} [One G] {q : ℕ} (x : Gen G q)
    (h0 : x.1.val ≠ 0) : elemP x.1 (valOf x) = FreeGroup.of x := by
  rcases x with ⟨l, t⟩
  simp only at h0
  simp only [elemP, h0, ↓reduceDIte]
  congr 2
  funext j
  have hj : j.val < q - l.val := by simpa [arity_of_ne_zero h0] using j.isLt
  have hlt : l.val < l.val + 1 + j.val := by omega
  simp only [valOf, h0, ↓reduceDIte, hlt]
  apply congrArg t
  apply Fin.ext
  simp only [Fin.val_cast]
  omega

/-! ### Functorial pullback along monotone maps -/

private def fiberList {m q : ℕ} (θ : Fin (m + 1) →o Fin (q + 1))
    (l : Fin (q + 1)) : List (Fin (m + 1)) :=
  (List.finRange (m + 1)).filter (fun r => (θ r == l))

private def prodFiber {G : Type u} [One G] {m q : ℕ} (θ : Fin (m + 1) →o Fin (q + 1))
    (l : Fin (q + 1)) (f : Fin (q + 1) → G) : FreeGroup (Gen G m) :=
  ((fiberList θ l).map (fun r => elemP r (f ∘ θ))).prod

private lemma prodFiber_congr {G : Type u} [One G] {m q : ℕ}
    (θ : Fin (m + 1) →o Fin (q + 1)) (l : Fin (q + 1)) {f₁ f₂ : Fin (q + 1) → G}
    (h : ∀ j : Fin (q + 1), l ≤ j → f₁ j = f₂ j) :
    prodFiber θ l f₁ = prodFiber θ l f₂ := by
  unfold prodFiber
  congr 1
  apply List.map_congr_left
  intro r hr
  simp only [fiberList, List.mem_filter, beq_iff_eq] at hr
  apply elemP_congr
  intro i hi
  exact h (θ i) (hr.2 ▸ θ.monotone (le_of_lt hi))

private def pullGen {G : Type u} [Group G] {m q : ℕ} (θ : Fin (m + 1) →o Fin (q + 1))
    (x : Gen G q) : FreeGroup (Gen G m) :=
  if x.1.val = 0 then
    mkA (valOf x ∘ θ) * (mkA (fun i => (valOf x 0)⁻¹ * valOf x (θ i)))⁻¹ *
      prodFiber θ 0 (fun j => (valOf x 0)⁻¹ * valOf x j)
  else
    prodFiber θ x.1 (valOf x)

private def pull {G : Type u} [Group G] {m q : ℕ} (θ : Fin (m + 1) →o Fin (q + 1)) :
    FreeGroup (Gen G q) →* FreeGroup (Gen G m) :=
  FreeGroup.lift (pullGen θ)

private lemma pull_mkA {G : Type u} [Group G] {m q : ℕ}
    (θ : Fin (m + 1) →o Fin (q + 1)) (p : Fin (q + 1) → G) :
    pull θ (mkA p) =
      mkA (p ∘ θ) * (mkA (fun i => (p 0)⁻¹ * p (θ i)))⁻¹ *
        prodFiber θ 0 (fun j => (p 0)⁻¹ * p j) :=
  FreeGroup.lift_apply_of

private lemma pull_elemP {G : Type u} [Group G] {m q : ℕ}
    (θ : Fin (m + 1) →o Fin (q + 1)) (l : Fin (q + 1)) (f : Fin (q + 1) → G)
    (hf : f l = 1) : pull θ (elemP l f) = prodFiber θ l f := by
  by_cases h0 : l.val = 0
  · obtain rfl : l = 0 := Fin.ext h0
    rw [elemP_zero_of_one f hf, pull_mkA]
    have hcomp : (fun i => (f 0)⁻¹ * f (θ i)) = f ∘ θ := by funext i; simp [hf]
    have hid : (fun j => (f 0)⁻¹ * f j) = f := by funext j; simp [hf]
    rw [hcomp, hid, mul_inv_cancel, one_mul]
  · simp only [elemP, h0, ↓reduceDIte, pull, FreeGroup.lift_apply_of, pullGen]
    apply prodFiber_congr
    intro j hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · have hlt' : l.val < j.val := hlt
      simp only [valOf, h0, ↓reduceDIte, hlt']
      apply congrArg
      apply Fin.ext
      simp only [Fin.val_cast]
      omega
    · simp [valOf, h0, hf]

private lemma filter_eq_singleton_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {L : List α}, L.Nodup → ∀ {a : α}, a ∈ L →
      L.filter (fun x => (x == a)) = [a]
  | [], _, _, h => nomatch h
  | b :: bs, hnd, a, hmem => by
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    rcases List.mem_cons.mp hmem with rfl | hbs
    · simp only [beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp only [beq_iff_eq]
      rintro rfl
      exact hnd.1 hx
    · have hne : b ≠ a := fun h => hnd.1 (h ▸ hbs)
      simp [hne, filter_eq_singleton_of_nodup hnd.2 hbs]

private lemma fiberList_id {q : ℕ} (l : Fin (q + 1)) :
    fiberList (OrderHom.id : Fin (q + 1) →o Fin (q + 1)) l = [l] :=
  filter_eq_singleton_of_nodup (List.nodup_finRange (q + 1)) (List.mem_finRange l)

private lemma pull_id {G : Type u} [Group G] {q : ℕ} :
    pull (G := G) (OrderHom.id : Fin (q + 1) →o Fin (q + 1)) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro x
  simp only [pull, FreeGroup.lift_apply_of, MonoidHom.id_apply, pullGen]
  split_ifs with h0
  · rw [prodFiber, fiberList_id]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      OrderHom.id_coe, Function.comp_id]
    rw [elemP_zero_of_one _ (inv_mul_cancel (valOf x 0))]
    simp only [id_eq, inv_mul_cancel_right]
    exact (gen_eq_of_valOf_zero x h0).symm
  · rw [prodFiber, fiberList_id]
    simp [elemP_valOf_ne_zero x h0]

private lemma flatMap_filter_of_sorted {α β : Type*} [LinearOrder β] [DecidableEq β]
    (g : α → β) (p : β → Bool) :
    ∀ (M : List β), M.Pairwise (· < ·) →
      ∀ (L : List α), L.Pairwise (fun a b => g a ≤ g b) →
        (∀ a ∈ L, p (g a) = true → g a ∈ M) →
        (∀ s ∈ M, p s = true) →
        M.flatMap (fun s => L.filter (fun a => (g a == s))) =
          L.filter (fun a => p (g a))
  | [], _, L, _, hcov, _ => by
    rw [List.flatMap_nil, eq_comm, List.filter_eq_nil_iff]
    intro a ha hp
    exact nomatch hcov a ha hp
  | s :: ms, hM, L, hL, hcov, hpM => by
    rw [List.pairwise_cons] at hM
    rw [List.flatMap_cons]
    induction L with
    | nil =>
      simp only [List.filter_nil, List.nil_append]
      simp
    | cons a as ih =>
      rw [List.pairwise_cons] at hL
      have hps : p s = true := hpM s List.mem_cons_self
      have hpM' : ∀ t ∈ ms, p t = true := fun t ht => hpM t (List.mem_cons_of_mem s ht)
      by_cases has : g a = s
      · have hpa : p (g a) = true := has ▸ hps
        have hnot : ∀ t ∈ ms, (g a == t) = false := by
          intro t ht
          rw [beq_eq_false_iff_ne, has]
          exact ne_of_lt (hM.1 t ht)
        have htail :
            ms.flatMap (fun t => (a :: as).filter (fun x => (g x == t))) =
              ms.flatMap (fun t => as.filter (fun x => (g x == t))) := by
          apply List.flatMap_congr
          intro t ht
          rw [List.filter_cons, if_neg (by rw [hnot t ht]; exact Bool.false_ne_true)]
        rw [List.filter_cons, if_pos (beq_iff_eq.mpr has), List.cons_append, htail,
          List.filter_cons, if_pos hpa]
        congr 1
        exact ih hL.2 (fun x hx hpx => hcov x (List.mem_cons_of_mem a hx) hpx)
      · have hfilt_s :
            (a :: as).filter (fun x => (g x == s)) =
              as.filter (fun x => (g x == s)) := by
          rw [List.filter_cons, if_neg (by simp [has])]
        by_cases hpa : p (g a) = true
        · have hmem_ms : g a ∈ ms := by
            rcases List.mem_cons.mp (hcov a List.mem_cons_self hpa) with h | h
            · exact absurd h has
            · exact h
          have hlt_a : s < g a := hM.1 (g a) hmem_ms
          have hnone_s : as.filter (fun x => (g x == s)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            simp only [beq_iff_eq]
            intro hxs
            exact not_lt_of_ge (hxs ▸ hL.1 x hx) hlt_a
          have hcov_ms : ∀ x ∈ a :: as, p (g x) = true → g x ∈ ms := by
            intro x hx hpx
            rcases List.mem_cons.mp (hcov x hx hpx) with hxs | h
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact absurd hxs has
              · exact absurd hlt_a (not_lt_of_ge (hxs ▸ hL.1 x hx'))
            · exact h
          rw [hfilt_s, hnone_s, List.nil_append]
          exact flatMap_filter_of_sorted g p ms hM.2 (a :: as)
            (List.pairwise_cons.mpr hL) hcov_ms hpM'
        · have hnot_ms : ∀ t ∈ ms, (g a == t) = false := by
            intro t ht
            rw [beq_eq_false_iff_ne]
            intro hat
            exact hpa (hat ▸ hpM' t ht)
          have htail :
              ms.flatMap (fun t => (a :: as).filter (fun x => (g x == t))) =
                ms.flatMap (fun t => as.filter (fun x => (g x == t))) := by
            apply List.flatMap_congr
            intro t ht
            rw [List.filter_cons, if_neg (by rw [hnot_ms t ht]; exact Bool.false_ne_true)]
          rw [hfilt_s, htail, List.filter_cons, if_neg hpa]
          exact ih hL.2 (fun x hx hpx => hcov x (List.mem_cons_of_mem a hx) hpx)

private lemma fiberList_comp {k m q : ℕ} (θ₁ : Fin (k + 1) →o Fin (m + 1))
    (θ₂ : Fin (m + 1) →o Fin (q + 1)) (l : Fin (q + 1)) :
    (fiberList θ₂ l).flatMap (fun s => fiberList θ₁ s) =
      fiberList (θ₂.comp θ₁) l := by
  apply flatMap_filter_of_sorted θ₁ (fun s => (θ₂ s == l))
  · exact (List.pairwise_lt_finRange (m + 1)).filter _
  · exact (List.pairwise_lt_finRange (k + 1)).imp (fun h => θ₁.monotone (le_of_lt h))
  · intro a _ hpa
    exact List.mem_filter.mpr ⟨List.mem_finRange (θ₁ a), hpa⟩
  · intro s hs
    exact (List.mem_filter.mp hs).2

private lemma list_prod_flatMap {M α : Type*} [Monoid M] (L : List α)
    (f : α → List M) : (L.flatMap f).prod = (L.map (fun a => (f a).prod)).prod := by
  induction L with
  | nil => rfl
  | cons a as ih => rw [List.flatMap_cons, List.prod_append, List.map_cons, List.prod_cons, ih]

private lemma pull_prodFiber {G : Type u} [Group G] {k m q : ℕ}
    (θ₁ : Fin (k + 1) →o Fin (m + 1)) (θ₂ : Fin (m + 1) →o Fin (q + 1))
    (l : Fin (q + 1)) (f : Fin (q + 1) → G) (hf : f l = 1) :
    pull θ₁ (prodFiber θ₂ l f) = prodFiber (θ₂.comp θ₁) l f := by
  unfold prodFiber
  rw [map_list_prod, List.map_map]
  have hstep :
      List.map ((pull θ₁) ∘ fun r => elemP r (f ∘ θ₂)) (fiberList θ₂ l) =
        List.map (fun r => prodFiber θ₁ r (f ∘ θ₂)) (fiberList θ₂ l) := by
    apply List.map_congr_left
    intro s hs
    have hsl : θ₂ s = l := beq_iff_eq.mp (List.mem_filter.mp hs).2
    exact pull_elemP θ₁ s (f ∘ θ₂) (by simp [hsl, hf])
  rw [hstep]
  unfold prodFiber
  rw [← list_prod_flatMap, ← List.map_flatMap, fiberList_comp θ₁ θ₂ l]
  rfl

private lemma pull_comp {G : Type u} [Group G] {k m q : ℕ}
    (θ₁ : Fin (k + 1) →o Fin (m + 1)) (θ₂ : Fin (m + 1) →o Fin (q + 1)) :
    (pull (G := G) θ₁).comp (pull θ₂) = pull (θ₂.comp θ₁) := by
  apply FreeGroup.ext_hom
  intro x
  simp only [MonoidHom.comp_apply, pull, FreeGroup.lift_apply_of, pullGen]
  split_ifs with h0
  · set p := valOf x
    set g : Fin (q + 1) → G := fun j => (p 0)⁻¹ * p j
    have hg0 : g 0 = 1 := inv_mul_cancel (p 0)
    rw [map_mul, map_mul, map_inv]
    change pull θ₁ (mkA (p ∘ θ₂)) * (pull θ₁ (mkA (g ∘ θ₂)))⁻¹ *
        pull θ₁ (prodFiber θ₂ 0 g) =
      mkA (p ∘ (θ₂.comp θ₁)) * (mkA (g ∘ (θ₂.comp θ₁)))⁻¹ *
        prodFiber (θ₂.comp θ₁) 0 g
    rw [pull_mkA, pull_mkA, pull_prodFiber θ₁ θ₂ 0 g hg0]
    have hcancel : (fun j : Fin (m + 1) => ((g ∘ θ₂) 0)⁻¹ * (g ∘ θ₂) j) =
        (fun j : Fin (m + 1) => ((p ∘ θ₂) 0)⁻¹ * (p ∘ θ₂) j) := by
      funext j; simp [g, mul_assoc]
    have hcancel2 : (fun i : Fin (k + 1) => ((g ∘ θ₂) 0)⁻¹ * (g ∘ θ₂) (θ₁ i)) =
        (fun i : Fin (k + 1) => ((p ∘ θ₂) 0)⁻¹ * (p ∘ θ₂) (θ₁ i)) := by
      funext i; simp [g, mul_assoc]
    rw [hcancel, hcancel2]
    set A₁ := mkA ((p ∘ θ₂) ∘ θ₁)
    set B := mkA (fun i : Fin (k + 1) => ((p ∘ θ₂) 0)⁻¹ * (p ∘ θ₂) (θ₁ i))
    set P := prodFiber θ₁ 0 (fun j : Fin (m + 1) => ((p ∘ θ₂) 0)⁻¹ * (p ∘ θ₂) j)
    set A₂ := mkA ((g ∘ θ₂) ∘ θ₁)
    have halg : (A₁ * B⁻¹ * P) * (A₂ * B⁻¹ * P)⁻¹ = A₁ * A₂⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv]
      simp only [mul_assoc]
      rw [← mul_assoc P, mul_inv_cancel, one_mul, ← mul_assoc B⁻¹, inv_mul_cancel, one_mul]
    rw [halg]
    rfl
  · exact pull_prodFiber θ₁ θ₂ x.1 (valOf x) (valOf_self_ne_zero x h0)

/-! ### Naturality in the group `G` -/

private def mapGen {G H : Type u} (φ : G → H) {q : ℕ} (x : Gen G q) : Gen H q :=
  ⟨x.1, φ ∘ x.2⟩

private def mapFG {G H : Type u} (φ : G → H) {q : ℕ} :
    FreeGroup (Gen G q) →* FreeGroup (Gen H q) :=
  FreeGroup.map (mapGen φ)

private lemma valOf_mapGen {G H : Type u} [Monoid G] [Monoid H] (φ : G →* H) {q : ℕ}
    (x : Gen G q) (i : Fin (q + 1)) :
    valOf (mapGen φ x) i = φ (valOf x i) := by
  rcases x with ⟨l, t⟩
  by_cases h0 : l.val = 0
  · simp [valOf, mapGen, h0]
  · by_cases hi : l.val < i.val
    · simp only [valOf, mapGen, Function.comp_apply, h0, hi, ↓reduceDIte]
    · simp only [valOf, mapGen, h0, hi, ↓reduceDIte, map_one]

private lemma mapFG_elemP {G H : Type u} [Monoid G] [Monoid H] (φ : G →* H) {q : ℕ}
    (l : Fin (q + 1)) (f : Fin (q + 1) → G) :
    mapFG φ (elemP l f) = elemP l (φ ∘ f) := by
  unfold elemP mapFG
  split_ifs with h0
  · simp only [mkA, FreeGroup.map.of, mapGen]
    apply congrArg FreeGroup.of
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    change φ (if i.val = 0 then 1 else f i) = if i.val = 0 then 1 else φ (f i)
    split_ifs
    · exact map_one φ
    · rfl
  · simp [FreeGroup.map.of, mapGen, Function.comp_def]

private lemma mapFG_prodFiber {G H : Type u} [Monoid G] [Monoid H] (φ : G →* H)
    {m q : ℕ} (θ : Fin (m + 1) →o Fin (q + 1)) (l : Fin (q + 1))
    (f : Fin (q + 1) → G) :
    mapFG φ (prodFiber θ l f) = prodFiber θ l (φ ∘ f) := by
  unfold prodFiber
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  exact mapFG_elemP φ r (f ∘ θ)

private lemma mapFG_pull {G H : Type u} [Group G] [Group H] (φ : G →* H) {m q : ℕ}
    (θ : Fin (m + 1) →o Fin (q + 1)) :
    (mapFG (q := m) φ).comp (pull θ) = (pull θ).comp (mapFG (q := q) φ) := by
  apply FreeGroup.ext_hom
  intro x
  simp only [MonoidHom.comp_apply, pull, FreeGroup.lift_apply_of, mapFG, FreeGroup.map.of, pullGen]
  have h1 : (mapGen φ x).1 = x.1 := rfl
  have hv : valOf (mapGen φ x) = φ ∘ valOf x := funext (valOf_mapGen φ x)
  rw [h1]
  split_ifs with h0
  · change mapFG φ (mkA _ * (mkA _)⁻¹ * prodFiber _ _ _) = _
    rw [map_mul, map_mul, map_inv, mapFG_prodFiber, hv]
    have hm1 : mapFG φ (mkA (valOf x ∘ θ)) = mkA ((φ ∘ valOf x) ∘ θ) := rfl
    have hm2 : mapFG φ (mkA (fun i => (valOf x 0)⁻¹ * valOf x (θ i))) =
        mkA (fun i => ((φ ∘ valOf x) 0)⁻¹ * (φ ∘ valOf x) (θ i)) := by
      simp only [mapFG, mkA, FreeGroup.map.of, mapGen]
      apply congrArg FreeGroup.of
      refine Sigma.ext rfl (heq_of_eq (funext fun i => by change φ _ = _; simp))
    rw [hm1, hm2]
    congr 1
    apply prodFiber_congr
    intro j _; simp
  · change mapFG φ (prodFiber _ _ _) = _
    rw [mapFG_prodFiber, hv]

/-! ### Augmentation -/

private def epsGen {G : Type u} [One G] {q : ℕ} (x : Gen G q) : G :=
  if x.1.val = 0 then valOf x 0 else 1

private def eps {G : Type u} [Group G] {q : ℕ} : FreeGroup (Gen G q) →* G :=
  FreeGroup.lift epsGen

private lemma eps_mkA {G : Type u} [Group G] {q : ℕ} (p : Fin (q + 1) → G) :
    eps (mkA p) = p 0 := FreeGroup.lift_apply_of

private lemma eps_elemP {G : Type u} [Group G] {q : ℕ} (l : Fin (q + 1))
    (f : Fin (q + 1) → G) : eps (elemP l f) = 1 := by
  unfold elemP
  split_ifs with h0
  · exact eps_mkA _
  · simp [eps, epsGen, h0]

private lemma list_prod_eq_one {M : Type*} [Monoid M] :
    ∀ {L : List M}, (∀ x ∈ L, x = 1) → L.prod = 1
  | [], _ => rfl
  | a :: as, h => by
    rw [List.prod_cons, h a List.mem_cons_self, one_mul]
    exact list_prod_eq_one (fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma eps_prodFiber {G : Type u} [Group G] {m q : ℕ}
    (θ : Fin (m + 1) →o Fin (q + 1)) (l : Fin (q + 1)) (f : Fin (q + 1) → G) :
    eps (prodFiber θ l f) = 1 := by
  unfold prodFiber
  rw [map_list_prod]
  apply list_prod_eq_one
  intro g hg
  rcases List.mem_map.mp hg with ⟨y, hy, rfl⟩
  rcases List.mem_map.mp hy with ⟨r, _, rfl⟩
  exact eps_elemP r (f ∘ θ)

private lemma eps_pull {G : Type u} [Group G] {m q : ℕ}
    (θ : Fin (m + 1) →o Fin (q + 1)) :
    (eps (G := G) (q := m)).comp (pull θ) = eps (q := q) := by
  apply FreeGroup.ext_hom
  intro x
  simp only [MonoidHom.comp_apply, pull, FreeGroup.lift_apply_of, pullGen]
  split_ifs with h0
  · rw [map_mul, map_mul, map_inv, eps_mkA, eps_mkA, eps_prodFiber]
    simp [eps, epsGen, h0]
  · rw [eps_prodFiber]
    simp [eps, epsGen, h0]

private lemma eps_mapFG {G H : Type u} [Group G] [Group H] (φ : G →* H) {q : ℕ} :
    (eps (G := H) (q := q)).comp (mapFG φ) = φ.comp (eps (G := G) (q := q)) := by
  apply FreeGroup.ext_hom
  intro x
  simp only [MonoidHom.comp_apply, mapFG, FreeGroup.map.of, eps, FreeGroup.lift_apply_of, epsGen]
  change (if x.1.val = 0 then valOf (mapGen φ x) 0 else 1) = _
  split_ifs with h0
  · exact valOf_mapGen φ x 0
  · exact (map_one φ).symm

/-! ### Homogeneous extra degeneracy and Moore acyclicity -/

private def actGen {G : Type u} [Group G] {q : ℕ} (t : G)
    (x : Gen G (q + 1)) : Gen G (q + 1) :=
  if x.1.val = 0 then
    ⟨x.1, fun i => if i.val = q + 1 then x.2 i * t else x.2 i⟩
  else
    ⟨x.1, fun j => if x.1.val + 1 + j.val = q + 1 then x.2 j * t else x.2 j⟩

private def act {G : Type u} [Group G] {q : ℕ} (t : G) :
    FreeGroup (Gen G (q + 1)) →* FreeGroup (Gen G (q + 1)) :=
  FreeGroup.map (actGen t)

private lemma actGen_one {G : Type u} [Group G] {q : ℕ} (x : Gen G (q + 1)) :
    actGen 1 x = x := by
  rcases x with ⟨l, f⟩
  unfold actGen
  split_ifs <;> simp

private lemma actGen_mul {G : Type u} [Group G] {q : ℕ} (s t : G)
    (x : Gen G (q + 1)) : actGen t (actGen s x) = actGen (s * t) x := by
  rcases x with ⟨l, f⟩
  by_cases h0 : l.val = 0
  · have h1 : actGen s (⟨l, f⟩ : Gen G (q + 1)) =
        ⟨l, fun i => if i.val = q + 1 then f i * s else f i⟩ := if_pos h0
    rw [h1]
    simp only [actGen, h0, ↓reduceIte]
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    dsimp only; split_ifs <;> simp [mul_assoc]
  · have h1 : actGen s (⟨l, f⟩ : Gen G (q + 1)) =
        ⟨l, fun j => if l.val + 1 + j.val = q + 1 then f j * s else f j⟩ := if_neg h0
    rw [h1]
    simp only [actGen, h0, ↓reduceIte]
    refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
    dsimp only; split_ifs <;> simp [mul_assoc]

private lemma act_one {G : Type u} [Group G] {q : ℕ} (w : FreeGroup (Gen G (q + 1))) :
    act 1 w = w := by
  have : act (G := G) (q := q) 1 = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    simp [act, actGen_one]
  exact DFunLike.congr_fun this w

private lemma act_mul {G : Type u} [Group G] {q : ℕ} (s t : G)
    (w : FreeGroup (Gen G (q + 1))) : act t (act s w) = act (s * t) w := by
  have : (act (G := G) (q := q) t).comp (act s) = act (s * t) := by
    apply FreeGroup.ext_hom
    intro x
    simp [act, actGen_mul]
  exact DFunLike.congr_fun this w

private def modLast {G : Type u} [Mul G] {n : ℕ} (t : G) (f : Fin (n + 1) → G)
    (i : Fin (n + 1)) : G :=
  if i = Fin.last n then f i * t else f i

private lemma valOf_actGen {G : Type u} [Group G] {q : ℕ} (t : G)
    (x : Gen G (q + 1)) (i : Fin (q + 2)) :
    valOf (actGen t x) i =
      if i = Fin.last (q + 1) ∧ x.1.val < q + 1 then valOf x i * t else valOf x i := by
  rcases x with ⟨l, f⟩
  by_cases h0 : l.val = 0
  · have hl : 0 < q + 1 := Nat.succ_pos q
    have ha : actGen t (⟨l, f⟩ : Gen G (q + 1)) =
        ⟨l, fun j => if j.val = q + 1 then f j * t else f j⟩ := if_pos h0
    rw [ha]
    simp only [valOf, h0, ↓reduceDIte, hl, and_true, Fin.ext_iff, Fin.val_last, Fin.val_cast]
  · have ha : actGen t (⟨l, f⟩ : Gen G (q + 1)) =
        ⟨l, fun j => if l.val + 1 + j.val = q + 1 then f j * t else f j⟩ := if_neg h0
    rw [ha]
    simp only [valOf, h0, ↓reduceDIte, Fin.ext_iff, Fin.val_last]
    by_cases hi : l.val < i.val
    · simp only [hi, ↓reduceDIte, Fin.val_cast]
      by_cases hlast : i.val = q + 1
      · have h1 : l.val + 1 + (i.val - l.val - 1) = q + 1 := by omega
        have h2 : l.val < q + 1 := by omega
        rw [if_pos h1, if_pos ⟨hlast, h2⟩]
      · have h1 : l.val + 1 + (i.val - l.val - 1) ≠ q + 1 := by omega
        rw [if_neg h1, if_neg (fun h => hlast h.1)]
    · have hnot : ¬ (i.val = q + 1 ∧ l.val < q + 1) := by omega
      simp only [hi, ↓reduceDIte, hnot, ↓reduceIte]

private lemma act_mkA {G : Type u} [Group G] {q : ℕ} (t : G) (p : Fin (q + 2) → G) :
    act t (mkA p) = mkA (modLast t p) := by
  unfold act mkA
  rw [FreeGroup.map.of]
  have ha : actGen t (⟨0, p⟩ : Gen G (q + 1)) =
      ⟨0, fun i => if i.val = q + 1 then p i * t else p i⟩ := if_pos rfl
  rw [ha]
  apply congrArg (fun u => FreeGroup.of (⟨0, u⟩ : Gen G (q + 1)))
  funext (i : Fin (q + 2)); simp [modLast, Fin.ext_iff, Fin.val_last]

private lemma act_elemP {G : Type u} [Group G] {q : ℕ} (t : G) (l : Fin (q + 2))
    (f : Fin (q + 2) → G) : act t (elemP l f) = elemP l (modLast t f) := by
  unfold elemP
  split_ifs with h0
  · rw [act_mkA]
    congr 1
    funext i
    simp only [modLast, Fin.ext_iff, Fin.val_last]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
    · rfl
  · unfold act
    rw [FreeGroup.map.of]
    set g : Fin (arity (q + 1) l) → G := fun j =>
      f ⟨l.val + 1 + j.val, by
        have hj := j.isLt; simp only [arity, h0, ↓reduceIte] at hj; omega⟩
    have ha : actGen t (⟨l, g⟩ : Gen G (q + 1)) =
        ⟨l, fun j => if l.val + 1 + j.val = q + 1 then g j * t else g j⟩ := if_neg h0
    rw [ha]
    apply congrArg (fun u => FreeGroup.of (⟨l, u⟩ : Gen G (q + 1)))
    funext j; simp [g, modLast, Fin.ext_iff, Fin.val_last]

private structure SD (G : Type u) (q : ℕ) where
  fst : FreeGroup (Gen G (q + 1))
  snd : G

private instance instGroupSD (G : Type u) [Group G] (q : ℕ) : Group (SD G q) where
  one := ⟨1, 1⟩
  mul a b := ⟨act b.snd a.fst * b.fst, a.snd * b.snd⟩
  inv a := ⟨act a.snd⁻¹ a.fst⁻¹, a.snd⁻¹⟩
  mul_assoc a b c := by
    change SD.mk (act c.snd (act b.snd a.fst * b.fst) * c.fst) ((a.snd * b.snd) * c.snd) =
      SD.mk (act (b.snd * c.snd) a.fst * (act c.snd b.fst * c.fst)) (a.snd * (b.snd * c.snd))
    rw [map_mul, act_mul, mul_assoc, mul_assoc]
  one_mul a := by
    change SD.mk (act a.snd 1 * a.fst) (1 * a.snd) = a
    cases a; simp
  mul_one a := by
    change SD.mk (act 1 a.fst * 1) (a.snd * 1) = a
    cases a; simp [act_one]
  inv_mul_cancel a := by
    change SD.mk (act a.snd (act a.snd⁻¹ a.fst⁻¹) * a.fst) (a.snd⁻¹ * a.snd) = SD.mk 1 1
    rw [act_mul, inv_mul_cancel, act_one, inv_mul_cancel]

private def snocFn {α : Type*} {n : ℕ} (f : Fin n → α) (lastVal : α)
    (i : Fin (n + 1)) : α :=
  if h : i.val < n then f ⟨i.val, h⟩ else lastVal

private lemma snocFn_castSucc {α : Type*} {n : ℕ} (f : Fin n → α) (a : α)
    (i : Fin n) : snocFn f a i.castSucc = f i := dif_pos i.isLt

private lemma snocFn_last {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) :
    snocFn f a (Fin.last n) = a := dif_neg (lt_irrefl n)

private def snocGen {G : Type u} [One G] {q : ℕ} (x : Gen G q) : Gen G (q + 1) :=
  if h0 : x.1.val = 0 then
    ⟨0, snocFn (valOf x) (valOf x 0)⟩
  else
    ⟨x.1.castSucc, fun j =>
      if hj : j.val < q - x.1.val then
        x.2 (Fin.cast (arity_of_ne_zero h0).symm ⟨j.val, hj⟩)
      else 1⟩

private lemma snocGen_fst {G : Type u} [One G] {q : ℕ} (x : Gen G q) :
    (snocGen x).1 = x.1.castSucc := by
  unfold snocGen
  split_ifs with h0
  · exact Fin.ext h0.symm
  · rfl

private lemma valOf_snocGen_castSucc {G : Type u} [One G] {q : ℕ} (x : Gen G q)
    (i : Fin (q + 1)) : valOf (snocGen x) i.castSucc = valOf x i := by
  rcases x with ⟨l, f⟩
  by_cases h0 : l.val = 0
  · simp [snocGen, h0, valOf_zero, snocFn_castSucc]
  · have h0' : l.castSucc.val ≠ 0 := h0
    have hs : snocGen (⟨l, f⟩ : Gen G q) =
        ⟨l.castSucc, fun j => if hj : j.val < q - l.val then
          f (Fin.cast (arity_of_ne_zero h0).symm ⟨j.val, hj⟩) else 1⟩ := dif_neg h0
    rw [hs]
    by_cases hi : l.val < i.val
    · have hi' : l.castSucc.val < i.castSucc.val := hi
      have hj : i.val - l.val - 1 < q - l.val := by omega
      simp only [valOf, h0, hi, ↓reduceDIte, Fin.val_castSucc, Fin.val_cast, hj]
    · have hi' : ¬ l.castSucc.val < i.castSucc.val := hi
      simp only [valOf, h0, h0', hi, hi', ↓reduceDIte]

private lemma valOf_snocGen_last {G : Type u} [One G] {q : ℕ} (x : Gen G q) :
    valOf (snocGen x) (Fin.last (q + 1)) = epsGen x := by
  rcases x with ⟨l, f⟩
  by_cases h0 : l.val = 0
  · have hs : snocGen (⟨l, f⟩ : Gen G q) =
        ⟨0, snocFn (valOf ⟨l, f⟩) (valOf ⟨l, f⟩ 0)⟩ := dif_pos h0
    rw [hs, valOf_zero, snocFn_last, epsGen, if_pos h0]
  · have hs : snocGen (⟨l, f⟩ : Gen G q) =
        ⟨l.castSucc, fun j => if hj : j.val < q - l.val then
          f (Fin.cast (arity_of_ne_zero h0).symm ⟨j.val, hj⟩) else 1⟩ := dif_neg h0
    rw [hs, epsGen, if_neg h0]
    have hnot : ¬ (q + 1 - l.val - 1 < q - l.val) := by have := l.isLt; omega
    simp only [valOf, h0, l.isLt, ↓reduceDIte, Fin.val_castSucc, Fin.val_last,
      Fin.val_cast, hnot]

private def liftH {G : Type u} [Group G] {q : ℕ} : FreeGroup (Gen G q) →* SD G q :=
  FreeGroup.lift (fun x => ⟨FreeGroup.of (snocGen x), epsGen x⟩)

private def hMap {G : Type u} [Group G] (q : ℕ) (w : FreeGroup (Gen G q)) :
    FreeGroup (Gen G (q + 1)) :=
  (liftH w).fst

private lemma liftH_snd {G : Type u} [Group G] {q : ℕ} (w : FreeGroup (Gen G q)) :
    (liftH w).snd = eps w := by
  let sndHom : SD G q →* G :=
    { toFun := SD.snd, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have : sndHom.comp (liftH (G := G) (q := q)) = eps := by
    apply FreeGroup.ext_hom
    intro x
    rfl
  exact DFunLike.congr_fun this w

private lemma hMap_one {G : Type u} [Group G] (q : ℕ) :
    hMap (G := G) q 1 = 1 := rfl

private lemma hMap_mul {G : Type u} [Group G] (q : ℕ)
    (u v : FreeGroup (Gen G q)) :
    hMap q (u * v) = act (eps v) (hMap q u) * hMap q v := by
  change (liftH (u * v)).fst = _
  rw [map_mul]
  change act (liftH v).snd (liftH u).fst * (liftH v).fst = _
  rw [liftH_snd]
  rfl

private lemma hMap_inv {G : Type u} [Group G] (q : ℕ) (u : FreeGroup (Gen G q)) :
    hMap q u⁻¹ = act (eps u)⁻¹ (hMap q u)⁻¹ := by
  change (liftH u⁻¹).fst = _
  rw [map_inv]
  change act (liftH u).snd⁻¹ (liftH u).fst⁻¹ = _
  rw [liftH_snd]
  rfl

private lemma hMap_mkA {G : Type u} [Group G] (q : ℕ) (p : Fin (q + 1) → G) :
    hMap q (mkA p) = mkA (snocFn p (p 0)) := by
  change (FreeGroup.lift (fun x : Gen G q =>
    SD.mk (FreeGroup.of (snocGen x)) (epsGen x)) (FreeGroup.of ⟨0, p⟩)).fst = _
  rw [FreeGroup.lift_apply_of]
  rfl

private lemma hMap_elemP {G : Type u} [Group G] (q : ℕ) (l : Fin (q + 1))
    (f : Fin (q + 1) → G) :
    hMap q (elemP l f) = elemP l.castSucc (snocFn f 1) := by
  unfold elemP
  by_cases h0 : l.val = 0
  · obtain rfl : l = 0 := Fin.ext h0
    simp only [Fin.val_zero, ↓reduceDIte, Fin.castSucc_zero, hMap_mkA]
    congr 1
    funext i
    by_cases hi : i.val < q + 1
    · simp [snocFn, hi]
    · have hne : i.val ≠ 0 := by omega
      simp [snocFn, hi, hne]
  · have h0' : l.castSucc.val ≠ 0 := h0
    simp only [h0, h0', ↓reduceDIte, hMap, liftH, FreeGroup.lift_apply_of, snocGen]
    apply congrArg FreeGroup.of
    refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
    simp only [snocFn, Fin.val_castSucc]
    by_cases hj : j.val < q - l.val
    · have hlt : l.val + 1 + j.val < q + 1 := by omega
      rw [dif_pos hj, dif_pos hlt]
      rfl
    · have hnlt : ¬ (l.val + 1 + j.val < q + 1) := by omega
      rw [dif_neg hj, dif_neg hnlt]

private def castSuccOrderHom (q : ℕ) : Fin (q + 1) →o Fin (q + 2) :=
  ⟨Fin.castSucc, fun _ _ h => h⟩

private lemma fiberList_castSucc_eq {q : ℕ} (l : Fin (q + 1)) :
    fiberList (castSuccOrderHom q) l.castSucc = [l] := by
  have : fiberList (castSuccOrderHom q) l.castSucc =
      fiberList (OrderHom.id : Fin (q + 1) →o Fin (q + 1)) l := by
    unfold fiberList
    congr 1
    funext r
    change (r.castSucc == l.castSucc) = (r == l); simp
  rw [this, fiberList_id]

private lemma pull_castSucc_act {G : Type u} [Group G] {q : ℕ} (t : G) :
    (pull (G := G) (castSuccOrderHom q)).comp (act t) = pull (castSuccOrderHom q) := by
  apply FreeGroup.ext_hom
  intro x
  simp only [MonoidHom.comp_apply, act, FreeGroup.map.of, pull, FreeGroup.lift_apply_of, pullGen]
  have h1 : (actGen t x).1 = x.1 := by unfold actGen; split_ifs <;> rfl
  have hv : ∀ i : Fin (q + 1), valOf (actGen t x) i.castSucc = valOf x i.castSucc := by
    intro i
    rw [valOf_actGen]
    have hne : i.castSucc ≠ Fin.last (q + 1) := ne_of_lt (Fin.castSucc_lt_last i)
    simp [hne]
  have hv0 : valOf (actGen t x) 0 = valOf x 0 := hv 0
  rw [h1]
  split_ifs with h0
  · have hfn1 : valOf (actGen t x) ∘ castSuccOrderHom q =
        valOf x ∘ castSuccOrderHom q := funext hv
    have hfn2 : (fun i : Fin (q + 1) => (valOf (actGen t x) 0)⁻¹ *
          valOf (actGen t x) (castSuccOrderHom q i)) =
        (fun i : Fin (q + 1) => (valOf x 0)⁻¹ * valOf x (castSuccOrderHom q i)) := by
      funext i
      exact congrArg₂ (· * ·) (congrArg Inv.inv hv0) (hv i)
    rw [hfn1, hfn2]
    congr 1
    unfold prodFiber
    congr 1
    apply List.map_congr_left
    intro r _
    apply elemP_congr
    intro i _
    simp only [Function.comp_apply, hv0]
    exact congrArg _ (hv i)
  · unfold prodFiber
    congr 1
    apply List.map_congr_left
    intro r _
    apply elemP_congr
    intro i _
    exact hv i

private lemma pull_castSucc_hMap {G : Type u} [Group G] (q : ℕ)
    (w : FreeGroup (Gen G q)) :
    pull (castSuccOrderHom q) (hMap q w) = w := by
  let φ : SD G q →* FreeGroup (Gen G q) :=
    { toFun := fun s => pull (castSuccOrderHom q) s.fst
      map_one' := map_one _
      map_mul' := fun a b => by
        change pull (castSuccOrderHom q) (act b.snd a.fst * b.fst) = _
        rw [map_mul]
        have hact : pull (castSuccOrderHom q) (act b.snd a.fst) =
            pull (castSuccOrderHom q) a.fst :=
          DFunLike.congr_fun (pull_castSucc_act (G := G) (q := q) b.snd) a.fst
        rw [hact] }
  have hcomp : φ.comp (liftH (G := G) (q := q)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, liftH, FreeGroup.lift_apply_of]
    change pull (castSuccOrderHom q) (FreeGroup.of (snocGen x)) = FreeGroup.of x
    simp only [pull, FreeGroup.lift_apply_of, pullGen, snocGen_fst, Fin.val_castSucc]
    have hv : valOf (snocGen x) ∘ castSuccOrderHom q = valOf x :=
      funext (valOf_snocGen_castSucc x)
    have hv0 : valOf (snocGen x) 0 = valOf x 0 := valOf_snocGen_castSucc x 0
    split_ifs with h0
    · have h0x : x.1.castSucc = 0 := Fin.ext h0
      rw [hv, hv0]
      have hpf : prodFiber (castSuccOrderHom q) 0
            (fun j => (valOf x 0)⁻¹ * valOf (snocGen x) j) =
          elemP 0 (fun i => (valOf x 0)⁻¹ * valOf x i) := by
        unfold prodFiber
        rw [show (0 : Fin (q + 2)) = (0 : Fin (q + 1)).castSucc from rfl,
          fiberList_castSucc_eq]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        apply elemP_congr
        intro i _
        exact congrArg ((valOf x 0)⁻¹ * ·) (valOf_snocGen_castSucc x i)
      have hfn2 : (fun i : Fin (q + 1) =>
            (valOf x 0)⁻¹ * valOf (snocGen x) (castSuccOrderHom q i)) =
          fun i => (valOf x 0)⁻¹ * valOf x i :=
        funext (fun i => congrArg ((valOf x 0)⁻¹ * ·) (valOf_snocGen_castSucc x i))
      rw [hpf, hfn2, elemP_zero_of_one _ (inv_mul_cancel (valOf x 0))]
      rw [inv_mul_cancel_right]
      exact (gen_eq_of_valOf_zero x h0).symm
    · unfold prodFiber
      rw [fiberList_castSucc_eq]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [show valOf (snocGen x) ∘ castSuccOrderHom q = valOf x from hv]
      exact elemP_valOf_ne_zero x h0
  exact DFunLike.congr_fun hcomp w

private def hm1 {G : Type u} [Group G] (g : G) : FreeGroup (Gen G 0) :=
  mkA (fun _ => g) * (mkA (fun _ => 1))⁻¹

private lemma hm1_one {G : Type u} [Group G] : hm1 (1 : G) = 1 :=
  mul_inv_cancel _

private def deltaZero0 : Fin 1 →o Fin 2 :=
  ⟨fun _ => 1, fun _ _ _ => le_refl _⟩

private lemma pull_deltaZero0_hMap0 {G : Type u} [Group G] (w : FreeGroup (Gen G 0)) :
    pull deltaZero0 (hMap 0 w) = hm1 (eps w) := by
  have hgen : ∀ (z : FreeGroup (Gen G 0)) (t : G),
      pull deltaZero0 (act t (hMap 0 z)) = hm1 (eps z * t) * (hm1 t)⁻¹ := by
    intro z
    refine FreeGroup.induction_on
      (C := fun z => ∀ t : G,
        pull deltaZero0 (act t (hMap 0 z)) = hm1 (eps z * t) * (hm1 t)⁻¹)
      z ?_ ?_ ?_ ?_
    · intro t
      simp [hMap_one]
    · intro x t
      have hx0 : x.1.val = 0 := by omega
      have hof : FreeGroup.of x = mkA (valOf x) := gen_eq_of_valOf_zero x hx0
      rw [hof, hMap_mkA, act_mkA, pull_mkA]
      have hfib : fiberList deltaZero0 0 = [] := rfl
      have hpf : prodFiber deltaZero0 0
          (fun j => (modLast t (snocFn (valOf x) (valOf x 0)) 0)⁻¹ *
            modLast t (snocFn (valOf x) (valOf x 0)) j) = 1 := by
        simp [prodFiber, hfib]
      rw [hpf, mul_one, eps_mkA]
      have hm0 : modLast t (snocFn (valOf x) (valOf x 0)) 0 = valOf x 0 := rfl
      have hm1v : modLast t (snocFn (valOf x) (valOf x 0)) 1 = valOf x 0 * t := rfl
      have hlhs1 : modLast t (snocFn (valOf x) (valOf x 0)) ∘ deltaZero0 =
          fun _ => valOf x 0 * t := funext (fun _ => hm1v)
      have hlhs2 : (fun i : Fin 1 =>
            (modLast t (snocFn (valOf x) (valOf x 0)) 0)⁻¹ *
              modLast t (snocFn (valOf x) (valOf x 0)) (deltaZero0 i)) =
          fun _ => t := by
        funext _
        change (modLast t (snocFn (valOf x) (valOf x 0)) 0)⁻¹ *
          modLast t (snocFn (valOf x) (valOf x 0)) 1 = t
        rw [hm0, hm1v, inv_mul_cancel_left]
      rw [hlhs1, hlhs2]
      simp [hm1, mul_assoc]
    · intro x ih t
      rw [hMap_inv, map_inv (act _), map_inv (act t), act_mul, map_inv (pull _),
        ih ((eps (FreeGroup.of x))⁻¹ * t)]
      simp only [map_inv, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    · intro u v ihu ihv t
      rw [hMap_mul, map_mul, act_mul, map_mul, ihu (eps v * t), ihv t, map_mul]
      simp only [mul_assoc, inv_mul_cancel_left]
  have := hgen w 1
  simpa [act_one, hm1_one] using this

private def faceOrd {n : ℕ} (i : Fin (n + 2)) : Fin (n + 1) →o Fin (n + 2) :=
  ⟨i.succAbove, i.succAboveOrderEmb.monotone⟩

private lemma faceOrd_castSucc_castSucc {q : ℕ} (i : Fin (q + 2)) (r : Fin (q + 1)) :
    faceOrd i.castSucc r.castSucc = (faceOrd i r).castSucc := by
  apply Fin.ext
  change (i.castSucc.succAbove r.castSucc).val = (i.succAbove r).val
  by_cases h : r.val < i.val
  · have h1 : r.castSucc < i := h
    have h2 : r.castSucc.castSucc < i.castSucc := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
    rfl
  · have h1 : i ≤ r.castSucc := le_of_not_gt h
    have h2 : i.castSucc ≤ r.castSucc.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
    rfl

private lemma faceOrd_castSucc_last {q : ℕ} (i : Fin (q + 2)) :
    faceOrd i.castSucc (Fin.last (q + 1)) = Fin.last (q + 2) := by
  apply Fin.ext
  change (i.castSucc.succAbove (Fin.last (q + 1))).val = q + 2
  have h : i.castSucc ≤ (Fin.last (q + 1)).castSucc :=
    Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)
  rw [Fin.succAbove_of_le_castSucc _ _ h]
  rfl

private lemma faceOrd_castSucc_eq_last_iff {q : ℕ} (i : Fin (q + 2))
    (r : Fin (q + 2)) :
    faceOrd i.castSucc r = Fin.last (q + 2) ↔ r = Fin.last (q + 1) := by
  refine ⟨fun h => ?_, fun h => h ▸ faceOrd_castSucc_last i⟩
  rcases Fin.eq_castSucc_or_eq_last r with ⟨r₀, rfl⟩ | hlast
  · rw [faceOrd_castSucc_castSucc] at h
    exact absurd h (ne_of_lt (Fin.castSucc_lt_last _))
  · exact hlast

private lemma fiberList_faceOrd_castSucc {q : ℕ} (i : Fin (q + 2)) (l : Fin (q + 2)) :
    fiberList (faceOrd i.castSucc) l.castSucc =
      (fiberList (faceOrd i) l).map Fin.castSucc := by
  unfold fiberList
  rw [List.finRange_succ_last, List.filter_append, List.filter_map]
  have hlast : [Fin.last (q + 1)].filter
      (fun r => (faceOrd i.castSucc r == l.castSucc)) = [] := by
    simp only [List.filter_cons, List.filter_nil, faceOrd_castSucc_last, beq_iff_eq]
    rw [if_neg (ne_of_gt (Fin.castSucc_lt_last l))]
  rw [hlast, List.append_nil]
  congr 1
  congr 1
  funext r
  simp [Function.comp_apply, faceOrd_castSucc_castSucc]

private lemma pull_faceOrd_castSucc_act {G : Type u} [Group G] {q : ℕ}
    (i : Fin (q + 2)) (t : G) :
    (pull (G := G) (faceOrd i.castSucc)).comp (act t) =
      (act t).comp (pull (faceOrd i.castSucc)) := by
  apply FreeGroup.ext_hom
  intro x
  simp only [MonoidHom.comp_apply, act, FreeGroup.map.of, pull, FreeGroup.lift_apply_of, pullGen]
  have h1 : (actGen t x).1 = x.1 := by unfold actGen; split_ifs <;> rfl
  have hv0 : valOf (actGen t x) 0 = valOf x 0 := by
    rw [valOf_actGen]
    have : (0 : Fin (q + 3)) ≠ Fin.last (q + 2) := fun h => by
      have := congrArg Fin.val h; simp at this
    simp [this]
  rw [h1]
  split_ifs with h0
  · change _ = act t _
    simp only [map_mul, map_inv, act_mkA]
    have hfn1 : valOf (actGen t x) ∘ faceOrd i.castSucc =
        modLast t (valOf x ∘ faceOrd i.castSucc) := by
      funext r
      simp only [Function.comp_apply, valOf_actGen, modLast,
        faceOrd_castSucc_eq_last_iff, h0]
      have : 0 < q + 2 := by omega
      simp [this]
    have hfn2 : (fun r : Fin (q + 2) => (valOf (actGen t x) 0)⁻¹ *
          valOf (actGen t x) (faceOrd i.castSucc r)) =
        modLast t (fun r : Fin (q + 2) => (valOf x 0)⁻¹ *
          valOf x (faceOrd i.castSucc r)) := by
      funext r
      simp only [hv0, valOf_actGen, modLast, faceOrd_castSucc_eq_last_iff, h0]
      have : 0 < q + 2 := by omega
      simp only [this, and_true]
      split_ifs <;> simp [mul_assoc]
    rw [hfn1, hfn2]
    congr 1
    unfold prodFiber
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [Function.comp_apply, act_elemP]
    apply elemP_congr
    intro s _
    simp only [Function.comp_apply, hv0, valOf_actGen, modLast,
      faceOrd_castSucc_eq_last_iff, h0]
    have : 0 < q + 2 := by omega
    simp only [this, and_true]
    split_ifs <;> simp [mul_assoc]
  · change _ = act t _
    unfold prodFiber
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    have hrx : faceOrd i.castSucc r = x.1 :=
      beq_iff_eq.mp (List.mem_filter.mp hr).2
    rw [Function.comp_apply, act_elemP]
    apply elemP_congr
    intro s hs
    simp only [Function.comp_apply, valOf_actGen, modLast,
      faceOrd_castSucc_eq_last_iff]
    by_cases hsLast : s = Fin.last (q + 1)
    · have hxlt : x.1.val < q + 2 := by
        have hlt : faceOrd i.castSucc r < faceOrd i.castSucc s :=
          (i.castSucc).succAboveOrderEmb.strictMono hs
        rw [hrx, hsLast, faceOrd_castSucc_last] at hlt
        exact hlt
      simp [hsLast, hxlt]
    · simp [hsLast]

private lemma hMap_prodFiber_faceOrd {G : Type u} [Group G] {q : ℕ}
    (i : Fin (q + 2)) (l : Fin (q + 2)) (f : Fin (q + 2) → G) :
    hMap q (prodFiber (faceOrd i) l f) =
      prodFiber (faceOrd i.castSucc) l.castSucc (snocFn f 1) := by
  unfold prodFiber
  rw [fiberList_faceOrd_castSucc, List.map_map]
  induction fiberList (faceOrd i) l with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons]
    have heps : eps ((List.map (fun s => elemP s (f ∘ faceOrd i)) rs).prod) = 1 := by
      rw [map_list_prod]
      apply list_prod_eq_one
      intro g hg
      rcases List.mem_map.mp hg with ⟨y, hy, rfl⟩
      rcases List.mem_map.mp hy with ⟨s, _, rfl⟩
      exact eps_elemP s _
    rw [hMap_mul, heps, act_one, ih, hMap_elemP]
    congr 1
    apply elemP_congr
    intro s _
    rcases Fin.eq_castSucc_or_eq_last s with ⟨s₀, rfl⟩ | rfl
    · simp [Function.comp_apply, faceOrd_castSucc_castSucc, snocFn_castSucc]
    · simp [Function.comp_apply, faceOrd_castSucc_last, snocFn_last]

private lemma pull_faceOrd_castSucc_hMap {G : Type u} [Group G] (q : ℕ)
    (i : Fin (q + 2)) (w : FreeGroup (Gen G (q + 1))) :
    pull (faceOrd i.castSucc) (hMap (q + 1) w) = hMap q (pull (faceOrd i) w) := by
  let sdPull : SD G (q + 1) →* SD G q :=
    { toFun := fun s => ⟨pull (faceOrd i.castSucc) s.fst, s.snd⟩
      map_one' := by
        change (⟨pull (faceOrd i.castSucc) 1, 1⟩ : SD G q) = ⟨1, 1⟩
        simp
      map_mul' := fun a b => by
        change (⟨pull (faceOrd i.castSucc) (act b.snd a.fst * b.fst),
            a.snd * b.snd⟩ : SD G q) =
          ⟨act b.snd (pull (faceOrd i.castSucc) a.fst) *
            pull (faceOrd i.castSucc) b.fst, a.snd * b.snd⟩
        have hact := DFunLike.congr_fun
          (pull_faceOrd_castSucc_act (G := G) (q := q) i b.snd) a.fst
        simp only [MonoidHom.comp_apply] at hact
        rw [map_mul, hact] }
  have hcomp : sdPull.comp (liftH (G := G) (q := q + 1)) =
      (liftH (G := G) (q := q)).comp (pull (faceOrd i)) := by
    apply FreeGroup.ext_hom
    intro x
    have hsnd : epsGen x = (liftH (pull (faceOrd i) (FreeGroup.of x))).snd := by
      rw [liftH_snd]
      have he := DFunLike.congr_fun (eps_pull (G := G) (faceOrd i)) (FreeGroup.of x)
      simp only [MonoidHom.comp_apply] at he
      rw [he]
      exact FreeGroup.lift_apply_of.symm
    have hfst : pull (faceOrd i.castSucc) (FreeGroup.of (snocGen x)) =
        hMap q (pull (faceOrd i) (FreeGroup.of x)) := by
      simp only [pull, FreeGroup.lift_apply_of, pullGen, snocGen_fst, Fin.val_castSucc]
      have hvs : valOf (snocGen x) = snocFn (valOf x) (epsGen x) := by
        funext j
        rcases Fin.eq_castSucc_or_eq_last j with
          ⟨j₀, rfl⟩ | rfl
        · rw [valOf_snocGen_castSucc, snocFn_castSucc]
        · rw [valOf_snocGen_last, snocFn_last]
      split_ifs with h0
      · set p := valOf x
        set g : Fin (q + 2) → G := fun j => (p 0)⁻¹ * p j
        have hepsx : epsGen x = p 0 := if_pos h0
        have hv0 : valOf (snocGen x) 0 = p 0 := valOf_snocGen_castSucc x 0
        rw [hMap_mul, eps_prodFiber, act_one,
          hMap_prodFiber_faceOrd i 0 g, hMap_mul, hMap_inv]
        rw [map_inv (eps (G := G) (q := q))]
        rw [eps_mkA, hMap_mkA, hMap_mkA, act_mkA, map_inv (act _), act_mkA]
        congr 1
        · congr 1
          · congr 1
            funext r
            rcases Fin.eq_castSucc_or_eq_last r with
              ⟨r₀, rfl⟩ | rfl
            · have hne : r₀.castSucc ≠ Fin.last (q + 1) :=
                ne_of_lt (Fin.castSucc_lt_last r₀)
              simp [Function.comp_apply, faceOrd_castSucc_castSucc, hvs,
                snocFn_castSucc, modLast, hne]
            · simp [Function.comp_apply, faceOrd_castSucc_last, hvs, hepsx,
                snocFn_last, modLast]
          · congr 2
            funext r
            rcases Fin.eq_castSucc_or_eq_last r with
              ⟨r₀, rfl⟩ | rfl
            · have hne : r₀.castSucc ≠ Fin.last (q + 1) :=
                ne_of_lt (Fin.castSucc_lt_last r₀)
              simp [hv0, faceOrd_castSucc_castSucc, hvs, snocFn_castSucc,
                modLast, hne]
            · simp [hv0, faceOrd_castSucc_last, hvs, hepsx, snocFn_last,
                modLast]
        · congr 1
          funext j
          rcases Fin.eq_castSucc_or_eq_last j with
            ⟨j₀, rfl⟩ | rfl
          · simp [hv0, hvs, snocFn_castSucc, g]
          · simp [hv0, hvs, hepsx, snocFn_last]
      · have hepsx : epsGen x = 1 := if_neg h0
        rw [hvs, hepsx, hMap_prodFiber_faceOrd i x.1 (valOf x)]
    simp only [MonoidHom.comp_apply, liftH, FreeGroup.lift_apply_of]
    change SD.mk (pull (faceOrd i.castSucc) (FreeGroup.of (snocGen x))) (epsGen x) =
      liftH (pull (faceOrd i) (FreeGroup.of x))
    rw [hfst, hsnd]; rfl
  exact congrArg SD.fst (DFunLike.congr_fun hcomp w)

/-! ### Assembling the functorial simplicial group resolution -/

private def resObj (G : GrpCat.{u}) : SimplicialObject GrpCat.{u} where
  obj Δ := GrpCat.of (FreeGroup (Gen G Δ.unop.len))
  map f := GrpCat.ofHom (pull (SimplexCategory.rev.map f.unop).toOrderHom)
  map_id Δ := GrpCat.hom_ext (by
    change pull (SimplexCategory.rev.map (𝟙 Δ.unop)).toOrderHom = MonoidHom.id _
    rw [SimplexCategory.rev.map_id]
    exact pull_id)
  map_comp f g := GrpCat.hom_ext (by
    change pull (SimplexCategory.rev.map (g.unop ≫ f.unop)).toOrderHom =
      (pull (SimplexCategory.rev.map g.unop).toOrderHom).comp
        (pull (SimplexCategory.rev.map f.unop).toOrderHom)
    rw [SimplexCategory.rev.map_comp]
    exact (pull_comp _ _).symm)

private def resFunctor : GrpCat.{u} ⥤ SimplicialObject GrpCat.{u} where
  obj := resObj
  map φ :=
    { app := fun Δ => GrpCat.ofHom (mapFG φ.hom)
      naturality := fun _ _ f => GrpCat.hom_ext
        (mapFG_pull φ.hom (SimplexCategory.rev.map f.unop).toOrderHom) }
  map_id _ := NatTrans.ext (funext fun _ =>
    GrpCat.hom_ext (FreeGroup.ext_hom _ _ (fun x => by cases x; rfl)))
  map_comp _ _ := NatTrans.ext (funext fun _ =>
    GrpCat.hom_ext (FreeGroup.ext_hom _ _ (fun x => by cases x; rfl)))

private def resAug : resFunctor.{u} ⟶ SimplicialObject.const GrpCat.{u} where
  app _ :=
    { app := fun _ => GrpCat.ofHom eps
      naturality := fun _ _ f =>
        GrpCat.hom_ext (eps_pull (SimplexCategory.rev.map f.unop).toOrderHom) }
  naturality _ _ φ := NatTrans.ext (funext fun _ =>
    GrpCat.hom_ext (eps_mapFG φ.hom))

private def coprodInj (q : ℕ) (l : Fin (q + 1)) :
    OMA.S_mo_393849.freeGroupPowFunctor.{u} (arity q l) ⟶
      resFunctor.{u} ⋙ (evaluation SimplexCategoryᵒᵖ GrpCat.{u}).obj (op ⦋q⦌) where
  app G := GrpCat.ofHom (FreeGroup.map (fun t => (⟨l, t⟩ : Gen G q)))
  naturality _ _ _ := GrpCat.hom_ext (FreeGroup.ext_hom _ _ (fun _ => rfl))

private def levelColimit (q : ℕ) (G : GrpCat.{u}) :
    IsColimit (Cofan.mk ((resObj G) _⦋q⦌) (fun l => (coprodInj q l).app G)) :=
  Cofan.IsColimit.mk _
    (fun s => GrpCat.ofHom (FreeGroup.lift (fun x => (s.inj x.1) (FreeGroup.of x.2))))
    (fun s l => GrpCat.hom_ext (FreeGroup.ext_hom _ _ (fun t => by
      change (FreeGroup.lift (fun x : Gen G q => (s.inj x.1) (FreeGroup.of x.2)))
        ((FreeGroup.map (fun t => (⟨l, t⟩ : Gen G q))) (FreeGroup.of t)) =
        (s.inj l) (FreeGroup.of t)
      rw [FreeGroup.map.of, FreeGroup.lift_apply_of])))
    (fun s m hm => GrpCat.hom_ext (FreeGroup.ext_hom _ _ (fun ⟨l, t⟩ => by
      have hl := DFunLike.congr_fun (congrArg GrpCat.Hom.hom (hm l)) (FreeGroup.of t)
      change m.hom ((FreeGroup.map (fun t => (⟨l, t⟩ : Gen G q))) (FreeGroup.of t)) =
        (s.inj l) (FreeGroup.of t) at hl
      rw [FreeGroup.map.of] at hl
      change m.hom (FreeGroup.of ⟨l, t⟩) =
        (FreeGroup.lift (fun x : Gen G q => (s.inj x.1) (FreeGroup.of x.2)))
          (FreeGroup.of ⟨l, t⟩)
      rw [FreeGroup.lift_apply_of]
      exact hl)))

private lemma resObj_δ_apply (G : GrpCat.{u}) {n : ℕ} (i : Fin (n + 2))
    (w : FreeGroup (Gen G (n + 1))) :
    (resObj G).δ i w = pull (faceOrd i.rev) w := by
  change pull (SimplexCategory.rev.map (SimplexCategory.δ i)).toOrderHom w = _
  rw [SimplexCategory.rev_map_δ]
  rfl

private lemma resObj_δ_zero_hMap (G : GrpCat.{u}) (q : ℕ)
    (w : FreeGroup (Gen G q)) :
    (resObj G).δ 0 (hMap q w) = w := by
  rw [resObj_δ_apply, Fin.rev_zero]
  have hord : faceOrd (Fin.last (q + 1)) = castSuccOrderHom q := by
    ext r
    change ((Fin.last (q + 1)).succAbove r).val = r.val
    rw [Fin.succAbove_last]; rfl
  rw [hord]
  exact pull_castSucc_hMap q w

private theorem isResolution (G : GrpCat.{u}) :
    OMA.S_mo_393849.IsSimplicialGroupResolution (resAug.app G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    exact ⟨mkA (fun _ => g), eps_mkA (fun _ => g)⟩
  · intro (x : FreeGroup (Gen G 0)) hx
    refine ⟨hMap 0 x, resObj_δ_zero_hMap G 0 x, ?_⟩
    change (resObj G).δ 1 (hMap 0 x) = 1
    rw [resObj_δ_apply]
    have hrev : (1 : Fin 2).rev = 0 := rfl
    have hord : faceOrd (0 : Fin 2) = deltaZero0 := by
      ext r; fin_cases r; rfl
    rw [hrev, hord, pull_deltaZero0_hMap0]
    have hxe : eps x = 1 := hx
    rw [hxe, hm1_one]; rfl
  · intro q (x : FreeGroup (Gen G (q + 1))) hx
    refine ⟨hMap (q + 1) x, resObj_δ_zero_hMap G (q + 1) x, ?_⟩
    intro i
    change (resObj G).δ i.succ (hMap (q + 1) x) = 1
    rw [resObj_δ_apply, Fin.rev_succ, pull_faceOrd_castSucc_hMap]
    have hi : pull (faceOrd i.rev) x = 1 := by
      rw [← resObj_δ_apply G i x]
      exact hx i
    rw [hi, hMap_one]; rfl

end MO393849Proof

theorem OMA.solution : type_of% @OMA.S_mo_393849.main :=
  ⟨MO393849Proof.resFunctor, MO393849Proof.resAug,
    fun q => ⟨q + 1, MO393849Proof.arity q, MO393849Proof.coprodInj q,
      fun G => ⟨MO393849Proof.levelColimit q G⟩⟩,
    MO393849Proof.isResolution⟩
