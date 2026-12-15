import OMAStatements.S_mo_489707

open Filter Topology

namespace OMA_mo_489707

/-! ### Section 1: Combinatorial parity and Kuhn triangulation Sperner lemma -/

section Sperner

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
private lemma card_mod_two_eq_zero_of_involution {α : Type*} [DecidableEq α]
    (T : Finset α) (f : α → α)
    (hmem : ∀ x ∈ T, f x ∈ T)
    (hinv : ∀ x ∈ T, f (f x) = x)
    (hne : ∀ x ∈ T, f x ≠ x) :
    T.card % 2 = 0 := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
      by_cases hneT : T.Nonempty
      · obtain ⟨x, hx⟩ := hneT
        have hfx : f x ∈ T := hmem x hx
        have hfx_ne : f x ≠ x := hne x hx
        let T' : Finset α := (T.erase x).erase (f x)
        have hfx_mem : f x ∈ T.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
        have hcard' : T'.card + 2 = T.card := by
          have h1 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
          have h2 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hfx_mem
          omega
        have hmem' : ∀ y ∈ T', f y ∈ T' := by
          intro y hy
          have hy1 : y ≠ f x ∧ y ∈ T.erase x := Finset.mem_erase.mp hy
          have hy2 : y ≠ x ∧ y ∈ T := Finset.mem_erase.mp hy1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
          · intro heq
            have := congr_arg f heq
            rw [hinv y hy2.2, hinv x hx] at this
            exact hy2.1 this
          · intro heq
            have := congr_arg f heq
            rw [hinv y hy2.2] at this
            exact hy1.1 this
        have hinv' : ∀ y ∈ T', f (f y) = y := fun y hy =>
          hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        have hne' : ∀ y ∈ T', f y ≠ y := fun y hy =>
          hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        have hlt : T'.card < n := by omega
        have hrec := ih T'.card hlt T' hmem' hinv' hne' rfl
        omega
      · rw [← hn, Finset.not_nonempty_iff_eq_empty.mp hneT]
        simp

/-- If `S \ B` admits a fixed-point-free involution, then `|S| ≡ |B| (mod 2)`. -/
private lemma card_mod_two_eq_of_involution {α : Type*} [DecidableEq α]
    (S B : Finset α) (hsub : B ⊆ S) (f : α → α)
    (hmem : ∀ x ∈ S \ B, f x ∈ S \ B)
    (hinv : ∀ x ∈ S \ B, f (f x) = x)
    (hne : ∀ x ∈ S \ B, f x ≠ x) :
    S.card % 2 = B.card % 2 := by
  have heven : (S \ B).card % 2 = 0 := card_mod_two_eq_zero_of_involution (S \ B) f hmem hinv hne
  have hadd : (S \ B).card + B.card = S.card := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- Monotonicity predicate for integer grid points in `{0, ..., N}^m`. -/
private def IsMono {m N : ℕ} (a : Fin m → Fin (N + 1)) : Prop :=
  ∀ i j : Fin m, i ≤ j → (a i).1 ≤ (a j).1

/-- Barycentric integer coordinates of a monotone grid point `a : Fin m → Fin (N + 1)`. -/
private def baryCoord {m N : ℕ} (a : Fin m → Fin (N + 1)) (i : Fin (m + 1)) : ℕ :=
  if hi0 : i.1 = 0 then
    if hm : 0 < m then (a ⟨0, hm⟩).1 else N
  else if him : i.1 < m then
    (a ⟨i.1, him⟩).1 - (a ⟨i.1 - 1, by omega⟩).1
  else
    N - (a ⟨m - 1, by omega⟩).1

/-- Sperner boundary condition on monotone grid vertices. -/
private def IsSperner {m N : ℕ} (c : (Fin m → Fin (N + 1)) → Fin (m + 1)) : Prop :=
  ∀ a : Fin m → Fin (N + 1), IsMono a → ∀ i : Fin (m + 1), baryCoord a i = 0 → c a ≠ i

/-- Raw Kuhn simplex represented by base point in `{0, ..., N-1}^m` and permutation of `Fin m`. -/
private abbrev RawSimplex (m N : ℕ) := (Fin m → Fin N) × Equiv.Perm (Fin m)

/-- Validity of a Kuhn simplex inside the monotone simplex `0 ≤ a_0 ≤ ... ≤ a_{m-1} ≤ N`. -/
private def IsValidSimplex {m N : ℕ} (s : RawSimplex m N) : Prop :=
  (∀ i j : Fin m, i ≤ j → (s.1 i).1 ≤ (s.1 j).1) ∧
  (∀ i j : Fin m, i < j → (s.1 i).1 = (s.1 j).1 → (s.2.symm j).1 < (s.2.symm i).1)

private noncomputable instance instDecidableIsValidSimplex {m N : ℕ} (s : RawSimplex m N) :
    Decidable (IsValidSimplex s) := Classical.dec _

/-- The `k`-th vertex (`0 ≤ k ≤ m`) of a Kuhn simplex `s`. -/
private def simplexVert {m N : ℕ} (s : RawSimplex m N) (k : Fin (m + 1)) :
    Fin m → Fin (N + 1) :=
  fun j => ⟨(s.1 j).1 + if (s.2.symm j).1 < k.1 then 1 else 0, by
    have := (s.1 j).2; split_ifs <;> omega⟩

/-- Every vertex of a valid Kuhn simplex is monotone. -/
private lemma isMono_simplexVert {m N : ℕ} {s : RawSimplex m N} (hs : IsValidSimplex s)
    (k : Fin (m + 1)) : IsMono (simplexVert s k) := by
  intro i j hij
  dsimp only [simplexVert]
  by_cases heq : i = j
  · subst heq; exact le_rfl
  · have hlt : i < j := lt_of_le_of_ne hij heq
    have hle := hs.1 i j hij
    by_cases hbase : (s.1 i).1 = (s.1 j).1
    · have hperm := hs.2 i j hlt hbase
      split_ifs <;> omega
    · split_ifs <;> omega

/-- Every coordinate of `simplexVert s k` lies in `{s.1 j, s.1 j + 1}`. -/
private lemma simplexVert_bounds {m N : ℕ} (s : RawSimplex m N) (k : Fin (m + 1)) (j : Fin m) :
    (s.1 j).1 ≤ (simplexVert s k j).1 ∧ (simplexVert s k j).1 ≤ (s.1 j).1 + 1 := by
  dsimp only [simplexVert]
  split_ifs <;> omega

/-- Sum of `baryCoord a i` equals `N` for any monotone `a`. -/
private lemma sum_baryCoord {m N : ℕ} (a : Fin m → Fin (N + 1)) (ha : IsMono a) :
    ∑ i : Fin (m + 1), baryCoord a i = N := by
  induction m with
  | zero =>
      simp [baryCoord]
  | succ m ih =>
      let a' : Fin m → Fin (N + 1) := fun j => a j.castSucc
      have ha' : IsMono a' := fun i j hij => ha i.castSucc j.castSucc hij
      have hrec := ih a' ha'
      rw [Fin.sum_univ_castSucc]
      have hlast : baryCoord a (Fin.last (m + 1)) = N - (a (Fin.last m)).1 := by
        simp only [baryCoord, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, lt_self_iff_false, Nat.add_sub_cancel]
        rfl
      have hfront : ∑ i : Fin (m + 1), baryCoord a i.castSucc = (a (Fin.last m)).1 := by
        cases m with
        | zero =>
            simp [baryCoord]
        | succ m' =>
            have hprefix : ∀ i : Fin (m' + 1), baryCoord a i.castSucc.castSucc = baryCoord a' i.castSucc := by
              intro i
              by_cases hi0 : i.1 = 0
              · simp [baryCoord, a', hi0]
              · have hi1 : i.1 < m' + 1 := i.2
                have hi2 : i.1 < m' + 2 := by omega
                simp [baryCoord, a', hi0, hi1, hi2]
                rfl
            rw [Fin.sum_univ_castSucc]
            have hsum_prev : ∑ i : Fin (m' + 1), baryCoord a' i.castSucc =
                N - baryCoord a' (Fin.last (m' + 1)) := by
              rw [Fin.sum_univ_castSucc] at hrec
              omega
            have hlast' : baryCoord a' (Fin.last (m' + 1)) = N - (a' (Fin.last m')).1 := by
              simp only [baryCoord, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                ↓reduceDIte, lt_self_iff_false, Nat.add_sub_cancel]
              rfl
            have hstep : baryCoord a (Fin.last (m' + 1)).castSucc =
                (a (Fin.last (m' + 1))).1 - (a' (Fin.last m')).1 := by
              dsimp only [baryCoord, a']
              have h1 : (Fin.last (m' + 1)).1 ≠ 0 := by simp
              have h2 : (Fin.last (m' + 1)).1 < m' + 2 := by simp
              simp only [Fin.val_castSucc, h1, ↓reduceDIte, h2]
              rfl
            have hle1 : (a' (Fin.last m')).1 ≤ (a (Fin.last (m' + 1))).1 :=
              ha (Fin.last m').castSucc (Fin.last (m' + 1)) (by simp [Fin.le_def])
            have hle2 : (a' (Fin.last m')).1 ≤ N := Nat.le_of_lt_succ (a' (Fin.last m')).2
            have hsum_eq : ∑ i : Fin (m' + 1), baryCoord a i.castSucc.castSucc =
                ∑ i : Fin (m' + 1), baryCoord a' i.castSucc :=
              Finset.sum_congr rfl fun i _ => hprefix i
            rw [hsum_eq, hsum_prev, hlast', hstep]
            omega
      rw [hfront, hlast]
      have hle : (a (Fin.last m)).1 ≤ N := Nat.le_of_lt_succ (a (Fin.last m)).2
      omega

/-- Cyclic left shift permutation on `Fin (m + 1)`: `k < m ↦ k + 1`, `m ↦ 0`. -/
private def cycleLeft (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun k := if h : k.1 < m then ⟨k.1 + 1, by omega⟩ else ⟨0, Nat.succ_pos m⟩
  invFun k := if h : 0 < k.1 then ⟨k.1 - 1, by omega⟩ else ⟨m, Nat.lt_succ_self m⟩
  left_inv k := by
    ext
    dsimp only
    by_cases h : k.1 < m
    · simp [h]
    · have hk : k.1 = m := by omega
      simp [hk]
  right_inv k := by
    ext
    dsimp only
    by_cases h : 0 < k.1
    · have hk : k.1 - 1 < m := by omega
      simp [h, hk]; omega
    · have hk : k.1 = 0 := by omega
      by_cases hm : 0 < m
      · simp [hk]
      · have hm0 : m = 0 := by omega
        subst hm0
        simp

/-- A simplex is pan-chromatic under `c` if its vertices realize all `m + 1` colors. -/
private def IsPan {m N : ℕ} (c : (Fin m → Fin (N + 1)) → Fin (m + 1)) (s : RawSimplex m N) : Prop :=
  Function.Bijective (fun k : Fin (m + 1) => c (simplexVert s k))

/-- A pair `(s, r)` is a door if dropping vertex `r` leaves the exact `m` colors `{0, ..., m-1}`. -/
private def IsDoor {m N : ℕ} (c : (Fin (m + 1) → Fin (N + 1)) → Fin (m + 2))
    (s : RawSimplex (m + 1) N) (r : Fin (m + 2)) : Prop :=
  ∀ col : Fin (m + 1), ∃ k : Fin (m + 2), k ≠ r ∧ c (simplexVert s k) = col.castSucc

private noncomputable local instance instDecidableIsPan {m N : ℕ}
    (c : (Fin m → Fin (N + 1)) → Fin (m + 1)) (s : RawSimplex m N) :
    Decidable (IsPan c s) := Classical.dec _

private noncomputable local instance instDecidableIsDoor {m N : ℕ}
    (c : (Fin (m + 1) → Fin (N + 1)) → Fin (m + 2))
    (s : RawSimplex (m + 1) N) (r : Fin (m + 2)) :
    Decidable (IsDoor c s r) := Classical.dec _

/-- For a fixed simplex `s`, the number of `r` with `IsDoor c s r` is `1` if `IsPan c s`, else `0` or `2`. -/
private lemma card_doors_per_simplex_mod_two {m N : ℕ}
    (c : (Fin (m + 1) → Fin (N + 1)) → Fin (m + 2)) (s : RawSimplex (m + 1) N) :
    (Finset.univ.filter (fun r : Fin (m + 2) => IsDoor c s r)).card % 2 =
      if IsPan c s then 1 else 0 := by
  classical
  let f : Fin (m + 2) → Fin (m + 2) := fun k => c (simplexVert s k)
  let D : Finset (Fin (m + 2)) := Finset.univ.filter (fun r : Fin (m + 2) => IsDoor c s r)
  by_cases hpan : IsPan c s
  · rw [if_pos hpan]
    obtain ⟨r₀, hr₀⟩ := hpan.2 (Fin.last (m + 1))
    have hDeq : D = {r₀} := by
      ext r
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdoor
        by_contra hne
        have hcol : (f r).1 < m + 1 := by
          have hne_last : f r ≠ Fin.last (m + 1) := by
            intro heq
            exact hne (hpan.1 (heq.trans hr₀.symm))
          have := (f r).2
          have : (f r).1 ≠ m + 1 := fun h => hne_last (Fin.ext h)
          omega
        obtain ⟨k, hkr, hfk⟩ := hdoor ⟨(f r).1, hcol⟩
        have heq : f k = f r := Fin.ext (by simpa [f] using congr_arg Fin.val hfk)
        exact hkr (hpan.1 heq)
      · rintro rfl col
        obtain ⟨k, hk⟩ := hpan.2 col.castSucc
        refine ⟨k, ?_, hk⟩
        intro heq
        subst heq
        have h1 : col.castSucc = Fin.last (m + 1) := hk.symm.trans hr₀
        have := congr_arg Fin.val h1
        simp at this
        omega
    change D.card % 2 = 1
    rw [hDeq, Finset.card_singleton]
  · rw [if_neg hpan]
    by_cases hDne : D.Nonempty
    · obtain ⟨r₁, hr₁⟩ := hDne
      have hdoor₁ : IsDoor c s r₁ := (Finset.mem_filter.mp hr₁).2
      have hfr1_lt : (f r₁).1 < m + 1 := by
        by_contra hge
        have hfr1_eq : f r₁ = Fin.last (m + 1) :=
          Fin.ext (by have := (f r₁).2; simp only [Fin.val_last]; omega)
        apply hpan
        have hsurj_f : Function.Surjective f := by
          intro y
          by_cases hyl : y = Fin.last (m + 1)
          · exact ⟨r₁, hfr1_eq.trans hyl.symm⟩
          · have hylt : y.1 < m + 1 := by
              have := y.2
              have : y.1 ≠ m + 1 := fun h => hyl (Fin.ext h)
              omega
            obtain ⟨k, _, hk⟩ := hdoor₁ ⟨y.1, hylt⟩
            exact ⟨k, Fin.ext (by simpa [f] using congr_arg Fin.val hk)⟩
        exact ⟨(Finite.injective_iff_surjective).mpr hsurj_f, hsurj_f⟩
      obtain ⟨r₂, hr2_ne, hfr2⟩ := hdoor₁ ⟨(f r₁).1, hfr1_lt⟩
      have hfeq : f r₂ = f r₁ := Fin.ext (by simpa [f] using congr_arg Fin.val hfr2)
      -- Show `f` is injective on `univ \ {r₁}` because `|univ \ {r₁}| = m + 1` and `f` covers `Fin (m + 1)`
      have hinj_rest : ∀ a b : Fin (m + 2), a ≠ r₁ → b ≠ r₁ → f a = f b → a = b := by
        let g : {k : Fin (m + 2) // k ≠ r₁} → Fin (m + 1) := fun k =>
          if hk : (f k.1).1 < m + 1 then ⟨(f k.1).1, hk⟩ else 0
        have hsurj : Function.Surjective g := by
          intro col
          obtain ⟨k, hkr, hk⟩ := hdoor₁ col
          refine ⟨⟨k, hkr⟩, ?_⟩
          have hlt : (f k).1 < m + 1 := by
            have := congr_arg Fin.val hk
            simp only [Fin.val_castSucc] at this
            dsimp only [f]
            omega
          ext
          simp only [g, hlt, ↓reduceDIte]
          exact congr_arg Fin.val hk
        have hcard_eq : Fintype.card {k : Fin (m + 2) // k ≠ r₁} = Fintype.card (Fin (m + 1)) := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, Fintype.card_fin]
          omega
        have hinj_g : Function.Injective g :=
          (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, hcard_eq⟩ |>.1
        have hlt_all : ∀ k : Fin (m + 2), k ≠ r₁ → (f k).1 < m + 1 := by
          intro k hkr
          by_contra hge
          have hfk_last : f k = Fin.last (m + 1) :=
            Fin.ext (by have := (f k).2; simp only [Fin.val_last]; omega)
          obtain ⟨k0, hk0_ne, hk0_eq⟩ := hdoor₁ 0
          have hk0_ne_k : k0 ≠ k := by
            intro heq
            subst heq
            have h1 : (0 : Fin (m + 1)).castSucc = Fin.last (m + 1) := hk0_eq.symm.trans hfk_last
            have := congr_arg Fin.val h1
            simp at this
          have hg0 : g ⟨k0, hk0_ne⟩ = 0 := by
            have hlt0 : (f k0).1 < m + 1 := by
              have := congr_arg Fin.val hk0_eq
              simp only [Fin.val_castSucc, Fin.val_zero] at this
              dsimp only [f]
              omega
            ext
            simp only [g, hlt0, ↓reduceDIte]
            exact congr_arg Fin.val hk0_eq
          have hgk : g ⟨k, hkr⟩ = 0 := by
            simp only [g, hge, ↓reduceDIte]
          have := hinj_g (hg0.trans hgk.symm)
          exact hk0_ne_k (congr_arg Subtype.val this)
        intro a b ha hb hab
        have hga : g ⟨a, ha⟩ = g ⟨b, hb⟩ := by
          ext
          simp only [g, hlt_all a ha, hlt_all b hb, ↓reduceDIte]
          exact congr_arg Fin.val hab
        exact congr_arg Subtype.val (hinj_g hga)
      have hDeq : D = {r₁, r₂} := by
        ext r
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hdoor
          by_contra hneither
          push Not at hneither
          have hfr_lt : (f r).1 < m + 1 := by
            by_contra hge
            have hfr_last : f r = Fin.last (m + 1) :=
              Fin.ext (by have := (f r).2; simp only [Fin.val_last]; omega)
            have hcard_im : (Finset.univ.image f).card ≤ m + 1 := by
              have hsub : Finset.univ.image f ⊆ (Finset.univ.erase r₁).image f := by
                intro y hy
                obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
                by_cases hkr1 : k = r₁
                · subst hkr1
                  exact Finset.mem_image.mpr ⟨r₂, Finset.mem_erase.mpr ⟨hr2_ne, Finset.mem_univ _⟩, hfeq⟩
                · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkr1, Finset.mem_univ _⟩, rfl⟩
              calc (Finset.univ.image f).card
                  ≤ ((Finset.univ.erase r₁).image f).card := Finset.card_le_card hsub
                _ ≤ (Finset.univ.erase r₁).card := Finset.card_image_le
                _ = m + 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
            have hcov : Finset.univ.image (Fin.castSucc : Fin (m + 1) → Fin (m + 2)) ⊆
                Finset.univ.image f := by
              intro y hy
              obtain ⟨col, _, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨k, _, hk⟩ := hdoor₁ col
              exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
            have hcard_cov : (Finset.univ.image (Fin.castSucc : Fin (m + 1) → Fin (m + 2))).card = m + 1 := by
              rw [Finset.card_image_of_injective _ (Fin.castSucc_injective (m + 1)), Finset.card_fin]
            have him_eq : Finset.univ.image f =
                Finset.univ.image (Fin.castSucc : Fin (m + 1) → Fin (m + 2)) :=
              (Finset.eq_of_subset_of_card_le hcov (by omega)).symm
            have hmem : Fin.last (m + 1) ∈ Finset.univ.image (Fin.castSucc : Fin (m + 1) → Fin (m + 2)) := by
              rw [← him_eq]
              exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hfr_last⟩
            obtain ⟨col, _, hcol⟩ := Finset.mem_image.mp hmem
            have := congr_arg Fin.val hcol
            simp at this
            omega
          obtain ⟨k, hkr, hk⟩ := hdoor ⟨(f r).1, hfr_lt⟩
          have hfk_eq : f k = f r := Fin.ext (by simpa [f] using congr_arg Fin.val hk)
          by_cases hkr1 : k = r₁
          · subst hkr1
            have : f r₂ = f r := hfeq.trans hfk_eq
            exact hneither.2 (hinj_rest r₂ r hr2_ne hneither.1 this).symm
          · exact hkr (hinj_rest k r hkr1 hneither.1 hfk_eq)
        · rintro (hr_eq | hr_eq)
          · rw [hr_eq]; exact hdoor₁
          · rw [hr_eq]
            intro col
            obtain ⟨k, hkr1, hk⟩ := hdoor₁ col
            by_cases hkr2 : k = r₂
            · subst hkr2
              exact ⟨r₁, hr2_ne.symm, hfeq.symm.trans hk⟩
            · exact ⟨k, hkr2, hk⟩
      change D.card % 2 = 0
      rw [hDeq, Finset.card_pair hr2_ne.symm]
    · change D.card % 2 = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hDne]
      simp

/-- Boundary door predicate on valid `(s, r)` pairs in dimension `m + 1`. -/
private def IsBoundaryPair {m N : ℕ} (p : RawSimplex (m + 1) N × Fin (m + 2)) : Prop :=
  let s := p.1
  let r := p.2
  if hr0 : r.1 = 0 then
    s.2 0 = Fin.last m ∧ (s.1 (Fin.last m)).1 + 1 = N
  else if hrm : r.1 = m + 1 then
    s.2 (Fin.last m) = 0 ∧ (s.1 0).1 = 0
  else
    let i1 : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
    let i2 : Fin (m + 1) := ⟨r.1, by omega⟩
    (s.2 i1).1 = (s.2 i2).1 + 1 ∧ (s.1 (s.2 i2)).1 = (s.1 (s.2 i1)).1

/-- The exact 3-case Kuhn pivot map on interior valid pairs. -/
private def kuhnPivot {m N : ℕ} (p : RawSimplex (m + 1) N × Fin (m + 2)) :
    RawSimplex (m + 1) N × Fin (m + 2) :=
  let s := p.1
  let r := p.2
  if hr0 : r.1 = 0 then
    let j0 : Fin (m + 1) := s.2 0
    if hlt : (s.1 j0).1 + 1 < N then
      let b' : Fin (m + 1) → Fin N := fun j =>
        if j = j0 then ⟨(s.1 j0).1 + 1, hlt⟩ else s.1 j
      ((b', s.2 * cycleLeft m), Fin.last (m + 1))
    else p
  else if hrm : r.1 = m + 1 then
    let jL : Fin (m + 1) := s.2 (Fin.last m)
    if hpos : 0 < (s.1 jL).1 then
      let b' : Fin (m + 1) → Fin N := fun j =>
        if j = jL then ⟨(s.1 jL).1 - 1, by have := (s.1 jL).2; omega⟩ else s.1 j
      ((b', s.2 * (cycleLeft m).symm), 0)
    else p
  else
    let i1 : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
    let i2 : Fin (m + 1) := ⟨r.1, by omega⟩
    ((s.1, s.2 * Equiv.swap i1 i2), r)

/-- Helper: on a valid interior pair with `r = 0`, `(s.1 (s.2 0)).1 + 1 < N`. -/
private lemma kuhn_r0_lt {m N : ℕ} {s : RawSimplex (m + 1) N} (hs : IsValidSimplex s)
    (hnb : ¬ (s.2 0 = Fin.last m ∧ (s.1 (Fin.last m)).1 + 1 = N)) :
    (s.1 (s.2 0)).1 + 1 < N := by
  by_cases hlast : s.2 0 = Fin.last m
  · have hne : (s.1 (Fin.last m)).1 + 1 ≠ N := fun h => hnb ⟨hlast, h⟩
    have hlt := (s.1 (Fin.last m)).2
    rw [hlast]; omega
  · have hlt_idx : s.2 0 < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hlast
    have hle := hs.1 (s.2 0) (Fin.last m) hlt_idx.le
    have hne : (s.1 (s.2 0)).1 ≠ (s.1 (Fin.last m)).1 := by
      intro heq
      have hperm := hs.2 (s.2 0) (Fin.last m) hlt_idx heq
      rw [Equiv.symm_apply_apply] at hperm
      exact Nat.not_lt_zero _ hperm
    have hltN := (s.1 (Fin.last m)).2
    omega

/-- Helper: on a valid interior pair with `r = m + 1`, `0 < (s.1 (s.2 (Fin.last m))).1`. -/
private lemma kuhn_rm_pos {m N : ℕ} {s : RawSimplex (m + 1) N} (hs : IsValidSimplex s)
    (hnb : ¬ (s.2 (Fin.last m) = 0 ∧ (s.1 0).1 = 0)) :
    0 < (s.1 (s.2 (Fin.last m))).1 := by
  by_cases h0 : s.2 (Fin.last m) = 0
  · have hne : (s.1 0).1 ≠ 0 := fun h => hnb ⟨h0, h⟩
    rw [h0]; omega
  · have hlt_idx : (0 : Fin (m + 1)) < s.2 (Fin.last m) :=
      lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h0)
    have hle := hs.1 0 (s.2 (Fin.last m)) hlt_idx.le
    have hne : (s.1 0).1 ≠ (s.1 (s.2 (Fin.last m))).1 := by
      intro heq
      have hperm := hs.2 0 (s.2 (Fin.last m)) hlt_idx heq
      rw [Equiv.symm_apply_apply] at hperm
      have := (s.2.symm 0).2
      simp only [Fin.val_last] at hperm
      omega
    omega

/-- Helper: `cycleLeft.symm` formula on `Fin (m + 1)`. -/
private lemma cycleLeft_symm_val (m : ℕ) (k : Fin (m + 1)) :
    ((cycleLeft m).symm k).1 = if 0 < k.1 then k.1 - 1 else m := by
  dsimp only [cycleLeft, Equiv.coe_fn_symm_mk]
  split_ifs <;> rfl

private lemma cycleLeft_val (m : ℕ) (k : Fin (m + 1)) :
    (cycleLeft m k).1 = if k.1 < m then k.1 + 1 else 0 := by
  dsimp only [cycleLeft, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- `kuhnPivot` preserves validity, interiorness, door property, is an involution, and has no fixed points. -/
private lemma kuhnPivot_props {m N : ℕ}
    (c : (Fin (m + 1) → Fin (N + 1)) → Fin (m + 2))
    {p : RawSimplex (m + 1) N × Fin (m + 2)}
    (hval : IsValidSimplex p.1) (hdoor : IsDoor c p.1 p.2) (hnb : ¬ IsBoundaryPair p) :
    IsValidSimplex (kuhnPivot p).1 ∧
    IsDoor c (kuhnPivot p).1 (kuhnPivot p).2 ∧
    ¬ IsBoundaryPair (kuhnPivot p) ∧
    kuhnPivot (kuhnPivot p) = p ∧
    kuhnPivot p ≠ p := by
  rcases p with ⟨⟨b, σ⟩, r⟩
  have hmono : ∀ u v : Fin (m + 1), u ≤ v → (b u).1 ≤ (b v).1 := hval.1
  have hperm_all : ∀ u v : Fin (m + 1), u < v → (b u).1 = (b v).1 →
      (σ.symm v).1 < (σ.symm u).1 := hval.2
  dsimp only at hval hdoor
  dsimp only [IsBoundaryPair] at hnb
  by_cases hr0 : r.1 = 0
  · simp only [hr0, ↓reduceDIte] at hnb
    have hlt : (b (σ 0)).1 + 1 < N := kuhn_r0_lt hval hnb
    set j0 : Fin (m + 1) := σ 0
    let b' : Fin (m + 1) → Fin N := fun j => if j = j0 then ⟨(b j0).1 + 1, hlt⟩ else b j
    let σ' : Equiv.Perm (Fin (m + 1)) := σ * cycleLeft m
    have hpiv : kuhnPivot ((b, σ), r) = ((b', σ'), Fin.last (m + 1)) := by
      simp [kuhnPivot, hr0, j0, hlt, b', σ']
    rw [hpiv]
    have hσ'last : σ' (Fin.last m) = j0 := by
      change σ (cycleLeft m (Fin.last m)) = σ 0
      congr 1
      ext
      simp [cycleLeft_val]
    have hσ'symm : ∀ j : Fin (m + 1), (σ'.symm j).1 =
        if 0 < (σ.symm j).1 then (σ.symm j).1 - 1 else m := fun j => by
      change ((cycleLeft m).symm (σ.symm j)).1 = _
      exact cycleLeft_symm_val m (σ.symm j)
    have hval' : IsValidSimplex (b', σ') := by
      constructor
      · intro u v huv
        by_cases huv_eq : u = v
        · subst huv_eq; exact le_rfl
        · have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
          dsimp only [b']
          split_ifs with hu hv hv
          · subst hu; exact absurd rfl (ne_of_lt (by rwa [hv] at huv_lt))
          · have hle := hmono u v huv
            have hne : (b u).1 ≠ (b v).1 := by
              intro heq
              have hperm := hperm_all u v huv_lt heq
              subst hu
              rw [Equiv.symm_apply_apply] at hperm
              exact Nat.not_lt_zero _ hperm
            subst hu; dsimp only; omega
          · have hle := hmono u v huv
            subst hv; dsimp only; omega
          · exact hmono u v huv
      · intro u v huv heq
        rw [hσ'symm v, hσ'symm u]
        by_cases hu : u = j0
        · subst hu
          have hv : v ≠ j0 := ne_of_gt huv
          have hv_pos : 0 < (σ.symm v).1 := by
            by_contra h0
            have hsv0 : σ.symm v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            exact hv (by simpa [j0] using congr_arg σ hsv0)
          have hu0 : (σ.symm j0).1 = 0 := by simp [j0]
          have hv_lt : (σ.symm v).1 < m + 1 := (σ.symm v).2
          simp only [hv_pos, ↓reduceIte, hu0, lt_self_iff_false]
          omega
        · by_cases hv : v = j0
          · exfalso
            subst hv
            simp only [b', hu, ↓reduceIte] at heq
            have hle := hmono u j0 huv.le
            omega
          · simp only [b', hu, hv, ↓reduceIte] at heq
            have hperm := hperm_all u v huv heq
            have hu_pos : 0 < (σ.symm u).1 := by
              by_contra h0
              have hsu0 : σ.symm u = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              exact hu (by simpa [j0] using congr_arg σ hsu0)
            have hv_pos : 0 < (σ.symm v).1 := by
              by_contra h0
              have hsv0 : σ.symm v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              exact hv (by simpa [j0] using congr_arg σ hsv0)
            simp only [hu_pos, hv_pos, ↓reduceIte]
            omega
    have hverts : ∀ k : Fin (m + 1), simplexVert (b', σ') k.castSucc = simplexVert (b, σ) k.succ := by
      intro k
      ext j
      simp only [simplexVert, hσ'symm j]
      by_cases hj : j = j0
      · subst hj
        have h0 : (σ.symm j0).1 = 0 := by simp [j0]
        simp only [b', ↓reduceIte, h0, lt_self_iff_false, Fin.val_castSucc, Fin.val_succ]
        have hk : k.1 < m + 1 := k.2
        have hnot : ¬ (m < k.1) := by omega
        have hpos : 0 < k.1 + 1 := Nat.succ_pos _
        simp [hnot, hpos]
      · have hj_pos : 0 < (σ.symm j).1 := by
          by_contra h0
          have hsj0 : σ.symm j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          exact hj (by simpa [j0] using congr_arg σ hsj0)
        simp only [b', hj, ↓reduceIte, hj_pos, Fin.val_castSucc, Fin.val_succ]
        by_cases hcmp : (σ.symm j).1 - 1 < k.1
        · have hcmp' : (σ.symm j).1 < k.1 + 1 := by omega
          simp [hcmp, hcmp']
        · have hcmp' : ¬ ((σ.symm j).1 < k.1 + 1) := by omega
          simp [hcmp, hcmp']
    have hdoor' : IsDoor c (b', σ') (Fin.last (m + 1)) := by
      intro col
      obtain ⟨k, hkr, hk⟩ := hdoor col
      have hk_pos : 0 < k.1 := by
        have : k.1 ≠ 0 := fun h => hkr (Fin.ext (by omega))
        omega
      let k' : Fin (m + 1) := ⟨k.1 - 1, by have := k.2; omega⟩
      have hk'_succ : k'.succ = k := Fin.ext (by simp [k']; omega)
      refine ⟨k'.castSucc, Fin.castSucc_ne_last k', ?_⟩
      rw [hverts k', hk'_succ]
      exact hk
    have hnb' : ¬ IsBoundaryPair ((b', σ'), Fin.last (m + 1)) := by
      simp only [IsBoundaryPair, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, hσ'last]
      rintro ⟨hj0, hb0⟩
      simp only [b', hj0, ↓reduceIte] at hb0
      omega
    have hinv : kuhnPivot ((b', σ'), Fin.last (m + 1)) = ((b, σ), r) := by
      have hpos' : 0 < (b' j0).1 := by simp [b']
      simp only [kuhnPivot, ↓reduceDIte, Fin.val_last, hσ'last, hpos',
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext (by simp [hr0]))
      · ext j
        by_cases hj : j = j0
        · subst hj; simp [b']
        · simp [b', hj]
      · ext k
        simp [σ', Equiv.Perm.mul_apply]
    have hne : ((b', σ'), Fin.last (m + 1)) ≠ ((b, σ), r) := by
      intro heq
      have := congr_arg (fun q => q.2.1) heq
      simp only [Fin.val_last] at this
      omega
    exact ⟨hval', hdoor', hnb', hinv, hne⟩
  · by_cases hrm : r.1 = m + 1
    · simp only [hrm, ↓reduceDIte] at hnb
      have hpos : 0 < (b (σ (Fin.last m))).1 := kuhn_rm_pos hval hnb
      set jL : Fin (m + 1) := σ (Fin.last m)
      let b' : Fin (m + 1) → Fin N := fun j =>
        if j = jL then ⟨(b jL).1 - 1, by have := (b jL).2; omega⟩ else b j
      let σ' : Equiv.Perm (Fin (m + 1)) := σ * (cycleLeft m).symm
      have hpiv : kuhnPivot ((b, σ), r) = ((b', σ'), 0) := by
        simp [kuhnPivot, hrm, jL, hpos, b', σ']
      rw [hpiv]
      have hσ'0 : σ' 0 = jL := by
        change σ ((cycleLeft m).symm 0) = σ (Fin.last m)
        congr 1
      have hσ'symm : ∀ j : Fin (m + 1), (σ'.symm j).1 =
          if (σ.symm j).1 < m then (σ.symm j).1 + 1 else 0 := fun j => by
        change (cycleLeft m (σ.symm j)).1 = _
        exact cycleLeft_val m (σ.symm j)
      have hval' : IsValidSimplex (b', σ') := by
        constructor
        · intro u v huv
          by_cases huv_eq : u = v
          · subst huv_eq; exact le_rfl
          · have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
            dsimp only [b']
            split_ifs with hu hv hv
            · subst hu; exact absurd rfl (ne_of_lt (by rwa [hv] at huv_lt))
            · have hle := hmono u v huv
              subst hu; dsimp only; omega
            · have hle := hmono u v huv
              have hne : (b u).1 ≠ (b v).1 := by
                intro heq
                have hperm := hperm_all u v huv_lt heq
                subst hv
                rw [Equiv.symm_apply_apply] at hperm
                have := (σ.symm u).2
                simp only [Fin.val_last] at hperm
                omega
              subst hv; dsimp only; omega
            · exact hmono u v huv
        · intro u v huv heq
          rw [hσ'symm v, hσ'symm u]
          by_cases hv : v = jL
          · subst hv
            have hu : u ≠ jL := ne_of_lt huv
            have hu_lt : (σ.symm u).1 < m := by
              have hle := (σ.symm u).2
              have hne : σ.symm u ≠ Fin.last m := fun h =>
                hu (by simpa [jL] using congr_arg σ h)
              have : (σ.symm u).1 ≠ m := fun h => hne (Fin.ext h)
              omega
            have hv_m : (σ.symm jL).1 = m := by simp [jL]
            simp only [hv_m, lt_self_iff_false, ↓reduceIte, hu_lt]
            omega
          · by_cases hu : u = jL
            · exfalso
              subst hu
              simp only [b', hv, ↓reduceIte] at heq
              have hle := hmono jL v huv.le
              omega
            · simp only [b', hu, hv, ↓reduceIte] at heq
              have hperm := hperm_all u v huv heq
              have hu_lt : (σ.symm u).1 < m := by
                have hle := (σ.symm u).2
                have hne : σ.symm u ≠ Fin.last m := fun h =>
                  hu (by simpa [jL] using congr_arg σ h)
                have : (σ.symm u).1 ≠ m := fun h => hne (Fin.ext h)
                omega
              have hv_lt : (σ.symm v).1 < m := by omega
              simp only [hu_lt, hv_lt, ↓reduceIte]
              omega
      have hverts : ∀ k : Fin (m + 1), simplexVert (b', σ') k.succ = simplexVert (b, σ) k.castSucc := by
        intro k
        ext j
        simp only [simplexVert, hσ'symm j]
        by_cases hj : j = jL
        · subst hj
          have hm : (σ.symm jL).1 = m := by simp [jL]
          simp only [b', ↓reduceIte, hm, lt_self_iff_false, Fin.val_succ, Fin.val_castSucc]
          have hpos0 : 0 < k.1 + 1 := Nat.succ_pos _
          have hk : k.1 < m + 1 := k.2
          have hnot : ¬ (m < k.1) := by omega
          simp only [hpos0, ↓reduceIte, hnot]
          omega
        · have hj_lt : (σ.symm j).1 < m := by
            have hle := (σ.symm j).2
            have hne : σ.symm j ≠ Fin.last m := fun h =>
              hj (by simpa [jL] using congr_arg σ h)
            have : (σ.symm j).1 ≠ m := fun h => hne (Fin.ext h)
            omega
          simp only [b', hj, ↓reduceIte, hj_lt, Fin.val_succ, Fin.val_castSucc]
          by_cases hcmp : (σ.symm j).1 < k.1
          · have hcmp' : (σ.symm j).1 + 1 < k.1 + 1 := by omega
            simp [hcmp, hcmp']
          · have hcmp' : ¬ ((σ.symm j).1 + 1 < k.1 + 1) := by omega
            simp [hcmp, hcmp']
      have hdoor' : IsDoor c (b', σ') 0 := by
        intro col
        obtain ⟨k, hkr, hk⟩ := hdoor col
        have hk_lt : k.1 < m + 1 := by
          have := k.2
          have : k.1 ≠ m + 1 := fun h => hkr (Fin.ext (by omega))
          omega
        let k' : Fin (m + 1) := ⟨k.1, hk_lt⟩
        have hk'_cast : k'.castSucc = k := Fin.ext rfl
        refine ⟨k'.succ, Fin.succ_ne_zero k', ?_⟩
        rw [hverts k', hk'_cast]
        exact hk
      have hnb' : ¬ IsBoundaryPair ((b', σ'), 0) := by
        simp only [IsBoundaryPair, Fin.val_zero, ↓reduceDIte, hσ'0]
        rintro ⟨hjL, hbN⟩
        simp only [b', hjL, ↓reduceIte] at hbN
        have := (b jL).2
        omega
      have hinv : kuhnPivot ((b', σ'), 0) = ((b, σ), r) := by
        have hlt' : (b' jL).1 + 1 < N := by
          simp only [b', ↓reduceIte]; have := (b jL).2; omega
        simp only [kuhnPivot, Fin.val_zero, ↓reduceDIte, hσ'0, hlt']
        refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext (by simp [hrm]))
        · ext j
          by_cases hj : j = jL
          · subst hj; simp only [b', ↓reduceIte]; omega
          · simp [b', hj]
        · ext k
          simp [σ', Equiv.Perm.mul_apply]
      have hne : ((b', σ'), 0) ≠ ((b, σ), r) := by
        intro heq
        have := congr_arg (fun q => q.2.1) heq
        simp only [Fin.val_zero] at this
        omega
      exact ⟨hval', hdoor', hnb', hinv, hne⟩
    · simp only [hr0, hrm, ↓reduceDIte] at hnb
      let i1 : Fin (m + 1) := ⟨r.1 - 1, by have := r.2; omega⟩
      let i2 : Fin (m + 1) := ⟨r.1, by have := r.2; omega⟩
      have hi12 : i1 ≠ i2 := fun h => by
        have := congr_arg Fin.val h; dsimp only [i1, i2] at this; omega
      let σ' : Equiv.Perm (Fin (m + 1)) := σ * Equiv.swap i1 i2
      have hpiv : kuhnPivot ((b, σ), r) = ((b, σ'), r) := by
        simp [kuhnPivot, hr0, hrm, i1, i2, σ']
      rw [hpiv]
      have hσ'symm : ∀ j : Fin (m + 1), σ'.symm j = Equiv.swap i1 i2 (σ.symm j) := fun j => by
        change (σ'⁻¹) j = _
        have hinv_eq : σ'⁻¹ = Equiv.swap i1 i2 * σ⁻¹ := by
          simp [σ', mul_inv_rev]
        rw [hinv_eq]
        rfl
      have hval' : IsValidSimplex (b, σ') := by
        refine ⟨hmono, fun u v huv heq => ?_⟩
        dsimp only at heq
        have hperm := hperm_all u v huv heq
        rw [hσ'symm v, hσ'symm u]
        by_cases h1 : σ.symm v = i1 ∧ σ.symm u = i2
        · exfalso
          have hv_eq : v = σ i1 := by rw [← h1.1, Equiv.apply_symm_apply]
          have hu_eq : u = σ i2 := by rw [← h1.2, Equiv.apply_symm_apply]
          have hadj : v.1 = u.1 + 1 := by
            by_contra hnot
            have hmid_lt : u.1 + 1 < v.1 := by
              have : u.1 < v.1 := huv
              omega
            let w : Fin (m + 1) := ⟨u.1 + 1, by have := v.2; omega⟩
            have huw : u < w := by simp [Fin.lt_def, w]
            have hwv : w < v := by simp [Fin.lt_def, w]; exact hmid_lt
            have hbuw : (b u).1 = (b w).1 := by
              have h1' := hmono u w huw.le
              have h2' := hmono w v hwv.le
              omega
            have hbwv : (b w).1 = (b v).1 := by omega
            have hp1 := hperm_all u w huw hbuw
            have hp2 := hperm_all w v hwv hbwv
            rw [h1.2] at hp1
            rw [h1.1] at hp2
            dsimp only [i1, i2] at hp1 hp2
            omega
          exact hnb ⟨by rw [← hv_eq, ← hu_eq]; exact hadj, by rw [← hv_eq, ← hu_eq]; exact heq⟩
        · have hi1_val : i1.1 = r.1 - 1 := rfl
          have hi2_val : i2.1 = r.1 := rfl
          by_cases hv1 : σ.symm v = i1
          · have hu2 : σ.symm u ≠ i2 := fun h => h1 ⟨hv1, h⟩
            have hu1 : σ.symm u ≠ i1 := fun h => by
              rw [hv1, h] at hperm; exact lt_irrefl _ hperm
            rw [hv1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu1 hu2]
            rw [hv1] at hperm
            have : (σ.symm u).1 ≠ r.1 := fun h => hu2 (Fin.ext h)
            omega
          · by_cases hv2 : σ.symm v = i2
            · have hu1 : σ.symm u ≠ i1 := fun h => by
                rw [hv2, h] at hperm; omega
              have hu2 : σ.symm u ≠ i2 := fun h => by
                rw [hv2, h] at hperm; exact lt_irrefl _ hperm
              rw [hv2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hu1 hu2]
              rw [hv2] at hperm
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]
              by_cases hu1 : σ.symm u = i1
              · rw [hu1, Equiv.swap_apply_left]; rw [hu1] at hperm; omega
              · by_cases hu2 : σ.symm u = i2
                · rw [hu2, Equiv.swap_apply_right]; rw [hu2] at hperm
                  have : (σ.symm v).1 ≠ r.1 - 1 := fun h => hv1 (Fin.ext h)
                  omega
                · rw [Equiv.swap_apply_of_ne_of_ne hu1 hu2]; exact hperm
      have hverts : ∀ k : Fin (m + 2), k ≠ r → simplexVert (b, σ') k = simplexVert (b, σ) k := by
        intro k hkr
        ext j
        simp only [simplexVert, hσ'symm j]
        have hkr_val : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
        by_cases h1 : σ.symm j = i1
        · rw [h1, Equiv.swap_apply_left]
          have : (i2.1 < k.1) ↔ (i1.1 < k.1) := by dsimp only [i1, i2]; omega
          simp [this]
        · by_cases h2 : σ.symm j = i2
          · rw [h2, Equiv.swap_apply_right]
            have : (i1.1 < k.1) ↔ (i2.1 < k.1) := by dsimp only [i1, i2]; omega
            simp [this]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hdoor' : IsDoor c (b, σ') r := by
        intro col
        obtain ⟨k, hkr, hk⟩ := hdoor col
        refine ⟨k, hkr, ?_⟩
        rw [hverts k hkr]
        exact hk
      have hnb' : ¬ IsBoundaryPair ((b, σ'), r) := by
        simp only [IsBoundaryPair, hr0, hrm, ↓reduceDIte]
        rintro ⟨hadj, hbeq⟩
        have h1 : σ' i1 = σ i2 := by simp [σ', Equiv.Perm.mul_apply, i1, i2]
        have h2 : σ' i2 = σ i1 := by simp [σ', Equiv.Perm.mul_apply, i1, i2]
        rw [h1, h2] at hadj hbeq
        have hlt_uv : σ i1 < σ i2 := Fin.lt_def.mpr (by omega)
        have hperm := hval.2 (σ i1) (σ i2) hlt_uv hbeq
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hperm
        dsimp only [i1, i2] at hperm
        omega
      have hinv : kuhnPivot ((b, σ'), r) = ((b, σ), r) := by
        simp only [kuhnPivot, hr0, hrm, ↓reduceDIte]
        refine Prod.ext (Prod.ext rfl ?_) rfl
        ext k
        simp [σ', i1, i2]
      have hne : ((b, σ'), r) ≠ ((b, σ), r) := by
        intro heq
        have hσeq : σ' = σ := congr_arg (fun q => q.1.2) heq
        have := congr_arg (fun τ : Equiv.Perm (Fin (m + 1)) => τ i1) hσeq
        simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this
        exact hi12 (σ.injective this).symm
      exact ⟨hval', hdoor', hnb', hinv, hne⟩

/-- Any boundary door under a Sperner coloring MUST have `r = 0`, `σ 0 = Fin.last m`, `b(last) = N - 1`. -/
private lemma boundary_door_must_be_r0 {m N : ℕ}
    {c : (Fin (m + 1) → Fin (N + 1)) → Fin (m + 2)} (hc : IsSperner c)
    {p : RawSimplex (m + 1) N × Fin (m + 2)}
    (hval : IsValidSimplex p.1) (hdoor : IsDoor c p.1 p.2) (hbnd : IsBoundaryPair p) :
    p.2 = 0 ∧ p.1.2 0 = Fin.last m ∧ (p.1.1 (Fin.last m)).1 + 1 = N := by
  rcases p with ⟨⟨b, σ⟩, r⟩
  dsimp only at hval hdoor
  dsimp only [IsBoundaryPair] at hbnd
  by_cases hr0 : r.1 = 0
  · simp only [hr0, ↓reduceDIte] at hbnd
    exact ⟨Fin.ext hr0, hbnd.1, hbnd.2⟩
  · exfalso
    by_cases hrm : r.1 = m + 1
    · simp only [hrm, ↓reduceDIte] at hbnd
      obtain ⟨k, hkr, hk⟩ := hdoor 0
      have hk_lt : k.1 < m + 1 := by
        have := k.2; have : k.1 ≠ m + 1 := fun h => hkr (Fin.ext (by omega)); omega
      have hbary0 : baryCoord (simplexVert (b, σ) k) 0 = 0 := by
        simp only [baryCoord, Fin.val_zero, ↓reduceDIte, Nat.succ_pos, simplexVert]
        have hs0 : (σ.symm 0).1 = m := by
          have := congr_arg σ.symm hbnd.1
          rw [Equiv.symm_apply_apply] at this
          rw [← this]; rfl
        have hnot : ¬ ((σ.symm 0).1 < k.1) := by omega
        simp [hnot, hbnd.2]
      exact hc (simplexVert (b, σ) k) (isMono_simplexVert hval k) 0 hbary0 hk
    · simp only [hr0, hrm, ↓reduceDIte] at hbnd
      let i1 : Fin (m + 1) := ⟨r.1 - 1, by have := r.2; omega⟩
      let i2 : Fin (m + 1) := ⟨r.1, by have := r.2; omega⟩
      have hbnd' : (σ i1).1 = (σ i2).1 + 1 ∧ (b (σ i2)).1 = (b (σ i1)).1 := hbnd
      let col : Fin (m + 1) := ⟨(σ i1).1, (σ i1).2⟩
      obtain ⟨k, hkr, hk⟩ := hdoor col
      have hkr_val : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
      have hbary0 : baryCoord (simplexVert (b, σ) k) col.castSucc = 0 := by
        have hcol_pos : col.1 ≠ 0 := by dsimp only [col]; omega
        have hcol_lt : col.1 < m + 1 := col.2
        simp only [baryCoord, Fin.val_castSucc, hcol_pos, ↓reduceDIte, hcol_lt]
        have hidx1 : (⟨col.1, hcol_lt⟩ : Fin (m + 1)) = σ i1 := Fin.ext rfl
        have hidx2 : (⟨col.1 - 1, by omega⟩ : Fin (m + 1)) = σ i2 := Fin.ext (by dsimp only [col]; omega)
        rw [hidx1, hidx2]
        simp only [simplexVert, Equiv.symm_apply_apply]
        have hiff : (i1.1 < k.1) ↔ (i2.1 < k.1) := by dsimp only [i1, i2]; omega
        rw [hbnd'.2]
        by_cases hcmp : i1.1 < k.1
        · have hcmp2 : i2.1 < k.1 := hiff.mp hcmp
          simp only [hcmp, hcmp2, ↓reduceIte]
          omega
        · have hcmp2 : ¬ (i2.1 < k.1) := fun h => hcmp (hiff.mpr h)
          simp only [hcmp, hcmp2, ↓reduceIte]
          omega
      exact hc (simplexVert (b, σ) k) (isMono_simplexVert hval k) col.castSucc hbary0 hk

/-- Sperner's Lemma on the Kuhn triangulation of `Δ_m` for any `N ≥ 1`: odd number of pan-chromatic simplices. -/
private lemma sperner_card_mod_two {m N : ℕ} (hN : 0 < N)
    (c : (Fin m → Fin (N + 1)) → Fin (m + 1)) (hc : IsSperner c) :
    (Finset.univ.filter (fun s : RawSimplex m N => IsValidSimplex s ∧ IsPan c s)).card % 2 = 1 := by
  classical
  induction m with
  | zero =>
      let s0 : RawSimplex 0 N := (Fin.elim0, 1)
      have hfilt : Finset.univ.filter (fun s : RawSimplex 0 N => IsValidSimplex s ∧ IsPan c s) = {s0} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _
          refine Prod.ext (funext fun x => Fin.elim0 x) ?_
          ext x; exact Fin.elim0 x
        · rintro rfl
          refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_⟩
          refine ⟨fun a b _ => (Fin.eq_zero a).trans (Fin.eq_zero b).symm,
            fun y => ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero y).symm⟩⟩
      rw [hfilt, Finset.card_singleton]
  | succ m ih =>
      let S : Finset (RawSimplex (m + 1) N × Fin (m + 2)) :=
        Finset.univ.filter (fun p => IsValidSimplex p.1 ∧ IsDoor c p.1 p.2)
      let B : Finset (RawSimplex (m + 1) N × Fin (m + 2)) :=
        S.filter (fun p => IsBoundaryPair p)
      have hB_sub : B ⊆ S := Finset.filter_subset _ _
      -- Step 1: `|S| ≡ |pan-chromatic simplices| (mod 2)`
      have hS_pan : S.card % 2 =
          (Finset.univ.filter (fun s : RawSimplex (m + 1) N => IsValidSimplex s ∧ IsPan c s)).card % 2 := by
        have hS_eq : S.card = ∑ s ∈ Finset.univ.filter (fun s : RawSimplex (m + 1) N => IsValidSimplex s),
            (Finset.univ.filter (fun r : Fin (m + 2) => IsDoor c s r)).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
          · intro p hp
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp [hp.1, hp.2]
          · intro p1 _ p2 _ h
            exact Prod.ext (congr_arg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          · intro ⟨s, r⟩ hsr
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hsr
            exact ⟨(s, r), by simp [S, hsr.1, hsr.2], rfl⟩
        have hpan_eq :
            (Finset.univ.filter (fun s : RawSimplex (m + 1) N => IsValidSimplex s ∧ IsPan c s)).card =
            ∑ s ∈ Finset.univ.filter (fun s : RawSimplex (m + 1) N => IsValidSimplex s),
              if IsPan c s then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
        rw [hS_eq, hpan_eq]
        conv_lhs => rw [Finset.sum_nat_mod]
        conv_rhs => rw [Finset.sum_nat_mod]
        congr 1
        refine Finset.sum_congr rfl fun s _ => by
          rw [card_doors_per_simplex_mod_two c s]
          split_ifs <;> rfl
      -- Step 2: `|S| ≡ |B| (mod 2)` via `kuhnPivot`
      have hS_B : S.card % 2 = B.card % 2 := by
        refine card_mod_two_eq_of_involution S B hB_sub kuhnPivot ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sdiff, S, B, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and] at hp ⊢
          have hprops := kuhnPivot_props c hp.1.1 hp.1.2 (hp.2 hp.1)
          exact ⟨⟨hprops.1, hprops.2.1⟩, fun _ => hprops.2.2.1⟩
        · intro p hp
          simp only [Finset.mem_sdiff, S, B, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and] at hp
          exact (kuhnPivot_props c hp.1.1 hp.1.2 (hp.2 hp.1)).2.2.2.1
        · intro p hp
          simp only [Finset.mem_sdiff, S, B, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and] at hp
          exact (kuhnPivot_props c hp.1.1 hp.1.2 (hp.2 hp.1)).2.2.2.2
      -- Step 3: Bijection between `B` and pan-chromatic `m`-simplices under induced Sperner coloring `c_sub`
      let liftVert : (Fin m → Fin (N + 1)) → (Fin (m + 1) → Fin (N + 1)) :=
        fun a => Fin.snoc a (Fin.last N)
      have hlift_mono : ∀ a, IsMono a → IsMono (liftVert a) := by
        intro a ha i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hij
          have hj : j = Fin.last m := le_antisymm (Fin.le_last j) hij
          subst hj; exact le_rfl
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _
            simp only [liftVert, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]
            exact Nat.le_of_lt_succ (a i').2
          · intro hij
            simp only [liftVert, Fin.snoc_castSucc]
            exact ha i' j' (Fin.castSucc_le_castSucc_iff.mp hij)
      have hlift_bary_last : ∀ a, baryCoord (liftVert a) (Fin.last (m + 1)) = 0 := fun a => by
        simp only [baryCoord, liftVert, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, lt_self_iff_false, Nat.add_sub_cancel]
        have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
        rw [hlast, Fin.snoc_last]
        simp
      have hlift_bary : ∀ a (i : Fin (m + 1)), baryCoord (liftVert a) i.castSucc = baryCoord a i := by
        intro a i
        dsimp only [baryCoord, liftVert]
        by_cases hi0 : i.1 = 0
        · simp only [Fin.val_castSucc, hi0, ↓reduceDIte, Nat.succ_pos]
          by_cases hm : 0 < m
          · simp only [hm, ↓reduceDIte]
            have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc := rfl
            rw [h0, Fin.snoc_castSucc]
          · have hm0 : m = 0 := by omega
            subst hm0
            simp only [lt_self_iff_false, ↓reduceDIte]
            have h0 : (⟨0, Nat.succ_pos 0⟩ : Fin 1) = Fin.last 0 := rfl
            rw [h0, Fin.snoc_last]; rfl
        · by_cases him : i.1 < m
          · have him' : i.1 < m + 1 := by omega
            simp only [Fin.val_castSucc, hi0, ↓reduceDIte, him, him']
            have h1 : (⟨i.1, him'⟩ : Fin (m + 1)) = (⟨i.1, him⟩ : Fin m).castSucc := rfl
            have h2 : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) = (⟨i.1 - 1, by omega⟩ : Fin m).castSucc := rfl
            rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
          · have him' : i.1 < m + 1 := i.2
            have him_eq : i.1 = m := by omega
            simp only [Fin.val_castSucc, hi0, ↓reduceDIte, him, him']
            have h1 : (⟨i.1, him'⟩ : Fin (m + 1)) = Fin.last m := Fin.ext him_eq
            have h2 : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) = (⟨m - 1, by omega⟩ : Fin m).castSucc :=
              Fin.ext (by simp [him_eq])
            rw [h1, h2, Fin.snoc_last, Fin.snoc_castSucc]; rfl
      let cSub : (Fin m → Fin (N + 1)) → Fin (m + 1) := fun a =>
        if h : (c (liftVert a)).1 < m + 1 then ⟨(c (liftVert a)).1, h⟩ else 0
      have hcSub_val : ∀ a, IsMono a → (cSub a).castSucc = c (liftVert a) := by
        intro a ha
        have hne : c (liftVert a) ≠ Fin.last (m + 1) :=
          hc (liftVert a) (hlift_mono a ha) (Fin.last (m + 1)) (hlift_bary_last a)
        have hlt : (c (liftVert a)).1 < m + 1 := by
          have := (c (liftVert a)).2
          have : (c (liftVert a)).1 ≠ m + 1 := fun h => hne (Fin.ext h)
          omega
        ext
        simp only [Fin.val_castSucc, cSub, hlt, ↓reduceDIte]
      have hcSub : IsSperner cSub := by
        intro a ha i hi heq
        have h1 : c (liftVert a) = i.castSucc := (hcSub_val a ha).symm.trans (congr_arg Fin.castSucc heq)
        exact hc (liftVert a) (hlift_mono a ha) i.castSucc (by rw [hlift_bary]; exact hi) h1
      -- Explicit lift of `m`-simplices into `B`
      let liftPerm : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) := fun τ =>
        { toFun := Fin.cases (Fin.last m) (fun k => (τ k).castSucc)
          invFun := Fin.lastCases 0 (fun j => (τ.symm j).succ)
          left_inv := fun k => by
            refine Fin.cases ?_ (fun k' => ?_) k
            · simp
            · simp
          right_inv := fun j => by
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp
            · simp }
      let liftSimplex : RawSimplex m N → RawSimplex (m + 1) N × Fin (m + 2) := fun t =>
        ((Fin.snoc t.1 ⟨N - 1, by omega⟩, liftPerm t.2), 0)
      have hlift_verts : ∀ (t : RawSimplex m N) (k : Fin (m + 1)),
          simplexVert (liftSimplex t).1 k.succ = liftVert (simplexVert t k) := by
        intro t k
        ext j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [simplexVert, liftSimplex, liftVert, Fin.snoc_last, liftPerm, Equiv.coe_fn_symm_mk,
            Fin.lastCases_last, Fin.val_zero, Fin.val_succ, Nat.succ_pos, ↓reduceIte, Fin.val_last]
          omega
        · simp only [simplexVert, liftSimplex, liftVert, Fin.snoc_castSucc, liftPerm,
            Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Fin.val_succ]
          by_cases hcmp : (t.2.symm j').1 < k.1
          · have hcmp' : (t.2.symm j').1 + 1 < k.1 + 1 := by omega
            simp [hcmp, hcmp']
          · have hcmp' : ¬ ((t.2.symm j').1 + 1 < k.1 + 1) := by omega
            simp [hcmp, hcmp']
      have hB_card : B.card =
          (Finset.univ.filter (fun t : RawSimplex m N => IsValidSimplex t ∧ IsPan cSub t)).card := by
        symm
        refine Finset.card_bij (fun t _ => liftSimplex t) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hvalL : IsValidSimplex (liftSimplex t).1 := by
            constructor
            · intro u v
              refine Fin.lastCases ?_ (fun u' => ?_) u
              · intro huv
                have hv : v = Fin.last m := le_antisymm (Fin.le_last v) huv
                subst hv; exact le_rfl
              · refine Fin.lastCases ?_ (fun v' => ?_) v
                · intro _
                  simp only [liftSimplex, Fin.snoc_castSucc, Fin.snoc_last]
                  have := (t.1 u').2; omega
                · intro huv
                  simp only [liftSimplex, Fin.snoc_castSucc]
                  exact ht.1.1 u' v' (Fin.castSucc_le_castSucc_iff.mp huv)
            · intro u v
              refine Fin.lastCases ?_ (fun u' => ?_) u
              · intro huv _
                exact absurd huv (not_lt_of_ge (Fin.le_last v))
              · refine Fin.lastCases ?_ (fun v' => ?_) v
                · intro _ _
                  simp [liftSimplex, liftPerm]
                · intro huv heq
                  simp only [liftSimplex, Fin.snoc_castSucc] at heq
                  have hlt' : u' < v' := Fin.castSucc_lt_castSucc_iff.mp huv
                  have hperm := ht.1.2 u' v' hlt' heq
                  simp only [liftSimplex, liftPerm, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
                    Fin.val_succ]
                  omega
          have hdoorL : IsDoor c (liftSimplex t).1 0 := by
            intro col
            obtain ⟨k, hk⟩ := ht.2.2 col
            dsimp only at hk
            refine ⟨k.succ, Fin.succ_ne_zero k, ?_⟩
            rw [hlift_verts t k, ← hcSub_val _ (isMono_simplexVert ht.1 k), hk]
          have hbndL : IsBoundaryPair (liftSimplex t) := by
            simp only [IsBoundaryPair, liftSimplex, Fin.val_zero, ↓reduceDIte, liftPerm,
              Equiv.coe_fn_mk, Fin.cases_zero, Fin.snoc_last]
            exact ⟨trivial, by omega⟩
          simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hvalL, hdoorL⟩, hbndL⟩
        · intro t1 _ t2 _ heq
          have hb : Fin.snoc (α := fun _ => Fin N) t1.1 ⟨N - 1, by omega⟩ =
              Fin.snoc (α := fun _ => Fin N) t2.1 ⟨N - 1, by omega⟩ :=
            congr_arg (fun q => q.1.1) heq
          have hτ : liftPerm t1.2 = liftPerm t2.2 := congr_arg (fun q => q.1.2) heq
          refine Prod.ext ?_ ?_
          · funext j
            have := congr_fun hb j.castSucc
            simpa using this
          · ext k
            have := congr_arg (fun π : Equiv.Perm (Fin (m + 1)) => π k.succ) hτ
            simpa [liftPerm] using congr_arg Fin.val this
        · intro p hp
          simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨hr0, hσ0, hbN⟩ := boundary_door_must_be_r0 hc hp.1.1 hp.1.2 hp.2
          rcases p with ⟨⟨b, σ⟩, r⟩
          dsimp only at hr0 hσ0 hbN hp
          subst hr0
          let bSub : Fin m → Fin N := fun j => b j.castSucc
          have hσ_succ_lt : ∀ k : Fin m, (σ k.succ).1 < m := by
            intro k
            have hne : σ k.succ ≠ Fin.last m := fun h =>
              Fin.succ_ne_zero k (σ.injective (h.trans hσ0.symm))
            have := (σ k.succ).2
            have : (σ k.succ).1 ≠ m := fun h => hne (Fin.ext h)
            omega
          have hσsymm_pos : ∀ j : Fin m, 0 < (σ.symm j.castSucc).1 := by
            intro j
            have hne : σ.symm j.castSucc ≠ 0 := fun h => by
              have := congr_arg σ h
              rw [Equiv.apply_symm_apply, hσ0] at this
              exact Fin.castSucc_ne_last j this
            have : (σ.symm j.castSucc).1 ≠ 0 := fun h => hne (Fin.ext h)
            omega
          let τ : Equiv.Perm (Fin m) :=
            { toFun := fun k => ⟨(σ k.succ).1, hσ_succ_lt k⟩
              invFun := fun j => ⟨(σ.symm j.castSucc).1 - 1, by
                have := (σ.symm j.castSucc).2; have := hσsymm_pos j; omega⟩
              left_inv := fun k => by
                ext
                have hcast : (⟨(σ k.succ).1, hσ_succ_lt k⟩ : Fin m).castSucc = σ k.succ := Fin.ext rfl
                dsimp only
                rw [hcast, Equiv.symm_apply_apply]
                simp
              right_inv := fun j => by
                ext
                have hsucc : (⟨(σ.symm j.castSucc).1 - 1, by
                    have := (σ.symm j.castSucc).2; have := hσsymm_pos j; omega⟩ : Fin m).succ =
                    σ.symm j.castSucc := Fin.ext (by simp; have := hσsymm_pos j; omega)
                dsimp only
                rw [hsucc, Equiv.apply_symm_apply]
                rfl }
          have hlift_eq : liftSimplex (bSub, τ) = ((b, σ), 0) := by
            refine Prod.ext (Prod.ext ?_ ?_) rfl
            · funext j
              refine Fin.lastCases ?_ (fun j' => ?_) j
              · simp only [liftSimplex, Fin.snoc_last]; ext; dsimp only; omega
              · simp [liftSimplex, bSub]
            · ext k
              refine Fin.cases ?_ (fun k' => ?_) k
              · simp [liftSimplex, liftPerm, hσ0]
              · simp [liftSimplex, liftPerm, τ]
          have hvalSub : IsValidSimplex (bSub, τ) := by
            have hperm_p : ∀ u v : Fin (m + 1), u < v → (b u).1 = (b v).1 →
                (σ.symm v).1 < (σ.symm u).1 := hp.1.1.2
            constructor
            · intro i j hij
              exact hp.1.1.1 i.castSucc j.castSucc hij
            · intro i j hij heq
              have hlt' : i.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hij
              have hperm := hperm_p i.castSucc j.castSucc hlt' heq
              have hi := hσsymm_pos i
              have hj := hσsymm_pos j
              dsimp only [τ, Equiv.coe_fn_symm_mk]
              omega
          have hpanSub : IsPan cSub (bSub, τ) := by
            have hsurj : Function.Surjective (fun k : Fin (m + 1) => cSub (simplexVert (bSub, τ) k)) := by
              intro col
              obtain ⟨k, hk0, hk⟩ := hp.1.2 col
              have hk_pos : 0 < k.1 := by
                have : k.1 ≠ 0 := fun h => hk0 (Fin.ext h); omega
              let k' : Fin (m + 1) := ⟨k.1 - 1, by have := k.2; omega⟩
              have hk'_succ : k'.succ = k := Fin.ext (by simp [k']; omega)
              refine ⟨k', ?_⟩
              have hv := hlift_verts (bSub, τ) k'
              rw [hlift_eq, hk'_succ] at hv
              have hcast : (cSub (simplexVert (bSub, τ) k')).castSucc = col.castSucc := by
                rw [hcSub_val _ (isMono_simplexVert hvalSub k'), ← hv, hk]
              exact Fin.castSucc_injective _ hcast
            exact ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩
          exact ⟨(bSub, τ), by simp [hvalSub, hpanSub], hlift_eq⟩
      rw [← hS_pan, hS_B, hB_card]
      exact ih cSub hcSub

/-- Existence of a pan-chromatic simplex under any Sperner coloring. -/
private lemma sperner_exists {m N : ℕ} (hN : 0 < N)
    (c : (Fin m → Fin (N + 1)) → Fin (m + 1)) (hc : IsSperner c) :
    ∃ s : RawSimplex m N, IsValidSimplex s ∧ IsPan c s := by
  classical
  have hodd := sperner_card_mod_two hN c hc
  have hne : (Finset.univ.filter (fun s : RawSimplex m N => IsValidSimplex s ∧ IsPan c s)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty] at hodd
    norm_num at hodd
  obtain ⟨s, hs⟩ := hne
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

end Sperner

/-! ### Section 2: Brouwer fixed point theorem on the standard simplex and cube -/

section Brouwer

/-- The standard `m`-simplex in `Fin (m + 1) → ℝ`. -/
private def StdSimplex (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

private lemma isCompact_stdSimplex (m : ℕ) : IsCompact (StdSimplex m) := by
  have hbox : IsCompact (Set.univ.pi (fun _ : Fin (m + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : StdSimplex m ⊆ Set.univ.pi (fun _ : Fin (m + 1) => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    have hle : x i ≤ ∑ j : Fin (m + 1), x j :=
      Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    linarith [hx.2]
  have hclosed : IsClosed (StdSimplex m) := by
    have h1 : IsClosed {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} := by
      have : {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin (m + 1), {x | 0 ≤ x i} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin (m + 1) → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

/-- Map a monotone grid vertex `a : Fin m → Fin (N + 1)` into `StdSimplex m`. -/
private noncomputable def vertToSimplex {m N : ℕ} (a : Fin m → Fin (N + 1)) : Fin (m + 1) → ℝ :=
  fun i => (baryCoord a i : ℝ) / (N : ℝ)

private lemma vertToSimplex_mem {m N : ℕ} (hN : 0 < N) {a : Fin m → Fin (N + 1)} (ha : IsMono a) :
    vertToSimplex a ∈ StdSimplex m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hNpos.le, ?_⟩
  simp only [vertToSimplex, ← Finset.sum_div]
  have hsum : (∑ i : Fin (m + 1), (baryCoord a i : ℝ)) = (N : ℝ) := by
    exact_mod_cast sum_baryCoord a ha
  rw [hsum, div_self hNpos.ne']

/-- Vertices of the same valid Kuhn simplex have barycentric coordinates within `1 / N`. -/
private lemma vertToSimplex_dist_le {m N : ℕ} (hN : 0 < N) {s : RawSimplex m N}
    (hs : IsValidSimplex s) (k₁ k₂ : Fin (m + 1)) :
    dist (vertToSimplex (simplexVert s k₁)) (vertToSimplex (simplexVert s k₂)) ≤ (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [dist_pi_le_iff (inv_nonneg.mpr hNpos.le)]
  intro i
  rw [Real.dist_eq]
  simp only [vertToSimplex, ← sub_div, abs_div, abs_of_pos hNpos]
  rw [div_le_iff₀ hNpos, inv_mul_cancel₀ hNpos.ne']
  -- Show `|(baryCoord v1 i : ℝ) - (baryCoord v2 i : ℝ)| ≤ 1`
  have hdiff : ∀ j : Fin m,
      ((simplexVert s k₁ j).1 : ℝ) - ((simplexVert s k₂ j).1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j
    have hb1 := simplexVert_bounds s k₁ j
    have hb2 := simplexVert_bounds s k₂ j
    constructor <;> (have : ((s.1 j).1 : ℝ) ≤ ((simplexVert s k₁ j).1 : ℝ) := by exact_mod_cast hb1.1
                     have : ((simplexVert s k₁ j).1 : ℝ) ≤ ((s.1 j).1 : ℝ) + 1 := by exact_mod_cast hb1.2
                     have : ((s.1 j).1 : ℝ) ≤ ((simplexVert s k₂ j).1 : ℝ) := by exact_mod_cast hb2.1
                     have : ((simplexVert s k₂ j).1 : ℝ) ≤ ((s.1 j).1 : ℝ) + 1 := by exact_mod_cast hb2.2
                     linarith)
  have hmono1 := isMono_simplexVert hs k₁
  have hmono2 := isMono_simplexVert hs k₂
  dsimp only [baryCoord]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceDIte]
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte]
      have hd := hdiff ⟨0, hm⟩
      exact abs_le.mpr hd
    · simp [hm]
  · by_cases him : i.1 < m
    · simp only [hi0, him, ↓reduceDIte]
      let j1 : Fin m := ⟨i.1, him⟩
      let j0 : Fin m := ⟨i.1 - 1, by omega⟩
      have hle_idx : j0 ≤ j1 := by simp [Fin.le_def, j0, j1]
      have h1 : (simplexVert s k₁ j0).1 ≤ (simplexVert s k₁ j1).1 := hmono1 j0 j1 hle_idx
      have h2 : (simplexVert s k₂ j0).1 ≤ (simplexVert s k₂ j1).1 := hmono2 j0 j1 hle_idx
      have hcast1 : ((simplexVert s k₁ j1).1 - (simplexVert s k₁ j0).1 : ℕ) =
          ((simplexVert s k₁ j1).1 : ℝ) - ((simplexVert s k₁ j0).1 : ℝ) := by
        exact_mod_cast Nat.cast_sub (R := ℝ) h1
      have hcast2 : ((simplexVert s k₂ j1).1 - (simplexVert s k₂ j0).1 : ℕ) =
          ((simplexVert s k₂ j1).1 : ℝ) - ((simplexVert s k₂ j0).1 : ℝ) := by
        exact_mod_cast Nat.cast_sub (R := ℝ) h2
      -- Look at `δ(k, j) = (simplexVert s k j).1 - (s.1 j).1 ∈ {0, 1}`!
      have hbound : ∀ (a1 a2 b1 b2 : ℕ), (a1 = 0 ∨ a1 = 1) → (a2 = 0 ∨ a2 = 1) →
          (b1 = 0 ∨ b1 = 1) → (b2 = 0 ∨ b2 = 1) →
          a1 ≤ a2 → b1 ≤ b2 →
          |((a2 : ℝ) - (a1 : ℝ)) - ((b2 : ℝ) - (b1 : ℝ))| ≤ 1 := by
        intro a1 a2 b1 b2 ha1 ha2 hb1 hb2 h12 h34
        rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;>
          rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
          norm_num at *
      -- Even better: `(simplexVert s k j1).1 - (simplexVert s k j0).1 = (s.1 j1 - s.1 j0) + (δ(k, j1) - δ(k, j0))`
      -- and for fixed `k`, `δ(k, j1) - δ(k, j0) ∈ {-1, 0, 1}` — wait: can `δ(k1, j1) - δ(k1, j0) = 1`
      -- and `δ(k2, j1) - δ(k2, j0) = -1`? NO! Because `σ⁻¹ j1` and `σ⁻¹ j0` have a FIXED relative order!
      -- If `σ⁻¹ j1 < σ⁻¹ j0`, then for ALL `k`, `δ(k, j1) ≥ δ(k, j0)`, so `δ(k, j1) - δ(k, j0) ∈ {0, 1}`!
      -- If `σ⁻¹ j0 < σ⁻¹ j1`, then for ALL `k`, `δ(k, j1) ≤ δ(k, j0)`, so `δ(k, j1) - δ(k, j0) ∈ {-1, 0}`!
      -- In BOTH cases, the difference across `k₁` and `k₂` is ALWAYS in `[-1, 1]`!
      have hsub1 : (((simplexVert s k₁ j1).1 - (simplexVert s k₁ j0).1 : ℕ) : ℝ) =
          (((simplexVert s k₁ j1).1 : ℝ) - ((simplexVert s k₁ j0).1 : ℝ)) := by
        exact_mod_cast Nat.cast_sub (R := ℝ) h1
      have hsub2 : (((simplexVert s k₂ j1).1 - (simplexVert s k₂ j0).1 : ℕ) : ℝ) =
          (((simplexVert s k₂ j1).1 : ℝ) - ((simplexVert s k₂ j0).1 : ℝ)) := by
        exact_mod_cast Nat.cast_sub (R := ℝ) h2
      rw [hsub1, hsub2]
      dsimp only [simplexVert]
      push_cast
      by_cases hord : (s.2.symm j1).1 < (s.2.symm j0).1
      · split_ifs <;> try omega
        all_goals (norm_num; try linarith)
      · split_ifs <;> try omega
        all_goals (rw [abs_le]; constructor <;> linarith)
    · simp only [hi0, him, ↓reduceDIte]
      let jL : Fin m := ⟨m - 1, by omega⟩
      have hle1 : (simplexVert s k₁ jL).1 ≤ N := Nat.le_of_lt_succ (simplexVert s k₁ jL).2
      have hle2 : (simplexVert s k₂ jL).1 ≤ N := Nat.le_of_lt_succ (simplexVert s k₂ jL).2
      have hsub1 : ((N - (simplexVert s k₁ jL).1 : ℕ) : ℝ) =
          (N : ℝ) - ((simplexVert s k₁ jL).1 : ℝ) := by exact_mod_cast Nat.cast_sub (R := ℝ) hle1
      have hsub2 : ((N - (simplexVert s k₂ jL).1 : ℕ) : ℝ) =
          (N : ℝ) - ((simplexVert s k₂ jL).1 : ℝ) := by exact_mod_cast Nat.cast_sub (R := ℝ) hle2
      rw [hsub1, hsub2]
      have hd := hdiff jL
      rw [abs_le]
      constructor <;> linarith [hd.1, hd.2]

/-- Brouwer's Fixed Point Theorem on the standard `m`-simplex `StdSimplex m`. -/
private lemma brouwer_stdSimplex {m : ℕ} {g : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hg_cont : ContinuousOn g (StdSimplex m))
    (hg_maps : Set.MapsTo g (StdSimplex m) (StdSimplex m)) :
    ∃ x ∈ StdSimplex m, g x = x := by
  classical
  -- For every `N ≥ 1`, construct a Sperner coloring and extract a pan-chromatic simplex
  have hstep : ∀ n : ℕ, ∃ (x0 : Fin (m + 1) → ℝ) (w : Fin (m + 1) → Fin (m + 1) → ℝ),
      x0 ∈ StdSimplex m ∧
      (∀ i, w i ∈ StdSimplex m ∧ dist (w i) x0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ ∧ g (w i) i ≤ w i i) := by
    intro n
    let N : ℕ := n + 1
    have hN : 0 < N := Nat.succ_pos n
    -- For every monotone vertex `a`, there exists `i` with `baryCoord a i > 0` and `g (λ a) i ≤ λ a i`
    have hex_col : ∀ a : Fin m → Fin (N + 1), IsMono a →
        ∃ i : Fin (m + 1), 0 < baryCoord a i ∧ g (vertToSimplex a) i ≤ vertToSimplex a i := by
      intro a ha
      by_contra hnone
      push Not at hnone
      have hmem := vertToSimplex_mem hN ha
      have hgmem := hg_maps hmem
      have hsum_gt : ∑ i : Fin (m + 1), vertToSimplex a i < ∑ i : Fin (m + 1), g (vertToSimplex a) i := by
        have hle_all : ∀ i : Fin (m + 1), vertToSimplex a i ≤ g (vertToSimplex a) i := by
          intro i
          by_cases hpos : 0 < baryCoord a i
          · exact (hnone i hpos).le
          · have hb0 : baryCoord a i = 0 := by omega
            have hv0 : vertToSimplex a i = 0 := by simp [vertToSimplex, hb0]
            rw [hv0]
            exact hgmem.1 i
        have hex_pos : ∃ i : Fin (m + 1), 0 < baryCoord a i := by
          by_contra hall0
          push Not at hall0
          have hsum0 : ∑ i : Fin (m + 1), baryCoord a i = 0 :=
            Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall0 i)
          rw [sum_baryCoord a ha] at hsum0
          omega
        obtain ⟨i0, hi0⟩ := hex_pos
        exact Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i0, Finset.mem_univ _, hnone i0 hi0⟩
      linarith [hmem.2, hgmem.2]
    let c : (Fin m → Fin (N + 1)) → Fin (m + 1) := fun a =>
      if ha : IsMono a then (hex_col a ha).choose else 0
    have hc : IsSperner c := by
      intro a ha i hi hci
      have hspec := (hex_col a ha).choose_spec
      have hpos : 0 < baryCoord a (c a) := by simpa [c, ha] using hspec.1
      rw [hci, hi] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨s, hs_val, hs_pan⟩ := sperner_exists hN c hc
    refine ⟨vertToSimplex (simplexVert s 0),
      fun i => vertToSimplex (simplexVert s (hs_pan.2 i).choose),
      vertToSimplex_mem hN (isMono_simplexVert hs_val 0), fun i => ?_⟩
    set k := (hs_pan.2 i).choose
    have hk_col : c (simplexVert s k) = i := (hs_pan.2 i).choose_spec
    have hmono_k := isMono_simplexVert hs_val k
    have hspec := (hex_col (simplexVert s k) hmono_k).choose_spec
    have hgle : g (vertToSimplex (simplexVert s k)) i ≤ vertToSimplex (simplexVert s k) i := by
      have hceq : (hex_col (simplexVert s k) hmono_k).choose = i := by
        simpa [c, hmono_k] using hk_col
      simpa [hceq] using hspec.2
    exact ⟨vertToSimplex_mem hN hmono_k, vertToSimplex_dist_le hN hs_val k 0, hgle⟩
  choose xSeq wSeq hxMem hwProps using hstep
  obtain ⟨xStar, hxStar, φ, hφ_mono, hxLim⟩ :=
    (isCompact_stdSimplex m).tendsto_subseq hxMem
  have hwLim : ∀ i : Fin (m + 1), Tendsto (fun k => wSeq (φ k) i) atTop (𝓝 xStar) := by
    intro i
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hx_ev := (Metric.tendsto_nhds.mp hxLim) (ε / 2) (half_pos hε)
    have hinv_tend : Tendsto (fun k : ℕ => ((φ k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact h1.comp hφ_mono.tendsto_atTop
    have hinv_ev := (Metric.tendsto_nhds.mp hinv_tend) (ε / 2) (half_pos hε)
    filter_upwards [hx_ev, hinv_ev] with k hkx hkinv
    have hdist1 : dist (wSeq (φ k) i) (xSeq (φ k)) ≤ ((φ k + 1 : ℕ) : ℝ)⁻¹ :=
      (hwProps (φ k) i).2.1
    have hkinv' : ((φ k + 1 : ℕ) : ℝ)⁻¹ < ε / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hkinv
      exact hkinv
    dsimp only [Function.comp_def] at hkx
    exact lt_of_le_of_lt (dist_triangle (wSeq (φ k) i) (xSeq (φ k)) xStar) (by linarith)
  have hle_all : ∀ i : Fin (m + 1), g xStar i ≤ xStar i := by
    intro i
    have hg_tend : Tendsto (fun k => g (wSeq (φ k) i) i) atTop (𝓝 (g xStar i)) := by
      have hcont_at : ContinuousWithinAt g (StdSimplex m) xStar := hg_cont xStar hxStar
      have hw_within : Tendsto (fun k => wSeq (φ k) i) atTop (𝓝[StdSimplex m] xStar) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hwLim i)
          (Eventually.of_forall fun k => (hwProps (φ k) i).1)
      exact ((continuous_apply i).tendsto (g xStar)).comp (hcont_at.tendsto.comp hw_within)
    have hx_tend : Tendsto (fun k => wSeq (φ k) i i) atTop (𝓝 (xStar i)) :=
      ((continuous_apply i).tendsto xStar).comp (hwLim i)
    exact le_of_tendsto_of_tendsto hg_tend hx_tend (Eventually.of_forall fun k => (hwProps (φ k) i).2.2)
  refine ⟨xStar, hxStar, funext fun i => ?_⟩
  by_contra hne
  have hlt : g xStar i < xStar i := lt_of_le_of_ne (hle_all i) hne
  have hsum_lt : ∑ j : Fin (m + 1), g xStar j < ∑ j : Fin (m + 1), xStar j :=
    Finset.sum_lt_sum (fun j _ => hle_all j) ⟨i, Finset.mem_univ _, hlt⟩
  linarith [hxStar.2, (hg_maps hxStar).2]

/-- The closed `ℓ^∞` box `[-R, R]^m` in `Fin m → ℝ`. -/
private def Box (m : ℕ) (R : ℝ) : Set (Fin m → ℝ) :=
  {v | ∀ i, |v i| ≤ R}

/-- Brouwer's Fixed Point Theorem on the box `[-R, R]^m` via simplex-clamp retraction. -/
private lemma brouwer_box {m : ℕ} {R : ℝ} (hR : 0 < R)
    {F : (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : ContinuousOn F (Box m R))
    (hF_maps : Set.MapsTo F (Box m R) (Box m R)) :
    ∃ v ∈ Box m R, F v = v := by
  let scale : ℝ := 2 * ((m : ℝ) + 1) * R
  have hscale_pos : 0 < scale := by positivity
  let P : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun lam i => scale * lam i.castSucc - R
  let clamp : (Fin m → ℝ) → (Fin m → ℝ) := fun v i => max (-R) (min R (v i))
  let Q : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun u =>
    Fin.lastCases (1 - ∑ i : Fin m, (u i + R) / scale) (fun i => (u i + R) / scale)
  have hclamp_mem : ∀ v, clamp v ∈ Box m R := by
    intro v i
    rw [abs_le]
    dsimp only [clamp]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hclamp_id : ∀ v ∈ Box m R, clamp v = v := by
    intro v hv
    ext i
    have habs := abs_le.mp (hv i)
    simp only [clamp, min_eq_right habs.2, max_eq_right habs.1]
  have hQ_mem : ∀ u ∈ Box m R, Q u ∈ StdSimplex m := by
    intro u hu
    constructor
    · intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Q, Fin.lastCases_last]
        have hsum_le : ∑ i : Fin m, (u i + R) / scale ≤ (m : ℝ) / ((m : ℝ) + 1) := by
          have hterm : ∀ i : Fin m, (u i + R) / scale ≤ 1 / ((m : ℝ) + 1) := by
            intro i
            have habs := abs_le.mp (hu i)
            have hnum : u i + R ≤ 2 * R := by linarith
            calc (u i + R) / scale
                ≤ (2 * R) / (2 * ((m : ℝ) + 1) * R) :=
                    div_le_div_of_nonneg_right hnum hscale_pos.le
              _ = 1 / ((m : ℝ) + 1) := by field_simp [hR.ne']
          calc ∑ i : Fin m, (u i + R) / scale
              ≤ ∑ _i : Fin m, (1 / ((m : ℝ) + 1)) := Finset.sum_le_sum fun i _ => hterm i
            _ = (m : ℝ) / ((m : ℝ) + 1) := by simp [div_eq_mul_inv]
        have hlt1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      · simp only [Q, Fin.lastCases_castSucc]
        have habs := abs_le.mp (hu i)
        exact div_nonneg (by linarith) hscale_pos.le
    · rw [Fin.sum_univ_castSucc]
      simp only [Q, Fin.lastCases_castSucc, Fin.lastCases_last]
      ring
  have hPQ : ∀ u, P (Q u) = u := by
    intro u
    ext i
    simp only [P, Q, Fin.lastCases_castSucc]
    field_simp [hscale_pos.ne']
    ring
  let g : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun lam => Q (F (clamp (P lam)))
  have hP_cont : Continuous P :=
    continuous_pi fun i => (continuous_const.mul (continuous_apply i.castSucc)).sub continuous_const
  have hclamp_cont : Continuous clamp :=
    continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))
  have hQ_cont : Continuous Q := by
    have hQ_coord : ∀ k : Fin (m + 1), Continuous (fun u : Fin m → ℝ => Q u k) := by
      intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Q, Fin.lastCases_last]
        exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i : Continuous (fun u : Fin m → ℝ => u i)).add continuous_const).div_const scale)
      · simp only [Q, Fin.lastCases_castSucc]
        exact ((continuous_apply i : Continuous (fun u : Fin m → ℝ => u i)).add continuous_const).div_const scale
    exact continuous_pi hQ_coord
  have hg_cont : ContinuousOn g (StdSimplex m) :=
    hQ_cont.continuousOn.comp
      (hF_cont.comp (hclamp_cont.comp hP_cont).continuousOn fun lam _ => hclamp_mem (P lam))
      fun lam _ => Set.mem_univ _
  have hg_maps : Set.MapsTo g (StdSimplex m) (StdSimplex m) := fun lam _ =>
    hQ_mem _ (hF_maps (hclamp_mem (P lam)))
  obtain ⟨lam, _, hfix⟩ := brouwer_stdSimplex hg_cont hg_maps
  have hPlam_eq : P lam = F (clamp (P lam)) := by
    calc P lam = P (g lam) := by rw [hfix]
      _ = F (clamp (P lam)) := hPQ _
  have hPlam_mem : P lam ∈ Box m R := by
    rw [hPlam_eq]
    exact hF_maps (hclamp_mem (P lam))
  refine ⟨P lam, hPlam_mem, ?_⟩
  rw [hclamp_id (P lam) hPlam_mem] at hPlam_eq
  exact hPlam_eq.symm

end Brouwer

/-! ### Section 3: Weak compactness, continuity of the unique minimizer, and main theorem -/

section FunctionalAnalysis

/-- Every weakly compact subset of a real normed space is norm-bounded (via Banach–Steinhaus). -/
private lemma weakCompact_norm_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖x‖ ≤ M := by
  let g : K → StrongDual ℝ (StrongDual ℝ E) := fun x => NormedSpace.inclusionInDoubleDual ℝ E x.1
  have hpt : ∀ φ : StrongDual ℝ E, ∃ C : ℝ, ∀ x : K, ‖g x φ‖ ≤ C := by
    intro φ
    have hcont : Continuous (fun w : WeakSpace ℝ E => φ ((toWeakSpace ℝ E).symm w)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ
    have hcomp : IsCompact ((fun w : WeakSpace ℝ E => φ ((toWeakSpace ℝ E).symm w)) ''
        (toWeakSpace ℝ E '' K)) := hK.image hcont
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall 0
    refine ⟨C, fun x => ?_⟩
    have hmem : φ x.1 ∈ (fun w : WeakSpace ℝ E => φ ((toWeakSpace ℝ E).symm w)) ''
        (toWeakSpace ℝ E '' K) :=
      ⟨toWeakSpace ℝ E x.1, ⟨x.1, x.2, rfl⟩, by simp⟩
    have hball := hC hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    simpa [g, NormedSpace.dual_def] using hball
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨max C 0, le_max_right C 0, fun x hx => ?_⟩
  have hnorm : ‖x‖ = ‖g ⟨x, hx⟩‖ := by
    change ‖x‖ = ‖(NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)) x‖
    exact ((NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).norm_map x).symm
  rw [hnorm]
  exact (hC ⟨x, hx⟩).trans (le_max_left C 0)

/-- A nonempty weakly compact set `K` with `0 ∉ K` is separated from `0` by finitely many functionals. -/
private lemma weakCompact_sep_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K)) (hKne : K.Nonempty) (h0 : (0 : E) ∉ K) :
    ∃ (m : ℕ) (_ : 0 < m) (ψ : Fin m → (E →L[ℝ] ℝ)) (ε : ℝ),
      0 < ε ∧ ∀ x ∈ K, ∃ i : Fin m, ε ≤ |ψ i x| := by
  classical
  have hdual : ∀ x : K, ∃ ψ : E →L[ℝ] ℝ, ψ x.1 = ‖x.1‖ := by
    intro x
    have hx0 : x.1 ≠ 0 := fun h => h0 (h ▸ x.2)
    obtain ⟨ψ, _, hψ⟩ := exists_dual_vector ℝ x.1 (norm_ne_zero_iff.mpr hx0)
    exact ⟨ψ, hψ⟩
  choose ψFam hψFam using hdual
  let U : K → Set (WeakSpace ℝ E) := fun x =>
    {w | ‖x.1‖ / 2 < ψFam x ((toWeakSpace ℝ E).symm w)}
  have hUopen : ∀ x : K, IsOpen (U x) := fun x =>
    isOpen_lt continuous_const (WeakBilin.eval_continuous (topDualPairing ℝ E).flip (ψFam x))
  have hUcov : toWeakSpace ℝ E '' K ⊆ ⋃ x : K, U x := by
    rintro w ⟨x, hx, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    show ‖x‖ / 2 < ψFam ⟨x, hx⟩ ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E x))
    rw [LinearEquiv.symm_apply_apply, hψFam ⟨x, hx⟩]
    linarith
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover U hUopen hUcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x0, hx0⟩ := hKne
    have hmem := hs_cov ⟨x0, hx0, rfl⟩
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hy, _⟩ := hmem
    exact ⟨y, hy⟩
  let eqv := s.equivFin
  refine ⟨s.card, Finset.card_pos.mpr hs_ne, fun i => ψFam (eqv.symm i).1,
    s.inf' hs_ne (fun x => ‖x.1‖ / 2), ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro x _
    have hx0 : x.1 ≠ 0 := fun h => h0 (h ▸ x.2)
    exact half_pos (norm_pos_iff.mpr hx0)
  · intro x hx
    have hmem := hs_cov ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hy, hxy⟩ := hmem
    refine ⟨eqv ⟨y, hy⟩, ?_⟩
    have hinf : s.inf' hs_ne (fun z => ‖z.1‖ / 2) ≤ ‖y.1‖ / 2 := Finset.inf'_le _ hy
    have hval : ‖y.1‖ / 2 < ψFam y x := by
      simpa [U] using hxy
    have hidx : (eqv.symm (eqv ⟨y, hy⟩)).1 = y := by simp
    dsimp only
    rw [hidx]
    exact hinf.trans (hval.le.trans (le_abs_self _))

/-- Norm-to-weak continuity of the unique minimizer map `φ ↦ argmin_{x ∈ K} T(φ)(x)`. -/
private lemma continuous_minimizer_weak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {T : (E →L[ℝ] ℝ) → (E →L[ℝ] ℝ)}
    (hK : IsCompact (toWeakSpace ℝ E '' K))
    (hT : Continuous T)
    (ha : ∀ φ : E →L[ℝ] ℝ, ∃! x : E, x ∈ K ∧ (∀ y ∈ K, T φ x ≤ T φ y) ∧ T φ x ≤ 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ K, ‖x‖ ≤ M) :
    Continuous (fun φ : E →L[ℝ] ℝ => toWeakSpace ℝ E (ha φ).choose) := by
  let xMin : (E →L[ℝ] ℝ) → E := fun φ => (ha φ).choose
  have hxSpec : ∀ φ, xMin φ ∈ K ∧ (∀ y ∈ K, T φ (xMin φ) ≤ T φ y) ∧ T φ (xMin φ) ≤ 0 :=
    fun φ => (ha φ).choose_spec.1
  rw [continuous_iff_continuousAt]
  intro φ₀
  rw [ContinuousAt, tendsto_nhds]
  intro U hU_open hU_mem
  by_contra hnot
  -- Build a nontrivial filter of points near `φ₀` whose minimizer lands outside `U`
  let F : Filter (E →L[ℝ] ℝ) := 𝓝 φ₀ ⊓ 𝓟 {φ | toWeakSpace ℝ E (xMin φ) ∉ U}
  have hF_ne : F.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    by_contra hempty
    apply hnot
    filter_upwards [hS] with φ hφ
    by_contra hnout
    exact hempty ⟨φ, hφ, hnout⟩
  have hmap_le : Filter.map (fun φ => toWeakSpace ℝ E (xMin φ)) F ≤ 𝓟 (toWeakSpace ℝ E '' K) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun φ => ⟨xMin φ, (hxSpec φ).1, rfl⟩
  obtain ⟨wStar, hwStar_mem, hclust⟩ := hK.exists_clusterPt hmap_le
  obtain ⟨xStar, hxStar_K, rfl⟩ := hwStar_mem
  -- First, `toWeakSpace ℝ E xStar ∉ U` because `U` is open and disjoint from the mapped filter
  have hxStar_notU : toWeakSpace ℝ E xStar ∉ U := by
    intro hxU
    have hmemU : U ∈ 𝓝 (toWeakSpace ℝ E xStar) := hU_open.mem_nhds hxU
    have hmemCompl : Uᶜ ∈ Filter.map (fun φ => toWeakSpace ℝ E (xMin φ)) F := by
      rw [Filter.mem_map]
      exact Filter.mem_inf_of_right (Filter.mem_principal_self _)
    have hinter := hclust.nonempty_of_mem
      (Filter.inter_mem (Filter.mem_inf_of_left hmemU) (Filter.mem_inf_of_right hmemCompl))
    obtain ⟨z, hzU, hznU⟩ := hinter
    exact hznU hzU
  -- Helper: for any `δ > 0`, find `φ` close to `φ₀` with `|T φ₀ (xMin φ) - T φ₀ xStar| < δ`
  have happrox : ∀ δ : ℝ, 0 < δ → ∃ φ : E →L[ℝ] ℝ,
      ‖T φ - T φ₀‖ < δ / (3 * (M + 1)) ∧ |T φ₀ (xMin φ) - T φ₀ xStar| < δ / 3 := by
    intro δ hδ
    have hden : 0 < 3 * (M + 1) := by positivity
    have hV_nhds : {φ : E →L[ℝ] ℝ | ‖T φ - T φ₀‖ < δ / (3 * (M + 1))} ∈ 𝓝 φ₀ := by
      have hopen : IsOpen {φ : E →L[ℝ] ℝ | ‖T φ - T φ₀‖ < δ / (3 * (M + 1))} :=
        isOpen_lt (hT.sub continuous_const).norm continuous_const
      exact hopen.mem_nhds (by simp [div_pos hδ hden])
    have hW_nhds : {w : WeakSpace ℝ E |
        |T φ₀ ((toWeakSpace ℝ E).symm w) - T φ₀ xStar| < δ / 3} ∈ 𝓝 (toWeakSpace ℝ E xStar) := by
      have hcont : Continuous (fun w : WeakSpace ℝ E => T φ₀ ((toWeakSpace ℝ E).symm w)) :=
        WeakBilin.eval_continuous (topDualPairing ℝ E).flip (T φ₀)
      have hopen : IsOpen {w : WeakSpace ℝ E |
          |T φ₀ ((toWeakSpace ℝ E).symm w) - T φ₀ xStar| < δ / 3} :=
        isOpen_lt (hcont.sub continuous_const).abs continuous_const
      exact hopen.mem_nhds (by simp [div_pos hδ (by norm_num : (0 : ℝ) < 3)])
    have hpreV : {φ : E →L[ℝ] ℝ | ‖T φ - T φ₀‖ < δ / (3 * (M + 1))} ∈ F :=
      Filter.mem_inf_of_left hV_nhds
    have hne' : (𝓝 (toWeakSpace ℝ E xStar) ⊓
        Filter.map (fun φ => toWeakSpace ℝ E (xMin φ)) F).NeBot := hclust.neBot
    have himV : (fun φ => toWeakSpace ℝ E (xMin φ)) ''
        {φ : E →L[ℝ] ℝ | ‖T φ - T φ₀‖ < δ / (3 * (M + 1))} ∈
        Filter.map (fun φ => toWeakSpace ℝ E (xMin φ)) F :=
      Filter.image_mem_map hpreV
    obtain ⟨w, hwW, φ, hφV, rfl⟩ := hne'.nonempty_of_mem
      (Filter.inter_mem (Filter.mem_inf_of_left hW_nhds) (Filter.mem_inf_of_right himV))
    exact ⟨φ, hφV, by simpa using hwW⟩
  -- Prove `xStar` is a minimizer of `T φ₀` on `K` with `T φ₀ xStar ≤ 0`
  have hxStar_min : ∀ y ∈ K, T φ₀ xStar ≤ T φ₀ y := by
    intro y hy
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨φ, hTclose, hWclose⟩ := happrox δ hδ
    have h1 : T φ₀ xStar - T φ₀ (xMin φ) < δ / 3 := by
      have := (abs_lt.mp hWclose).1; linarith
    have h2 : T φ₀ (xMin φ) - T φ (xMin φ) ≤ δ / 3 := by
      have hsub : T φ₀ (xMin φ) - T φ (xMin φ) = -(T φ - T φ₀) (xMin φ) := by simp
      rw [hsub]
      calc -(T φ - T φ₀) (xMin φ)
          ≤ |(T φ - T φ₀) (xMin φ)| := neg_le_abs _
        _ = ‖(T φ - T φ₀) (xMin φ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖T φ - T φ₀‖ * ‖xMin φ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (δ / (3 * (M + 1))) * M :=
            mul_le_mul hTclose.le (hM _ (hxSpec φ).1) (norm_nonneg _) (by positivity)
        _ ≤ δ / 3 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
            nlinarith
    have h3 : T φ (xMin φ) ≤ T φ y := (hxSpec φ).2.1 y hy
    have h4 : T φ y - T φ₀ y ≤ δ / 3 := by
      have hsub : T φ y - T φ₀ y = (T φ - T φ₀) y := rfl
      rw [hsub]
      calc (T φ - T φ₀) y
          ≤ |(T φ - T φ₀) y| := le_abs_self _
        _ = ‖(T φ - T φ₀) y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖T φ - T φ₀‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (δ / (3 * (M + 1))) * M :=
            mul_le_mul hTclose.le (hM y hy) (norm_nonneg _) (by positivity)
        _ ≤ δ / 3 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
            nlinarith
    linarith
  have hxStar_nonpos : T φ₀ xStar ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨φ, hTclose, hWclose⟩ := happrox δ hδ
    have h1 : T φ₀ xStar - T φ₀ (xMin φ) < δ / 3 := by
      have := (abs_lt.mp hWclose).1; linarith
    have h2 : T φ₀ (xMin φ) - T φ (xMin φ) ≤ δ / 3 := by
      have hsub : T φ₀ (xMin φ) - T φ (xMin φ) = -(T φ - T φ₀) (xMin φ) := by simp
      rw [hsub]
      calc -(T φ - T φ₀) (xMin φ)
          ≤ |(T φ - T φ₀) (xMin φ)| := neg_le_abs _
        _ = ‖(T φ - T φ₀) (xMin φ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖T φ - T φ₀‖ * ‖xMin φ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (δ / (3 * (M + 1))) * M :=
            mul_le_mul hTclose.le (hM _ (hxSpec φ).1) (norm_nonneg _) (by positivity)
        _ ≤ δ / 3 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
            nlinarith
    have h3 : T φ (xMin φ) ≤ 0 := (hxSpec φ).2.2
    linarith
  have hxStar_eq : xStar = xMin φ₀ :=
    (ha φ₀).choose_spec.2 xStar ⟨hxStar_K, hxStar_min, hxStar_nonpos⟩
  rw [hxStar_eq] at hxStar_notU
  exact hxStar_notU hU_mem

/-- Main theorem proving `OMA.S_mo_489707.main`. -/
private theorem main_proof :
    ∀ (E : Type _) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (K : Set E) (T : (E →L[ℝ] ℝ) → (E →L[ℝ] ℝ)),
      ¬ FiniteDimensional ℝ E →
      IsCompact (toWeakSpace ℝ E '' K) →
      Continuous T →
      (∀ φ : E →L[ℝ] ℝ, ∃! x : E, x ∈ K ∧ (∀ y ∈ K, T φ x ≤ T φ y) ∧ T φ x ≤ 0) →
      (∃ C : ℝ, ∀ φ : E →L[ℝ] ℝ, ‖T φ - φ‖ ≤ C) →
      (0 : E) ∈ K := by
  intro E _ _ _ K T _ hK hT ha hC_ex
  by_contra h0
  obtain ⟨C0, hC0⟩ := hC_ex
  let C : ℝ := max C0 0
  have hC_nn : 0 ≤ C := le_max_right C0 0
  have hC : ∀ φ : E →L[ℝ] ℝ, ‖T φ - φ‖ ≤ C := fun φ => (hC0 φ).trans (le_max_left C0 0)
  have hKne : K.Nonempty := ⟨(ha 0).choose, (ha 0).choose_spec.1.1⟩
  obtain ⟨M, hM0, hM⟩ := weakCompact_norm_bounded hK
  obtain ⟨m, hm_pos, ψ, ε, hε_pos, hsep⟩ := weakCompact_sep_zero hK hKne h0
  let xMin : (E →L[ℝ] ℝ) → E := fun φ => (ha φ).choose
  have hxSpec : ∀ φ, xMin φ ∈ K ∧ (∀ y ∈ K, T φ (xMin φ) ≤ T φ y) ∧ T φ (xMin φ) ≤ 0 :=
    fun φ => (ha φ).choose_spec.1
  have hxCont : Continuous (fun φ => toWeakSpace ℝ E (xMin φ)) :=
    continuous_minimizer_weak hK hT ha hM0 hM
  let φMap : (Fin m → ℝ) → (E →L[ℝ] ℝ) := fun v => ∑ i : Fin m, v i • ψ i
  have hφCont : Continuous φMap :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  let h : (Fin m → ℝ) → (Fin m → ℝ) := fun v i => ψ i (xMin (φMap v))
  have hhCont : Continuous h := by
    refine continuous_pi fun i => ?_
    have heval : Continuous (fun w : WeakSpace ℝ E => ψ i ((toWeakSpace ℝ E).symm w)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ E).flip (ψ i)
    simpa [h, Function.comp_def] using heval.comp (hxCont.comp hφCont)
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let supN : (Fin m → ℝ) → ℝ := fun w => Finset.univ.sup' Finset.univ_nonempty (fun i => |w i|)
  have hsupN_cont : Continuous supN := by
    have : ∀ s : Finset (Fin m), (hs : s.Nonempty) →
        Continuous (fun w : Fin m → ℝ => s.sup' hs (fun i => |w i|)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a t ha ih =>
          intro hs
          by_cases ht : t.Nonempty
          · have heq : (fun w : Fin m → ℝ => (insert a t).sup' hs (fun i => |w i|)) =
                (fun w : Fin m → ℝ => max |w a| (t.sup' ht (fun i => |w i|))) := by
              ext w; exact Finset.sup'_insert ht _
            rw [heq]
            exact (continuous_apply a).abs.max (ih ht)
          · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
            subst hte
            simpa using (continuous_apply a).abs
    exact this Finset.univ Finset.univ_nonempty
  have hsupN_ge : ∀ v : Fin m → ℝ, ε ≤ supN (h v) := by
    intro v
    obtain ⟨i, hi⟩ := hsep (xMin (φMap v)) (hxSpec (φMap v)).1
    exact hi.trans (Finset.le_sup' (fun j : Fin m => |h v j|) (Finset.mem_univ i))
  have hsupN_pos : ∀ v : Fin m → ℝ, 0 < supN (h v) := fun v => lt_of_lt_of_le hε_pos (hsupN_ge v)
  let R : ℝ := (C * M + 1) / ε
  have hR_pos : 0 < R := by positivity
  let F : (Fin m → ℝ) → (Fin m → ℝ) := fun v i => (R / supN (h v)) * h v i
  have hF_cont : Continuous F :=
    continuous_pi fun i =>
      (continuous_const.div (hsupN_cont.comp hhCont) fun v => (hsupN_pos v).ne').mul
        ((continuous_apply i).comp hhCont)
  have hF_maps : Set.MapsTo F (Box m R) (Box m R) := by
    intro v _ i
    dsimp only [F]
    rw [abs_mul, abs_div, abs_of_pos hR_pos, abs_of_pos (hsupN_pos v), div_mul_eq_mul_div]
    rw [div_le_iff₀ (hsupN_pos v)]
    have hle : |h v i| ≤ supN (h v) := Finset.le_sup' (fun j => |h v j|) (Finset.mem_univ i)
    nlinarith
  obtain ⟨v, hvBox, hvFix⟩ := brouwer_box hR_pos hF_cont.continuousOn hF_maps
  -- Upper bound on `∑ i, v i * h v i` from `(ha)` and `(hb)`
  have hdot_le : ∑ i : Fin m, v i * h v i ≤ C * M := by
    have hsum_eq : ∑ i : Fin m, v i * h v i = φMap v (xMin (φMap v)) := by
      simp [φMap, h, smul_eq_mul]
    rw [hsum_eq]
    have hTle : T (φMap v) (xMin (φMap v)) ≤ 0 := (hxSpec (φMap v)).2.2
    have hdiff : φMap v (xMin (φMap v)) =
        T (φMap v) (xMin (φMap v)) - (T (φMap v) - φMap v) (xMin (φMap v)) := by simp
    rw [hdiff]
    have hbd : -(T (φMap v) - φMap v) (xMin (φMap v)) ≤ C * M := by
      calc -(T (φMap v) - φMap v) (xMin (φMap v))
          ≤ |(T (φMap v) - φMap v) (xMin (φMap v))| := neg_le_abs _
        _ = ‖(T (φMap v) - φMap v) (xMin (φMap v))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖T (φMap v) - φMap v‖ * ‖xMin (φMap v)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * M := mul_le_mul (hC (φMap v)) (hM _ (hxSpec (φMap v)).1) (norm_nonneg _) hC_nn
    linarith
  -- Lower bound on `∑ i, v i * h v i` from fixed point `F v = v`
  have hdot_ge : C * M + 1 ≤ ∑ i : Fin m, v i * h v i := by
    have hhv : ∀ i : Fin m, h v i = (supN (h v) / R) * v i := by
      intro i
      have hfi : (R / supN (h v)) * h v i = v i := congr_fun hvFix i
      have hne1 : R ≠ 0 := hR_pos.ne'
      have hne2 : supN (h v) ≠ 0 := (hsupN_pos v).ne'
      calc h v i = (supN (h v) / R) * ((R / supN (h v)) * h v i) := by field_simp [hne1, hne2]
        _ = (supN (h v) / R) * v i := by rw [hfi]
    have hterm_nn : ∀ i : Fin m, 0 ≤ v i * h v i := by
      intro i
      rw [hhv i]
      have : 0 ≤ supN (h v) / R := div_nonneg (hsupN_pos v).le hR_pos.le
      have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
      nlinarith
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m => |h v i|)
    have hvi0_abs : |v i0| = R := by
      have hfi : (R / supN (h v)) * h v i0 = v i0 := congr_fun hvFix i0
      rw [← hfi, abs_mul, abs_div, abs_of_pos hR_pos, abs_of_pos (hsupN_pos v)]
      have hne : supN (h v) ≠ 0 := (hsupN_pos v).ne'
      change R / supN (h v) * |h v i0| = R
      rw [← hi0, div_mul_cancel₀ _ hne]
    have hvi0_sq : v i0 * v i0 = R * R := by
      have h1 : |v i0| * |v i0| = R * R := by rw [hvi0_abs]
      simpa [abs_mul_abs_self] using h1
    have hsingle : supN (h v) * R ≤ v i0 * h v i0 := by
      rw [hhv i0]
      have h1 : v i0 * (supN (h v) / R * v i0) = supN (h v) / R * (v i0 * v i0) := by ring
      rw [h1, hvi0_sq]
      have hne : R ≠ 0 := hR_pos.ne'
      have h2 : supN (h v) / R * (R * R) = supN (h v) * R := by field_simp [hne]
      rw [h2]
    have hsum_ge : v i0 * h v i0 ≤ ∑ i : Fin m, v i * h v i :=
      Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i0)
    have hεR : C * M + 1 = ε * R := by
      dsimp only [R]
      field_simp [hε_pos.ne']
    have hmul_ge : ε * R ≤ supN (h v) * R :=
      mul_le_mul_of_nonneg_right (hsupN_ge v) hR_pos.le
    linarith
  linarith

end FunctionalAnalysis

end OMA_mo_489707

theorem OMA.solution : type_of% @OMA.S_mo_489707.main := by
  intro E _ _ _ K T hinf hK hT ha hC
  exact OMA_mo_489707.main_proof E K T hinf hK hT ha hC
