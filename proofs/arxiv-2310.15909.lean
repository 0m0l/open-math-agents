import OMAStatements.S_arxiv_2310_15909

namespace OMA.S_arxiv_2310_15909

open scoped Classical
noncomputable section

def quota (s : ℕ) := s * (s - 1) / 6
abbrev Hue (n : ℕ) := Fin (quota n)
abbrev Points (n : ℕ) := Finset (Fin n)
abbrev Colors (n : ℕ) := Finset (Hue n)
abbrev Graph (n : ℕ) := Finset (Points n)
abbrev SystemH (n : ℕ) := Hue n → Set (Points n)

def scale : ℕ := 10^26
def shrink (s : ℕ) := s / scale
def theta : ℝ := (1 : ℝ) / (scale : ℝ)
def rho : ℝ := theta^4
def beta : ℝ := 1 / 10^22
def density : ℝ := 749999 / 1000000

variable {n : ℕ}

def pairs (V : Points n) : Graph n := V.powersetCard 2
def deg (G : Graph n) (x : Fin n) := (G.filter (x ∈ ·)).card

def uniform (H : SystemH n) : Prop :=
  ∀ i e, e ∈ H i → e.card = 3

def high (H : SystemH n) (c : ℝ) : Prop :=
  ∀ i (x y : Fin n), x ≠ y → (3 : ℝ) * n / 4 + c ≤
    (({z : Fin n | z ≠ x ∧ z ≠ y ∧ (insert z {x, y} : Points n) ∈ H i} :
      Set (Fin n)).ncard : ℝ)

def completions (h : Set (Points n)) (U : Points n) (x y : Fin n) : ℕ :=
  (U.filter (fun z => z ≠ x ∧ z ≠ y ∧ (insert z {x, y} : Points n) ∈ h)).card

def rich (H : SystemH n) (A : Colors n) (V U : Points n) : Prop :=
  ∀ i ∈ A, ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
    density * U.card ≤ (completions (H i) U x y : ℝ)

def near (r : ℝ) (G : Graph n) (V : Points n) : Prop :=
  ∀ x ∈ V, (deg (pairs V \ G) x : ℝ) ≤ r * V.card

def dense (G : Graph n) (V : Points n) : Prop :=
  G ⊆ pairs V ∧ ∀ x ∈ V, (deg (pairs V \ G) x : ℝ) + 1 ≤ beta * V.card

def valid (V : Points n) (G : Graph n) (A : Colors n) : Prop :=
  G ⊆ pairs V ∧ (∀ x, Even (deg G x)) ∧ G.card = 3 * A.card

def tiles (H : SystemH n) (G : Graph n) (A : Colors n) : Prop :=
  ∃ T : Hue n → Points n, (∀ i ∈ A, T i ∈ H i) ∧
    ∀ e : Points n, e.card = 2 →
      (∀ i ∈ A, e ⊆ T i → e ∈ G) ∧ (e ∈ G → ∃! i, i ∈ A ∧ e ⊆ T i)

def weighted (h : Set (Points n)) (V : Points n) (G : Graph n) : Prop :=
  ∃ w : Points n → ℝ,
    (∀ t, 0 ≤ w t ∧ w t ≤ (32 : ℝ) / (V.card : ℝ)) ∧
    (∀ t, w t ≠ 0 → t ∈ V.powersetCard 3 ∧ pairs t ⊆ G ∧ t ∈ h) ∧
    ∀ e ∈ G, (∑ t : Points n, if e ⊆ t then w t else 0) = 1

def Fractional : Prop :=
  ∀ {m : ℕ} (V : Points m) (G : Graph m) (h : Set (Points m)),
    dense G V → (∀ t ∈ h, t.card = 3) →
    (∀ x ∈ V, ∀ y ∈ V, x ≠ y → density * V.card ≤ (completions h V x y : ℝ)) →
    weighted h V G

def Nibble : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, ∀ {m : ℕ} (H : SystemH m) (V : Points m)
    (G : Graph m) (A : Colors m), b ≤ V.card → uniform H → dense G V →
    G.card = 3 * A.card → (∀ i ∈ A, weighted (H i) V G) →
    ∃ L ⊆ G, ∃ I ⊆ A, tiles H (G \ L) (A \ I) ∧
      ∀ x ∈ V, (deg L x : ℝ) ≤ ε * V.card

def Rainbow : Prop :=
  ∃ b : ℕ, ∀ {m : ℕ} (S : Points m) (A : Colors m) (E : Hue m → Graph m),
    b ≤ S.card → S.card = 2 * A.card →
    (∀ i ∈ A, E i ⊆ pairs S ∧ ∀ x ∈ S, 3 * S.card ≤ 5 * deg (E i) x) →
    ∃ k : ℕ, 0 < k ∧ S.card ≤ 40 * k ∧ ∃ T : Fin k → Hue m → Points m,
      (∀ j, ∀ i ∈ A, T j i ∈ E i) ∧
      (∀ j, ∀ x ∈ S, ∃! i, i ∈ A ∧ x ∈ T j i) ∧
      ∀ j l, j ≠ l → ∀ i ∈ A, ∀ h ∈ A, T j i ≠ T l h

def ReduceAt (b : ℕ) : Prop :=
  ∀ {m : ℕ} (H : SystemH m) (V U W : Points m) (G : Graph m) (A D J : Colors m),
    uniform H → b ≤ V.card → U ⊆ V → U.card = shrink V.card →
    W ⊆ U → W.card ≤ shrink U.card → valid V G A →
    near (theta^2) G V → near (rho^2) G U →
    D ⊆ A → D.card = quota U.card → J ⊆ D → J.card ≤ quota (shrink U.card) →
    rich H A V V → rich H A V U →
    ∃ L ⊆ G, ∃ I ⊆ D, J ⊆ I ∧ valid U L I ∧ near (theta^2) L U ∧
      pairs W \ L = pairs W \ G ∧ tiles H (G \ L) (A \ I)

def Reserve : Prop :=
  ∀ B : ℕ, ∃ a : ℕ, B ≤ a ∧ ∃ c : ℝ, 0 ≤ c ∧ ∃ b : ℕ,
    ∀ {m : ℕ} (H : SystemH m) (R Z : Points m) (D K : Colors m),
    b ≤ m → (m % 6 = 1 ∨ m % 6 = 3) → uniform H → high H c →
    R ⊆ Z → Z.card ≤ a → R.card ≤ B → K ⊆ D → K.card ≤ quota B →
    D.card ≤ quota (shrink m) →
    ∃ F ⊆ pairs (Finset.univ : Points m), ∃ J : Colors m, Disjoint J D ∧
      valid Finset.univ (pairs Finset.univ \ F) (Finset.univ \ J) ∧
      (∀ V : Points m, V ⊆ Z ∨ a < V.card → near (rho^2) (pairs Finset.univ \ F) V) ∧
      ∀ (L : Graph m) (I : Colors m), valid R L I → I ⊆ K → tiles H (F ∪ L) (J ∪ I)

inductive Tower (H : SystemH n) (b a : ℕ) (Z : Points n) :
    Points n → Colors n → Points n → Colors n → Points n → Colors n → Prop
  | stop {R K} : Tower H b a Z R K ∅ ∅ R K
  | step {V : Points n} {C : Colors n} {U : Points n} {D : Colors n} {W : Points n} {J : Colors n} {R : Points n} {K : Colors n} :
      b ≤ V.card → (V ⊆ Z ∨ a < V.card) →
      U ⊆ V → U.card = shrink V.card → (U ⊆ Z ∨ a < U.card) →
      D ⊆ C → D.card = quota U.card → rich H C V V → rich H C V U →
      Tower H b a Z U D W J R K → Tower H b a Z V C U D R K

def Sampling : Prop :=
  ∀ b : ℕ, ∃ B : ℕ, ∀ a : ℕ, B ≤ a → ∃ d : ℕ, ∀ {m : ℕ} (H : SystemH m),
    d ≤ m → high H 0 →
    ∃ (Z R U : Points m) (D K : Colors m),
      R ⊆ Z ∧ Z.card ≤ a ∧ R.card ≤ B ∧ K ⊆ D ∧ K.card ≤ quota B ∧
      D.card ≤ quota (shrink m) ∧ a < m ∧
      Tower H b a Z Finset.univ Finset.univ U D R K

theorem tiles.join {H : SystemH n} {G L : Graph n} {A I : Colors n}
    (tg : tiles H G A) (tl : tiles H L I) (dg : Disjoint G L) (da : Disjoint A I) :
    tiles H (G ∪ L) (A ∪ I) := by
  obtain ⟨T, ht, et⟩ := tg
  obtain ⟨S, hs, es⟩ := tl
  refine ⟨fun i => if i ∈ A then T i else S i, ?_, ?_⟩
  · intro i hi
    by_cases h : i ∈ A
    · simpa only [if_pos h] using ht i h
    · simpa only [if_neg h] using hs i ((Finset.mem_union.mp hi).resolve_left h)
  intro e he
  obtain ⟨tmem, tu⟩ := et e he
  obtain ⟨smem, su⟩ := es e he
  constructor
  · intro i hi sub
    by_cases h : i ∈ A
    · simp only [if_pos h] at sub
      exact Finset.mem_union_left _ (tmem i h sub)
    · simp only [if_neg h] at sub
      exact Finset.mem_union_right _ (smem i ((Finset.mem_union.mp hi).resolve_left h) sub)
  intro hg
  rcases Finset.mem_union.mp hg with h | h
  · obtain ⟨i, ⟨hi, ei⟩, ui⟩ := tu h
    refine ⟨i, ⟨Finset.mem_union_left _ hi, by simp only [if_pos hi]; exact ei⟩, ?_⟩
    rintro j ⟨hj, ej⟩
    by_cases hj' : j ∈ A
    · simp only [if_pos hj'] at ej
      exact ui j ⟨hj', ej⟩
    · simp only [if_neg hj'] at ej
      exact (Finset.disjoint_left.mp dg h
        (smem j ((Finset.mem_union.mp hj).resolve_left hj') ej)).elim
  · obtain ⟨i, ⟨hi, ei⟩, ui⟩ := su h
    have hn : i ∉ A := fun ha => Finset.disjoint_left.mp da ha hi
    refine ⟨i, ⟨Finset.mem_union_right _ hi, by simp only [if_neg hn]; exact ei⟩, ?_⟩
    rintro j ⟨hj, ej⟩
    by_cases hj' : j ∈ A
    · simp only [if_pos hj'] at ej
      exact (Finset.disjoint_left.mp dg (tmem j hj' ej) h).elim
    · simp only [if_neg hj'] at ej
      exact ui j ⟨(Finset.mem_union.mp hj).resolve_left hj', ej⟩

theorem Tower.front {H : SystemH n} {b a : ℕ} {Z V U R : Points n} {C D K : Colors n}
    (t : Tower H b a Z V C U D R K) :
    U ⊆ V ∧ U.card ≤ shrink V.card ∧ D ⊆ C ∧ D.card ≤ quota (shrink V.card) := by
  cases t with
  | stop => simp
  | step _ _ uv size _ dc count _ _ _ =>
    exact ⟨uv, size.le, dc, le_of_eq (count.trans (congrArg quota size))⟩

theorem pairs.mono {U V : Points n} (h : U ⊆ V) : pairs U ⊆ pairs V := by
  intro e he
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp he
  exact Finset.mem_powersetCard.mpr ⟨sub.trans h, card⟩

theorem Tower.peel {H : SystemH n} {b a : ℕ} {Z V U R : Points n} {C D K : Colors n}
    (t : Tower H b a Z V C U D R K) (u : uniform H) (red : ReduceAt b)
    (G₀ : Graph n) (fresh : ∀ Y : Points n, Y ⊆ Z ∨ a < Y.card → near (rho^2) G₀ Y)
    (G : Graph n) (A : Colors n) (ok : valid V G A) (bound : near (theta^2) G V)
    (agree : pairs U \ G = pairs U \ G₀) (ac : A ⊆ C) (da : D ⊆ A) :
    ∃ L ⊆ G, ∃ I ⊆ A, valid R L I ∧ I ⊆ K ∧ tiles H (G \ L) (A \ I) := by
  induction t generalizing G A with
  | stop =>
    refine ⟨G, Finset.Subset.refl _, A, Finset.Subset.refl _, ok, ac, ?_⟩
    simp [tiles]
  | @step V C U D W J R K big _ uv us cut dc ds rv ru tail ih =>
    obtain ⟨wu, ws, jd, js⟩ := tail.front
    have inner : near (rho^2) G U := by
      unfold near
      rw [agree]
      exact fresh U cut
    obtain ⟨L, lg, I, id', ji, ok', bound', agree', pack⟩ :=
      red H V U W G A D J u big uv us wu ws ok bound inner da ds jd js
        (fun i hi => rv i (ac hi)) (fun i hi => ru i (ac hi))
    have new : pairs W \ L = pairs W \ G₀ := by
      rw [agree']
      ext e
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      by_cases hw : e ∈ pairs W
      · have h := Finset.ext_iff.mp agree e
        simpa only [Finset.mem_sdiff, pairs.mono wu hw, true_and, hw] using h
      · simp [hw]
    obtain ⟨P, pl, B, bi, last, bk, more⟩ := ih L I ok' bound' new id' ji
    have ia := id'.trans da
    have union_diff {α : Type} [DecidableEq α] {X Y Z : Finset α}
        (zy : Z ⊆ Y) (yx : Y ⊆ X) : X \ Y ∪ (Y \ Z) = X \ Z := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (fun h => ⟨h.1, fun hz => h.2 (zy hz)⟩)
        (fun h => ⟨yx h.1, h.2⟩), fun h => (em (x ∈ Y)).elim
        (fun hy => Or.inr ⟨hy, h.2⟩) (fun hy => Or.inl ⟨h.1, hy⟩)⟩
    refine ⟨P, pl.trans lg, B, bi.trans ia, last, bk, ?_⟩
    rw [← union_diff pl lg, ← union_diff bi ia]
    exact pack.join more
      (Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1)
      (Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1)

theorem finish {H : SystemH n} {F L : Graph n} {J I : Colors n}
    (f : F ⊆ pairs Finset.univ) (l : L ⊆ pairs Finset.univ \ F)
    (tj : tiles H (F ∪ L) (J ∪ I))
    (ti : tiles H ((pairs Finset.univ \ F) \ L) ((Finset.univ \ J) \ I)) :
    tiles H (pairs Finset.univ) Finset.univ := by
  have restore {α : Type} [DecidableEq α] {X Y Z : Finset α}
      (yx : Y ⊆ X) (zx : Z ⊆ X) : Y ∪ Z ∪ ((X \ Y) \ Z) = X := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hy : x ∈ Y → x ∈ X := fun h => yx h
    have hz : x ∈ Z → x ∈ X := fun h => zx h
    tauto
  have sep {α : Type} [DecidableEq α] (X Y Z : Finset α) :
      Disjoint (Y ∪ Z) ((X \ Y) \ Z) := by
    rw [Finset.disjoint_left]
    intro x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h := tj.join ti (sep _ _ _) (sep _ _ _)
  rw [restore f (l.trans Finset.sdiff_subset),
    restore (Finset.subset_univ J) (Finset.subset_univ I)] at h
  exact h

theorem assemble (reduction : ∃ b, ReduceAt b) (reserve : Reserve) (sampling : Sampling) :
    type_of% @OMA.S_arxiv_2310_15909.main := by
  obtain ⟨b, red⟩ := reduction
  obtain ⟨B, sample⟩ := sampling b
  obtain ⟨a, ba, c, hc, s, prepare⟩ := reserve B
  obtain ⟨d, chooseSets⟩ := sample a ba
  refine ⟨max s d, c, ?_⟩
  intro m hm admiss H hu hh
  have hi : high H c := hh
  have h0 : high H 0 := fun i x y ne =>
    (add_le_add_right hc _).trans (hi i x y ne)
  obtain ⟨Z, R, U, D, K, rz, za, rb, kd, kb, ds, am, tower⟩ :=
    chooseSets H (le_of_max_le_right hm) h0
  obtain ⟨F, f, J, jd, ok, fresh, absorb⟩ :=
    prepare H R Z D K (le_of_max_le_left hm) admiss hu hi rz za rb kd kb ds
  have bound : near (theta^2) (pairs Finset.univ \ F) (Finset.univ : Points m) := by
    have small : rho^2 ≤ theta^2 := by norm_num [rho, theta, scale]
    intro x hx
    exact (fresh Finset.univ (Or.inr (by simpa using am)) x hx).trans
      (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))
  have useD : D ⊆ Finset.univ \ J := fun i hi' =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp jd h hi'⟩
  obtain ⟨L, l, I, _, last, ik, pack⟩ :=
    tower.peel hu red _ fresh _ _ ok bound rfl (Finset.subset_univ _) useD
  obtain ⟨T, ht, et⟩ := finish f l (absorb L I last ik) pack
  refine ⟨T, fun i => ht i (Finset.mem_univ _), ?_⟩
  intro x y ne
  have card : ({x, y} : Points m).card = 2 := by simp [ne]
  have mem : ({x, y} : Points m) ∈ pairs Finset.univ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card⟩
  change ∃! i : Hue m, x ∈ T i ∧ y ∈ T i
  simpa only [Finset.mem_univ, true_and, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    using! (et _ card).2 mem


section
variable {ι : Type}

private def sh (d : ℝ) (i : ι) (x : ι → ℝ) :=
  fun j => if j = i then x j + d else x j

private lemma sh_comm (a b : ℝ) (i j : ι) (x : ι → ℝ) :
    sh a i (sh b j x) = sh b j (sh a i x) := by
  funext k
  simp only [sh]
  split_ifs <;> ring

private lemma sh_add (a b : ℝ) (i : ι) (x : ι → ℝ) :
    sh a i (sh b i x) = sh (b+a) i x := by
  funext k
  by_cases h : k = i <;> simp [sh, h, add_assoc]

private def diffC (d : ℝ) (i : ι) (f : (ι → ℝ) → ZMod 2) (x : ι → ℝ) :=
  f (sh d i x) - f x

private def degC (d : ℝ) (C : ι → (ι → ℝ) → ZMod 2) :
    List ι → Finset ι → (ι → ℝ) → ZMod 2
  | [], _, _ => 1
  | i::l, S, x => ∑ j ∈ S, diffC d j (fun y => C i y * degC d C l (S.erase j) y) x

private lemma self_add (a : ZMod 2) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h, zero_mul]

private lemma pairs_cancel (S : Finset ι) (g : ι → ι → ZMod 2)
    (hg : ∀ a b, g a b = g b a) :
    ∑ a ∈ S, ∑ b ∈ S.erase a, g a b = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.erase_insert hi]
    have t : ∀ a ∈ S, (∑ b ∈ (insert i S).erase a, g a b) =
        g i a + ∑ b ∈ S.erase a, g a b := by
      intro a ha
      have ne : a ≠ i := fun h => hi (h ▸ ha)
      rw [Finset.erase_insert_of_ne ne.symm, Finset.sum_insert
        (show i ∉ S.erase a from fun m => hi (Finset.mem_erase.mp m).2), hg a i]
    rw [Finset.sum_congr rfl t, Finset.sum_add_distrib, ih, add_zero, self_add]

private lemma twice_zero (d : ℝ) (C : ι → (ι → ℝ) → ZMod 2)
    (l : List ι) (S : Finset ι) (x : ι → ℝ) :
    ∑ j ∈ S, diffC d j (degC d C l (S.erase j)) x = 0 := by
  cases l with
  | nil => simp [degC, diffC]
  | cons k l =>
    let g := fun i j => diffC d i (diffC d j
      (fun y => C k y * degC d C l ((S.erase i).erase j) y)) x
    have hg (i j) : g i j = g j i := by
      unfold g diffC
      rw [Finset.erase_right_comm, sh_comm d d j i x]
      abel
    convert pairs_cancel S g hg using 1
    apply Finset.sum_congr rfl
    intro a _
    simp only [g, diffC, degC, Finset.sum_sub_distrib]

private def cornerC (d : ℝ) (S : Finset ι) (x y : ι → ℝ) :=
  ∀ j, y j = x j ∨ j ∈ S ∧ y j = x j + d

private lemma corner_lo {d : ℝ} {S : Finset ι} {x y : ι → ℝ} {i : ι}
    (hy : cornerC d (S.erase i) x y) : cornerC d S x y := by
  intro j
  rcases hy j with h|⟨m,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨(Finset.mem_erase.mp m).2,h⟩

private lemma corner_hi {d : ℝ} {S : Finset ι} {x y : ι → ℝ} {i : ι}
    (hi : i ∈ S) (hy : cornerC d (S.erase i) (sh d i x) y) : cornerC d S x y := by
  intro j
  by_cases e : j = i
  · subst j
    exact Or.inr ⟨hi, by simpa [sh] using hy i⟩
  · simpa only [sh, if_neg e] using corner_lo hy j

private lemma flat_zero (d : ℝ) (C : ι → (ι → ℝ) → ZMod 2) (l : List ι)
    (S : Finset ι) (x : ι → ℝ) (i : ι) (hi : i ∈ l) (r : ZMod 2)
    (h : ∀ y, cornerC d S x y → C i y = r) : degC d C l S x = 0 := by
  induction l generalizing x S with
  | nil => simp at hi
  | cons k l ih =>
    rw [degC]
    rcases List.mem_cons.mp hi with e|m
    · subst k
      rw [← mul_zero r, ← twice_zero d C l S x, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have e1 := h x (fun _ => Or.inl rfl)
      have e2 := h (sh d j x) (corner_hi hj (fun _ => Or.inl rfl))
      simp only [diffC, e1, e2, mul_sub]
    · apply Finset.sum_eq_zero
      intro j hj
      have e1 := ih (S.erase j) x m (fun y hy => h y (corner_lo hy))
      have e2 := ih (S.erase j) (sh d j x) m (fun y hy => h y (corner_hi hj hy))
      simp only [diffC, e1, e2, mul_zero, sub_self]

private def boxSum (d : ℝ) (N : ℕ) :
    List ι → ((ι → ℝ) → ZMod 2) → (ι → ℝ) → ZMod 2
  | [], f, x => f x
  | i::l, f, x => ∑ k ∈ Finset.range N, boxSum d N l f (sh (k * d) i x)

private lemma box_lin (d : ℝ) (N : ℕ) (l : List ι) (S : Finset ι)
    (F : ι → (ι → ℝ) → ZMod 2) (x : ι → ℝ) :
    boxSum d N l (fun y => ∑ j ∈ S, F j y) x = ∑ j ∈ S, boxSum d N l (F j) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [boxSum, ih]
    rw [Finset.sum_comm]

private lemma box_eval (d : ℝ) (N : ℕ) (l : List ι) (i : ι) (a : ℝ)
    (f g : (ι → ℝ) → ZMod 2) (x : ι → ℝ)
    (hi : i ∉ l) (hx : x i = a) (h : ∀ y, y i = a → f y = g y) :
    boxSum d N l f x = boxSum d N l g x := by
  induction l generalizing x with
  | nil => exact h x hx
  | cons j l ih =>
    have ne : i ≠ j := fun e => hi (List.mem_cons.mpr (Or.inl e))
    have m : i ∉ l := fun e => hi (List.mem_cons.mpr (Or.inr e))
    simp only [boxSum]
    apply Finset.sum_congr rfl
    intro k _
    apply ih <;> simp [m, sh, ne, hx]

private lemma box_dif (d : ℝ) (N : ℕ) (l : List ι) (f : (ι → ℝ) → ZMod 2)
    (i : ι) (x : ι → ℝ) :
    boxSum d N l (diffC d i f) x = diffC d i (boxSum d N l f) x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [boxSum, diffC, boxSum, boxSum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih, diffC, sh_comm]

private lemma box_tel (d : ℝ) (N : ℕ) (l : List ι) (f : (ι → ℝ) → ZMod 2)
    (i : ι) (x : ι → ℝ) (hi : i ∈ l) :
    boxSum d N l (diffC d i f) x =
      boxSum d N (l.erase i) f (sh (N*d) i x) - boxSum d N (l.erase i) f x := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    by_cases e : i = j
    · subst j
      rw [List.erase_cons_head, boxSum]
      let u := fun k : ℕ => boxSum d N l f (sh (k*d) i x)
      have t : (∑ k ∈ Finset.range N, (u (k+1) - u k)) = u N - u 0 :=
        Finset.sum_range_sub u N
      have z : u 0 = boxSum d N l f x := by
        unfold u
        congr 1
        funext a
        simp [sh]
      rw [z] at t
      refine Eq.trans (Finset.sum_congr rfl ?_) t
      intro k _
      rw [box_dif, diffC, sh_add]
      simp only [u, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    · rw [List.erase_cons_tail (by simpa using Ne.symm e), boxSum, boxSum, boxSum,
          ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih _ ((List.mem_cons.mp hi).resolve_left e), sh_comm]

private lemma box_zero (d : ℝ) (N : ℕ) (l : List ι) (x : ι → ℝ) :
    boxSum d N l (fun _ => 0) x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => simp [boxSum, ih]


set_option maxHeartbeats 500000 in
private lemma box_top (d : ℝ) (N : ℕ) (hd : N*d = 1)
    (C : ι → (ι → ℝ) → ZMod 2)
    (lo : ∀ i y, y i = 0 → C i y = 0)
    (up : ∀ i y, y i = 1 → C i y = 1)
    (l : List ι) (nd : l.Nodup) (x : ι → ℝ) (hx : ∀ i ∈ l, x i = 0) :
    boxSum d N l (degC d C l l.toFinset) x = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨ni,nl⟩ := List.nodup_cons.mp nd
    let L := i :: l
    let S := L.toFinset
    let F := fun j y => C i y * degC d C l (S.erase j) y
    change boxSum d N L (fun y => ∑ j ∈ S, diffC d j (F j) y) x = 1
    rw [box_lin d N L S (fun j => diffC d j (F j))]
    have mi : i ∈ S := by simp [S,L]
    have ni' : i ∉ l.toFinset := by simpa using ni
    rw [Finset.sum_eq_single_of_mem i mi]
    · rw [box_tel _ _ _ _ _ _ (List.mem_cons_self ..), hd]
      have el : L.erase i = l := by simp [L]
      have es : S.erase i = l.toFinset := by simp [S,L,ni']
      have xi := hx i (by simp)
      have u : (sh 1 i x) i = 1 := by simp [sh,xi]
      rw [el, box_eval d N l i 1 (F i) (degC d C l l.toFinset) _ ni u
        (by intro y hy; simp [F, up i y hy, es]),
        box_eval d N l i 0 (F i) (fun _ => 0) _ ni xi
          (by intro y hy; simp [F, lo i y hy]), box_zero, sub_zero]
      apply ih nl
      intro j hj
      have ne : j ≠ i := fun e => ni (e ▸ hj)
      simp [sh, ne, hx j (List.mem_cons_of_mem _ hj)]
    · intro j hj ne
      have mem : j ∈ L := List.mem_toFinset.mp hj
      have m : j ∈ l := (List.mem_cons.mp mem).resolve_left ne
      have nj : j ∉ L.erase j := by
        have hh : L.Nodup := List.nodup_cons.mpr ⟨ni,nl⟩
        exact hh.not_mem_erase
      have flat (r : ℝ) (s : ZMod 2) (hs : ∀ y, y j = r → C j y = s)
          (z : ι → ℝ) (hz : z j = r) : boxSum d N (L.erase j) (F j) z = 0 := by
        rw [box_eval d N (L.erase j) j r (F j) (fun _ => 0) z nj hz, box_zero]
        intro y hy
        have t : degC d C l (S.erase j) y = 0 := by
          apply flat_zero _ _ _ _ _ _ m s
          intro w hw
          apply hs
          rcases hw j with e | ⟨p,_⟩
          · exact e.trans hy
          · simp at p
        simp [F,t]
      rw [box_tel _ _ _ _ _ _ mem, hd, flat 1 1 (up j) _ (by simp [sh, hx j mem]),
        flat 0 0 (lo j) _ (hx j mem), sub_self]

private lemma box_witness {d : ℝ} {N : ℕ} (hd : N*d = 1) (pd : 0 < d) (ud : d ≤ 1)
    (l : List ι) (nd : l.Nodup) (f : (ι → ℝ) → ZMod 2) (x : ι → ℝ)
    (hx : ∀ i ∈ l, x i = 0) (bx : ∀ i, 0 ≤ x i ∧ x i+d ≤ 1)
    (h : boxSum d N l f x ≠ 0) :
    ∃ y, (∀ i, 0 ≤ y i ∧ y i+d ≤ 1) ∧ f y ≠ 0 := by
  induction l generalizing x with
  | nil => exact ⟨x,bx,h⟩
  | cons i l ih =>
    obtain ⟨ni,nl⟩ := List.nodup_cons.mp nd
    rw [boxSum] at h
    obtain ⟨k,hk,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ih nl (sh (k*d) i x) ?_ ?_ e
    · intro j hj
      have ne : j ≠ i := fun q => ni (q ▸ hj)
      simp [sh,ne,hx j (List.mem_cons_of_mem _ hj)]
    · intro j
      by_cases t : j = i
      · subst j
        simp only [sh, if_true, hx i (List.mem_cons_self ..), zero_add]
        have kb : (k:ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_right kb pd.le]⟩
      · simpa only [sh, if_neg t] using bx j

variable [Fintype ι]

private def inBox (x : ι → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

private lemma corner_bound {d : ℝ} {x y : ι → ℝ} (dp : 0 < d)
    (hx : ∀ i, 0 ≤ x i ∧ x i+d ≤ 1) (hy : cornerC d Finset.univ x y) :
    inBox y ∧ dist x y ≤ d := by
  constructor
  · intro i
    rcases hy i with e | ⟨_,e⟩ <;> constructor <;> linarith [(hx i).1, (hx i).2]
  · rw [dist_pi_le_iff dp.le]
    intro i
    rw [Real.dist_eq, abs_le]
    rcases hy i with e | ⟨_,e⟩ <;> constructor <;> linarith

set_option maxHeartbeats 500000 in
private lemma near_point (F : (ι → ℝ) → ι → ℝ) (hF : Continuous F)
    (bF : ∀ x, inBox x → inBox (F x)) (ε : ℝ) (ep : 0 < ε) :
    ∃ x, inBox x ∧ dist x (F x) ≤ ε := by
  let A : Set (ι → ℝ) := Set.Icc 0 1
  have cmp : IsCompact A := isCompact_Icc
  have ma (x : ι → ℝ) : x ∈ A ↔ inBox x := by
    change ((∀ i, (0:ℝ) ≤ x i) ∧ (∀ i, x i ≤ 1)) ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1)
    exact forall_and.symm
  obtain ⟨δ,hδ,k⟩ := Metric.uniformContinuousOn_iff.mp
    (cmp.uniformContinuousOn_of_continuous hF.continuousOn) (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (max (1/δ) (2/ε)))
  obtain ⟨n1,k'⟩ := max_lt_iff.mp hN
  obtain ⟨n2,n3⟩ := max_lt_iff.mp k'
  let d : ℝ := 1/N
  have np : 0 < (N:ℝ) := by linarith
  have nd : N*d = 1 := by unfold d; field_simp
  have dp : 0 < d := by unfold d; positivity
  have du : d ≤ 1 := (div_le_iff₀ np).2 (by linarith)
  have dd : d < δ := (div_lt_iff₀ np).2 (by linarith [(div_lt_iff₀ hδ).mp n2])
  have de : d < ε/2 := (div_lt_iff₀ np).2 (by linarith [(div_lt_iff₀ ep).mp n3])
  let C := fun i (x : ι → ℝ) =>
    if x i = 1 ∨ (x i ≠ 0 ∧ F x i < x i) then (1 : ZMod 2) else 0
  have top := box_top d N nd C (by intro i y hy; simp [C,hy])
    (by intro i y hy; simp [C,hy]) Finset.univ.toList (Finset.nodup_toList _) 0
    (by simp)
  let L := (Finset.univ : Finset ι).toList
  have nz : boxSum d N L (degC d C L L.toFinset) 0 ≠ 0 := by
    exact ne_of_eq_of_ne top one_ne_zero
  obtain ⟨x,bx,hx⟩ := box_witness nd dp du L (Finset.nodup_toList _) _ 0
    (by simp) (by simp [du]) nz
  unfold L at hx
  rw [Finset.toList_toFinset] at hx
  have ix : inBox x := fun i => ⟨(bx i).1, by linarith [(bx i).2]⟩
  refine ⟨x,ix,(dist_pi_le_iff ep.le).2 ?_⟩
  intro i
  have both (r : ZMod 2) : ∃ y, cornerC d Finset.univ x y ∧ C i y ≠ r := by
    by_contra! hc
    exact hx (flat_zero d C _ _ _ i (by simp) r hc)
  have est (y) (hy : cornerC d Finset.univ x y) :
      inBox y ∧ |x i-y i| ≤ d ∧ |F x i-F y i| ≤ ε/2 := by
    obtain ⟨iy,p⟩ := corner_bound dp bx hy
    have f := @k x ((ma x).2 ix) y ((ma y).2 iy) (p.trans_lt dd)
    simp only [dist_pi_le_iff dp.le] at p
    exact ⟨iy,by simpa only [Real.dist_eq] using p i,
      by simpa only [Real.dist_eq] using (dist_pi_le_iff (by positivity : 0 ≤ ε/2)).mp f.le i⟩
  rw [Real.dist_eq, abs_le]
  constructor
  · obtain ⟨y,hy,cy⟩ := both 0
    obtain ⟨iy,p,q⟩ := est y hy
    have s : F y i ≤ y i := by
      by_contra! t
      have ne : y i ≠ 1 := by linarith [(bF y iy i).2]
      simp [C,ne,t.not_gt] at cy
    linarith [(abs_le.mp p).1,(abs_le.mp q).2]
  · obtain ⟨y,hy,cy⟩ := both 1
    obtain ⟨iy,p,q⟩ := est y hy
    have s : y i ≤ F y i := by
      by_contra! t
      have ne : y i ≠ 0 := by linarith [(bF y iy i).1]
      simp [C,ne,t] at cy
    linarith [(abs_le.mp p).2,(abs_le.mp q).1]

private lemma box_fixed (F : (ι → ℝ) → ι → ℝ) (hF : Continuous F)
    (bF : ∀ x, inBox x → inBox (F x)) : ∃ x, inBox x ∧ F x = x := by
  have c : IsCompact (Set.Icc (0 : ι → ℝ) 1) := isCompact_Icc
  have ma (x : ι → ℝ) : x ∈ Set.Icc (0 : ι → ℝ) 1 ↔ inBox x := by
    change ((∀ i, (0:ℝ) ≤ x i) ∧ (∀ i, x i ≤ 1)) ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1)
    exact forall_and.symm
  obtain ⟨x,hx,m⟩ := c.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_id.dist hF).continuousOn
  refine ⟨x, (ma x).1 hx, ?_⟩
  by_contra e
  have dp := dist_pos.mpr (Ne.symm e)
  obtain ⟨y,hy,dy⟩ := near_point F hF bF (dist x (F x) / 2) (by positivity)
  have h : dist x (F x) ≤ dist y (F y) := m ((ma y).2 hy)
  linarith

end


section
variable {ι κ : Type}

private def gate : List κ → (κ → ℝ) → ℝ
  | [], _ => 1
  | j::l, s => min (s j) (gate l s)

private lemma gate_pos (l : List κ) (s : κ → ℝ) (h : ∀ j, 0 < s j) :
    0 < gate l s := by
  induction l with
  | nil => exact zero_lt_one
  | cons j l ih => exact lt_min (h j) ih

private lemma gate_nn (l : List κ) (s : κ → ℝ) (h : 0 ≤ gate l s) :
    ∀ j ∈ l, 0 ≤ s j := by
  induction l with
  | nil => simp
  | cons j l ih =>
    intro i hi
    rw [gate] at h
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (le_min_iff.mp h).1
    · exact ih (le_min_iff.mp h).2 _ hi

private lemma gate_cont (l : List κ) : Continuous (gate l) := by
  induction l with
  | nil => exact continuous_const
  | cons j l ih => exact (continuous_apply j).min ih

private def trunc (r : ℝ) := max 0 (min 32 r)

set_option maxHeartbeats 600000 in
private lemma balanced [Fintype ι] [Fintype κ]
    (F : (ι → ℝ) → ℝ → ι → ℝ) (S : (ι → ℝ) → ℝ → κ → ℝ)
    (fc : Continuous (fun z : (ι → ℝ) × ℝ => F z.1 z.2))
    (sc : Continuous (fun z : (ι → ℝ) × ℝ => S z.1 z.2))
    (init : ∀ g j, 0 < S g 0 j) :
    ∃ (g : ι → ℝ) (r : ℝ), (∀ i, 0 ≤ g i ∧ g i ≤ 32) ∧ 0 ≤ r ∧ r ≤ 1 ∧
      (∀ i, g i = trunc (F g r i)) ∧ (∀ j, 0 ≤ S g r j) ∧
      ((∀ j, 0 < S g r j) → r = 1) := by
  let G := fun (y : Option ι → ℝ) (i : ι) => 32 * y (some i)
  let L : List κ := Finset.univ.toList
  let z := fun y : Option ι → ℝ => (G y,y none)
  let T := fun y : Option ι → ℝ => gate L (S (G y) (y none))
  let M := fun (y : Option ι → ℝ) (i : Option ι) => match i with
    | none => max 0 (min 1 (y none + T y))
    | some j => trunc (F (G y) (y none) j) / 32
  have zc : Continuous z := by unfold z G; fun_prop
  have tc : Continuous T := (gate_cont L).comp (sc.comp zc)
  have mc : Continuous M := by
    apply continuous_pi
    intro i
    cases i with
    | none => exact continuous_const.max (continuous_const.min ((continuous_apply none).add tc))
    | some i =>
      have e : Continuous (fun y => F (G y) (y none) i) :=
        (continuous_apply i).comp (fc.comp zc)
      exact (continuous_const.max (continuous_const.min e)).div_const _
  have mb (y) (_ : inBox y) : inBox (M y) := by
    intro i
    cases i with
    | none =>
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    | some j =>
      change 0 ≤ trunc _ / 32 ∧ trunc _ / 32 ≤ 1
      unfold trunc
      exact ⟨div_nonneg (le_max_left _ _) (by norm_num),
        (div_le_iff₀ (by norm_num : (0:ℝ) < 32)).2
          (by rw [one_mul]; exact max_le (by norm_num) (min_le_left _ _))⟩
  obtain ⟨y,yb,eq⟩ := box_fixed M mc mb
  have lo := (yb none).1
  have up := (yb none).2
  have a : max 0 (min 1 (y none + T y)) = y none := congrFun eq none
  have top (h : 0 < T y) : y none = 1 := by
    by_contra e
    have w : y none < min 1 (y none + T y) := lt_min (lt_of_le_of_ne up e) (by linarith)
    exact (w.trans_le (le_max_right _ _)).ne a.symm
  have pos : 0 < y none := by
    by_contra! e
    have u := le_antisymm e lo
    have v : 0 < T y := by
      unfold T
      rw [u]
      exact gate_pos L _ (init (G y))
    linarith [top v]
  have non : 0 ≤ T y := by
    by_contra! e
    have w : max 0 (min 1 (y none + T y)) < y none :=
      max_lt pos ((min_le_right _ _).trans_lt (by linarith))
    exact w.ne a
  refine ⟨G y,y none,?_,lo,up,?_,?_, fun h => top (gate_pos L _ h)⟩
  · intro i
    unfold G
    constructor <;> linarith [(yb (some i)).1,(yb (some i)).2]
  · intro i
    have e : trunc (F (G y) (y none) i) / 32 = y (some i) := congrFun eq (some i)
    change 32 * y (some i) = trunc (F (G y) (y none) i)
    linarith only [e]
  · intro j
    exact gate_nn L _ non j (by simp [L])

end


section
variable {α : Type} [Fintype α] [Nonempty α]

private def av (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

private lemma av_mono {f g : α → ℝ} (e : ∀ a, f a ≤ g a) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => e i) (by positivity)

private lemma av_const (r : ℝ) : av (fun _ : α => r) = r := by
  have hp : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp only [av, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hp

private lemma av_nn {f : α → ℝ} (e : ∀ a, 0 ≤ f a) : 0 ≤ av f :=
  (av_const (α := α) 0).symm.le.trans (av_mono e)

private lemma av_le {f : α → ℝ} {r : ℝ} (e : ∀ a, f a ≤ r) : av f ≤ r :=
  (av_mono e).trans (av_const (α := α) r).le

private lemma av_eq {f g : α → ℝ} (e : ∀ a, f a = g a) : av f = av g :=
  congrArg av (funext e)

private lemma av_add (f g : α → ℝ) : av (fun a => f a + g a) = av f + av g := by
  simp only [av, Finset.sum_add_distrib, add_div]

private lemma av_sub (f g : α → ℝ) : av (fun a => f a - g a) = av f - av g := by
  simp only [av, Finset.sum_sub_distrib, sub_div]

private lemma av_mul (c : ℝ) (f : α → ℝ) : av (fun a => c * f a) = c * av f := by
  simp only [av, ← Finset.mul_sum, mul_div_assoc]

private lemma av_mul' (f : α → ℝ) (c : ℝ) : av (fun a => f a * c) = av f * c := by
  simp only [av, ← Finset.sum_mul, div_mul_eq_mul_div]

private lemma av_div (f : α → ℝ) (c : ℝ) : av (fun a => f a / c) = av f / c := by
  simp only [div_eq_mul_inv, av_mul']

private lemma av_swap (f : α → α → ℝ) :
    av (fun a => av (fun b => f a b)) = av (fun b => av (fun a => f a b)) := by
  simp only [av, ← Finset.sum_div]
  rw [Finset.sum_comm]

private def cy (F : α → α → α → ℝ) : Prop := ∀ a b c, F a b c = F b c a
private def sy (F : α → α → α → ℝ) : Prop :=
  cy F ∧ ∀ a b c, F a b c = F b a c

private lemma sy.last {F : α → α → α → ℝ} (s : sy F) (a b c : α) :
    F a b c = F a c b := (s.1 a b c).trans ((s.2 b c a).trans ((s.1 c b a).trans (s.1 b a c)))

private def tot (F : α → α → α → ℝ) := av fun a => av fun b => av fun c => F a b c

private lemma tot_mono {F H : α → α → α → ℝ} (e : ∀ a b c, F a b c ≤ H a b c) :
    tot F ≤ tot H := av_mono fun a => av_mono fun b => av_mono (e a b)

private lemma tot_rot (F : α → α → α → ℝ) :
    tot (fun a b c => F b c a) = tot F := by
  unfold tot
  rw [av_swap (fun a b => av fun c => F b c a)]
  exact av_eq fun b => av_swap (fun a c => F b c a)

private lemma tot_sum (F : α → α → α → ℝ) :
    tot (fun a b c => F a b c + F b c a + F c a b) = 3 * tot F := by
  have r := tot_rot (fun a b c => F b c a)
  have t := tot_rot F
  unfold tot at *
  simp only [av_add]
  rw [r,t]
  ring

private lemma tot_add (F H : α → α → α → ℝ) :
    tot (fun a b c => F a b c + H a b c) = tot F + tot H := by
  simp only [tot, av_add]

private lemma tot_sub (F H : α → α → α → ℝ) :
    tot (fun a b c => F a b c - H a b c) = tot F - tot H := by
  simp only [tot, av_sub]

private def reci (x : ℝ) := 1 / (1+x)
private def ratio (x : ℝ) := x * reci x

private lemma reci_spec {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ reci x ∧ reci x ≤ 1 ∧ (1+x)*reci x = 1 := by
  unfold reci
  have h : 0 < 1+x := by linarith
  exact ⟨by positivity, (div_le_iff₀ h).2 (by linarith), by field_simp⟩

private lemma ratio_spec {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ratio x ∧ ratio x ≤ (4*x+1)/9 ∧ ratio x ≤ 0.434 + (x-0.5)^2/2 := by
  have t : ratio x ≤ (4*x+1)/9 := by
    unfold ratio reci
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0:ℝ) < 1+x)]
    nlinarith [sq_nonneg (x-1/2)]
  exact ⟨mul_nonneg hx (reci_spec hx).1, t, by nlinarith [sq_nonneg (x-0.5-4/9)]⟩

private lemma amgm_aux {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ ((a+b+c)/3)^3 := by
  have e : 27*(((a+b+c)/3)^3 - a*b*c) =
      (c-(a+b)/2)^2*(4*(a+b)+c) + 27*c*(a-b)^2/4 := by ring
  have np : 0 ≤ (c-(a+b)/2)^2*(4*(a+b)+c) + 27*c*(a-b)^2/4 := by positivity
  linarith

set_option maxHeartbeats 600000 in
private lemma tangent_aux {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ux : x ≤ 1) (uy : y ≤ 1) (uz : z ≤ 1) :
    (18 - 8*(x+y+z))/81 ≤ reci x * reci y * reci z -
      (reci x * reci y + reci y * reci z + reci z * reci x)/6 := by
  let m := (x+y+z)/3
  have hm : 0 ≤ m := by unfold m; positivity
  have e : (1-m)/2 - ((6-8*m)/27)*(1+m)^3 =
      (2*m-1)^2 * (4*m^2+13*m+15)/54 := by ring
  have he : ((6-8*m)/27)*(1+m)^3 ≤ (1-m)/2 := by
    linarith [show 0 ≤ (2*m-1)^2 * (4*m^2+13*m+15)/54 by positivity]
  have a := amgm_aux (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ 1+y)
    (by linarith : 0 ≤ 1+z)
  rw [show (1+x+(1+y)+(1+z))/3 = 1+m by unfold m; ring] at a
  have b : (6-8*m)/27 * ((1+x)*(1+y)*(1+z)) ≤ (1-m)/2 := by
    rcases le_total 0 ((6-8*m)/27) with hp|hn
    · exact (mul_le_mul_of_nonneg_left a hp).trans he
    · exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (by unfold m; linarith)
  unfold m at b
  unfold reci
  have px : 0 < 1+x := by linarith
  have py : 0 < 1+y := by linarith
  have pz : 0 < 1+z := by linarith
  field_simp
  linarith only [b]


private def linLoss (B P p x y : ℝ) :=
  (B * (p / 1.5001) - P / 6) * (reci x * reci y)

set_option maxHeartbeats 800000 in
private lemma lower_aux {x y z p q r B P : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ux : x ≤ 1) (uy : y ≤ 1) (uz : z ≤ 1)
    (hb : 0 ≤ B) (ub : B ≤ 1) (hp : 0 ≤ P)
    (eq : P ≤ B * (2*x*y*z + (1+z)*p/1.5001 + (1+x)*q/1.5001 +
      (1+y)*r/1.5001 + 0.00001)) :
    P*(18-8*(x+y+z))/81 ≤ (2*(ratio x * ratio y)*(B * ratio z) + 0.00001) +
      (linLoss B P p x y + linLoss B P q y z + linLoss B P r z x) := by
  obtain ⟨ax,bx,cx⟩ := reci_spec hx
  obtain ⟨ay',by',cy'⟩ := reci_spec hy
  obtain ⟨az,bz,cz⟩ := reci_spec hz
  have hw : 0 ≤ reci x * reci y * reci z := by positivity
  have hw' : B * (reci x * reci y * reci z) ≤ 1 :=
    mul_le_one₀ ub hw (mul_le_one₀ (mul_le_one₀ bx ay' by') az bz)
  have d := mul_le_mul_of_nonneg_right eq hw
  have e := mul_le_mul_of_nonneg_left (tangent_aux hx hy hz ux uy uz) hp
  unfold linLoss ratio
  linear_combination e + d + (B*q*reci y*reci z/1.5001)*cx +
    (B*r*reci z*reci x/1.5001)*cy' + (B*p*reci x*reci y/1.5001)*cz + 0.00001*hw'

private def line (P : α → α → α → ℝ) (a b : α) := av fun c => P a b c
private def row (p : α → α → ℝ) (a : α) := av fun b => p a b

private lemma loss_nonpos {B P : α → α → α → ℝ} {x : α → ℝ}
    (bp : ∀ a b, line B a b ≤ 0.250001) (pn : ∀ a b c, 0 ≤ P a b c)
    (xn : ∀ a, 0 ≤ x a) :
    tot (fun a b c => linLoss (B a b c) (P a b c) (line P a b) (x a) (x b)) ≤ 0 := by
  apply av_le
  intro a
  apply av_le
  intro b
  unfold linLoss
  rw [av_mul', av_sub, av_mul', av_div]
  have z : 0 ≤ line P a b := av_nn (pn a b)
  apply mul_nonpos_of_nonpos_of_nonneg _ (mul_nonneg (reci_spec (xn a)).1 (reci_spec (xn b)).1)
  change line B a b * (line P a b / 1.5001) - line P a b / 6 ≤ 0
  rw [sub_nonpos, ← mul_div_assoc, div_le_div_iff₀ (by norm_num : (0:ℝ) < 1.5001)
    (by norm_num : (0:ℝ) < 6)]
  linarith only [mul_le_mul_of_nonneg_right (bp a b) z,z]

private def varHalf (x : α → ℝ) := av fun a => (x a - 0.5)^2

private lemma upper_bound {B : α → α → α → ℝ} {x : α → ℝ}
    (bp : ∀ a b, line B a b ≤ 0.250001) (bn : ∀ a b c, 0 ≤ B a b c)
    (bu : ∀ a b c, B a b c ≤ 1)
    (xn : ∀ a, 0 ≤ x a) (xm : av x = 0.5001) :
    tot (fun a b c => 2 * (ratio (x a) * ratio (x b)) * (B a b c * ratio (x c)) +
      0.00001) ≤ 2 * 0.334^2 * (0.109 + varHalf x / 2) + 0.00001 := by
  have v : 0 ≤ varHalf x := av_nn fun a => sq_nonneg _
  let u := fun a => ratio (x a)
  have un (a) : 0 ≤ u a := (ratio_spec (xn a)).1
  have ua : av u ≤ 0.334 := by
    have t := av_mono (f := u) (g := fun a => (4*x a+1)/9) fun a => (ratio_spec (xn a)).2.1
    rw [av_div, av_add, av_mul, av_const, xm] at t
    linarith
  have us : av u ^2 ≤ (0.334 : ℝ)^2 := by nlinarith [av_nn un]
  have l (a b : α) : av (fun c => B a b c * u c) ≤ 0.109 + varHalf x / 2 := by
    calc
      _ ≤ av (fun c => B a b c * 0.434 + (x c - 0.5)^2/2) := by
        apply av_mono
        intro c
        have h : u c ≤ 0.434 + (x c-0.5)^2/2 := (ratio_spec (xn c)).2.2
        linarith [mul_le_mul_of_nonneg_left h (bn a b c),
          mul_le_mul_of_nonneg_right (bu a b c) (sq_nonneg (x c-0.5))]
      _ ≤ _ := by
        rw [av_add, av_mul', av_div]
        change line B a b * 0.434 + varHalf x / 2 ≤ _
        linarith [bp a b]
  calc
    _ ≤ av (fun a => av (fun b =>
          2 * (u a * u b) * (0.109 + varHalf x / 2) + 0.00001)) := by
      apply av_mono
      intro a
      apply av_mono
      intro b
      rw [av_add, av_mul, av_const]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (l a b)
        (mul_nonneg (by norm_num) (mul_nonneg (un a) (un b)))) _
    _ ≤ _ := by
      simp only [av_add, av_mul, av_mul', av_const]
      linarith [mul_le_mul_of_nonneg_right us (show 0 ≤ 0.109 + varHalf x / 2 by positivity)]

private lemma lower_value {P : α → α → α → ℝ} {x : α → ℝ}
    (sp : cy P) (rt : ∀ a, row (line P) a = 1.5001 * (1-x a)/2)
    (xm : av x = 0.5001) :
    tot (fun a b c => P a b c * (18-8*(x a+x b+x c))/81) =
      (1.5001/2) * (6 * (1-0.5001) - 12*(0.5001-0.5) + 24 * varHalf x) / 81 := by
  let D := fun a b c => P a b c * ((6-8*x a)/81)
  have h : tot (fun a b c => P a b c * (18-8*(x a+x b+x c))/81) =
      tot (fun a b c => D a b c + D b c a + D c a b) := by
    apply congrArg tot
    funext a b c
    unfold D
    rw [← sp b c a, ← sp a b c]
    ring
  have e : tot D = av (fun a => (1.5001/2) * (2*(1-x a) - 4*(x a-0.5) +
      8 * (x a-0.5)^2) / 81) := by
    apply av_eq
    intro a
    unfold D
    simp only [av_mul']
    change row (line P) a * _ = _
    rw [rt]
    ring
  rw [h, tot_sum, e]
  unfold varHalf
  simp only [av_div, av_mul, av_add, av_sub, av_const, xm]
  ring

set_option maxHeartbeats 800000 in
private lemma boundary_aux {B P : α → α → α → ℝ} {x : α → ℝ}
    (sb : cy B) (sp : cy P)
    (bp : ∀ a b, line B a b ≤ 0.250001) (bn : ∀ a b c, 0 ≤ B a b c)
    (bu : ∀ a b c, B a b c ≤ 1) (pn : ∀ a b c, 0 ≤ P a b c)
    (xn : ∀ a, 0 ≤ x a) (xu : ∀ a, x a ≤ 1) (xm : av x = 0.5001)
    (rt : ∀ a, row (line P) a = 1.5001 * (1-x a)/2)
    (eq : ∀ a b c, P a b c ≤ B a b c * (2*x a*x b*x c +
      (1+x c)*line P a b/1.5001 + (1+x a)*line P b c/1.5001 +
      (1+x b)*line P c a/1.5001 + 0.00001)) : False := by
  let D := fun a b c => linLoss (B a b c) (P a b c) (line P a b) (x a) (x b)
  have h : tot (fun a b c => P a b c * (18-8*(x a+x b+x c))/81) ≤
      tot (fun a b c => (2*(ratio (x a) * ratio (x b))*(B a b c * ratio (x c)) +
        0.00001) + (D a b c + D b c a + D c a b)) := by
    apply tot_mono
    intro a b c
    unfold D
    rw [← sp b c a, ← sp a b c, ← sb b c a, ← sb a b c]
    exact lower_aux (xn a) (xn b) (xn c) (xu a) (xu b) (xu c)
      (bn a b c) (bu a b c) (pn a b c) (eq a b c)
  rw [lower_value sp rt xm, tot_add, tot_sum] at h
  have np : tot D ≤ 0 := loss_nonpos bp pn xn
  have v : 0 ≤ varHalf x := av_nn fun a => sq_nonneg _
  linarith only [v, np, h, upper_bound bp bn bu xn xm]


private def correction (d : α → α → ℝ) (a b c : α) :=
  d a b + d b c + d c a - row d a - row d b - row d c + av (row d)

private def coef (h y : ℝ) := (1+y)/(1+h)

private def formula (h : ℝ) (x : α → ℝ) (p d : α → α → ℝ) (a b c : α) :=
  x a*x b*x c/h + coef h (x c)*p a b + coef h (x a)*p b c +
    coef h (x b)*p c a + correction d a b c

private lemma formula_sy {p d : α → α → ℝ} (h : ℝ) (x : α → ℝ)
    (ps : ∀ a b, p a b = p b a) (ds : ∀ a b, d a b = d b a) :
    sy (formula h x p d) := by
  constructor
  · intro a b c
    unfold formula correction
    ring
  · intro a b c
    unfold formula correction
    rw [ps b a,ps c a,ps c b,ds b a,ds c a,ds c b]
    ring

private lemma correction_line {d : α → α → ℝ} (ds : ∀ a b, d a b = d b a)
    (a b : α) : line (correction d) a b = d a b := by
  unfold line correction
  simp only [av_add, av_sub, av_const]
  rw [av_eq (fun c => ds c a)]
  unfold row
  ring

private lemma correction_bound {d : α → α → ℝ}
    (bd : ∀ a b, 0 ≤ d a b ∧ d a b ≤ 1/10^18) (a b c : α) :
    -(1/10^17) ≤ correction d a b c ∧ correction d a b c ≤ 1/10^17 := by
  have l (i) : 0 ≤ row d i := av_nn fun j => (bd i j).1
  have u (i) : row d i ≤ 1/10^18 := av_le fun j => (bd i j).2
  have l' := av_nn l
  have u' := av_le u
  unfold correction
  constructor <;> linarith [l a,l b,l c,u a,u b,u c,(bd a b).1,(bd b c).1,(bd c a).1,
    (bd a b).2,(bd b c).2,(bd c a).2]

private lemma coef_bound {h y : ℝ} (hl : 0.5001 ≤ h) (yl : 0 ≤ y) (yu : y ≤ 1) :
    0 ≤ coef h y ∧ coef h y ≤ 2/(1+h) ∧ coef h y ≤ 4/3 := by
  have hp : 0 < 1+h := by linarith
  unfold coef
  exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) hp.le,
    (div_le_iff₀ hp).2 (by linarith)⟩

private lemma product_bound {h u v w : ℝ} (hl : 0.5001 ≤ h) (hu : h ≤ 1)
    (a : 0.00001 ≤ u) (b : 0.00001 ≤ v) (c : 0.00001 ≤ w)
    (e : u ≤ 1) (f : v ≤ 1) (g : w ≤ 1) :
    1/10^17 ≤ u*v*w/h ∧ u*v*w/h ≤ 2*u*v*w ∧ u*v*w/h ≤ 2 := by
  have hp : 0 < h := by linarith
  have up : 0 ≤ u := by linarith
  have vp : 0 ≤ v := by linarith
  have wp : 0 ≤ w := by linarith
  have lo : (0.00001:ℝ)*0.00001*0.00001 ≤ u*v*w :=
    mul_le_mul (mul_le_mul a b (by norm_num) up) c (by norm_num) (by positivity)
  have hi := mul_le_one₀ (mul_le_one₀ e vp f) wp g
  refine ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 ?_,
    (div_le_iff₀ hp).2 (by linarith)⟩
  linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ u*v*w by positivity)]

private lemma formula_line {h : ℝ} {x : α → ℝ} {p d : α → α → ℝ}
    (hp : 0 < h) (xm : av x = h)
    (ps : ∀ a b, p a b = p b a) (ds : ∀ a b, d a b = d b a)
    (rt : ∀ a, row p a = (1+h)*(1-x a)/2) (a b : α) :
    line (formula h x p d) a b = 1 + p a b + d a b := by
  have sc : av (fun c => coef h (x c)) = 1 := by
    unfold coef
    rw [av_div,av_add,av_const,xm,div_self (by positivity)]
  unfold line formula
  rw [av_add, av_add, av_add, av_add, av_div, av_mul, xm,
    av_mul', sc, av_mul, av_mul, av_eq (fun c => ps c a)]
  change x a*x b*h/h + 1*p a b + coef h (x a)*row p b + coef h (x b)*row p a +
    line (correction d) a b = _
  rw [correction_line ds,rt,rt,mul_div_cancel_right₀ _ hp.ne']
  unfold coef
  have hk : 0 < 1+h := by linarith
  field_simp
  ring



set_option maxHeartbeats 1800000 in
private lemma analytic {B P : α → α → α → ℝ} {d : α → α → ℝ}
    {h : ℝ} {x : α → ℝ}
    (sb : sy B) (sp : sy P)
    (bp : ∀ a b, line B a b ≤ 0.250001) (bn : ∀ a b c, 0 ≤ B a b c)
    (bu : ∀ a b c, B a b c ≤ 1) (pn : ∀ a b c, 0 ≤ P a b c)
    (bd : ∀ a b, 0 ≤ d a b ∧ d a b ≤ 1/10^18)
    (hl : 0.5001 ≤ h) (hu : h ≤ 1)
    (xl : ∀ a, 0.00001 ≤ x a) (xu : ∀ a, x a ≤ 1)
    (xm : av x = h)
    (rt : ∀ a, row (line P) a = (1+h)*(1-x a)/2)
    (loss : ∀ a b c, P a b c ≤ B a b c * trunc (formula h x (line P) d a b c)) :
    (∀ a b c, 0 ≤ formula h x (line P) d a b c ∧ formula h x (line P) d a b c ≤ 32) ∧
      0.5001 < h ∧ ∀ a, 0.00001 < x a := by
  let p := line P
  let s := fun a => coef h (x a)
  have xn (a) : 0 ≤ x a := by linarith [xl a]
  have hp : 0 < h := by linarith
  have hk : 0 < 1+h := by linarith
  have ps (a b) : p a b = p b a := av_eq (sp.2 a b)
  have pp (a b) : 0 ≤ p a b := av_nn (pn a b)
  have sn (a) : 0 ≤ s a := (coef_bound hl (xn a) (xu a)).1
  have su (a) : s a ≤ 2/(1+h) := (coef_bound hl (xn a) (xu a)).2.1
  have st (a) : s a ≤ 4/3 := (coef_bound hl (xn a) (xu a)).2.2
  have prod (a b c) := product_bound hl hu (xl a) (xl b) (xl c) (xu a) (xu b) (xu c)
  have fn (a b c) : 0 ≤ formula h x p d a b c := by
    unfold formula
    linarith only [(prod a b c).1, (correction_bound bd a b c).1,
      mul_nonneg (sn c) (pp a b),mul_nonneg (sn a) (pp b c),mul_nonneg (sn b) (pp c a)]
  have ll (a b c) : P a b c ≤ B a b c * formula h x p d a b c := by
    apply (loss a b c).trans
    apply mul_le_mul_of_nonneg_left _ (bn a b c)
    exact max_le (fn a b c) (min_le_right _ _)
  have fh : 0.5001 < h := by
    by_contra! too
    have he := le_antisymm too hl
    have km : 1+h = (1.5001:ℝ) := by linarith only [he]
    apply boundary_aux sb.1 sp.1 bp bn bu pn xn xu (xm.trans he)
      (by intro i; rw [rt,km])
    intro a b c
    apply (ll a b c).trans
    apply mul_le_mul_of_nonneg_left _ (bn a b c)
    unfold formula coef
    change _ ≤ 2*x a*x b*x c+(1+x c)*p a b/1.5001+(1+x a)*p b c/1.5001+
      (1+x b)*p c a/1.5001+0.00001
    simp only [km, div_mul_eq_mul_div]
    linarith only [(prod a b c).2.1, (correction_bound bd a b c).2]
  let R := fun a b c => B a b c * (2/(1+h)) * p a b
  have ru (a b) : line R a b ≤ 0.250001*(2/(1+h))*p a b := by
    unfold R line
    rw [av_mul', av_mul']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (bp a b) (by positivity)) (pp a b)
  have rl (a b c) : B a b c * (s c * p a b) ≤ R a b c := by
    unfold R
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (su c) (pp a b)) (bn a b c)
  have split (a b c) : P a b c ≤ x a*x b*x c/h + R a b c + s a*p b c +
      R a c b + 0.00001 := by
    apply (ll a b c).trans
    have m (z : ℝ) (hz : 0 ≤ z) : B a b c * z ≤ z :=
      mul_le_of_le_one_left hz (bu a b c)
    have l : B a b c * (s b * p c a) ≤ R a c b := by
      rw [sb.last a b c, ps c a]
      exact rl a c b
    have e : B a b c * correction d a b c ≤ 0.00001 := by
      linarith only [mul_le_mul_of_nonneg_left (correction_bound bd a b c).2 (bn a b c),
        bu a b c]
    unfold formula
    linarith only [l, rl a b c, m _ (mul_nonneg (sn a) (pp b c)), e,
      m _ ((show (0:ℝ) ≤ 1/10^17 by norm_num).trans (prod a b c).1)]
  have tu (a) : row p a ≤ (1+h)/2 := by
    rw [show row p a = _ from rt a]
    nlinarith only [xn a,mul_nonneg hp.le (xn a)]
  have tr (a) : row (line R) a ≤ 0.250001 * (2/(1+h)) * row p a := by
    have z := av_mono (ru a)
    rw [av_mul] at z
    exact z
  have pu (a b) : p a b ≤ 7 := by
    have t : p a b ≤ av (fun c => 2 + R a b c + (2/(1+h)) * p b c +
        (2/(1+h)) * p a c + 0.00001) := by
      apply av_mono
      intro c
      have l : R a c b ≤ (2/(1+h)) * p a c := by
        unfold R
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (by positivity) (bu a c b)) (pp a c)
      linarith only [split a b c,l,(prod a b c).2.2,
        mul_le_mul_of_nonneg_right (su a) (pp b c)]
    simp only [av_add, av_const, av_mul] at t
    change p a b ≤ 2 + line R a b + (2/(1+h)) * row p b + (2/(1+h)) * row p a + 0.00001 at t
    have r : line R a b ≤ 0.34*p a b := by
      apply (ru a b).trans
      apply mul_le_mul_of_nonneg_right _ (pp a b)
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hk).2 (by linarith)
    have tt (i) : 2/(1+h) * row p i ≤ 1 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hk).2 (by linarith only [tu i])
    linarith only [t, r, tt a, tt b]
  constructor
  · intro a b c
    refine ⟨fn a b c,?_⟩
    have uu (i j k) : s i * p j k ≤ 4/3 * 7 :=
      mul_le_mul (st i) (pu j k) (pp j k) (by norm_num)
    change formula h x p d a b c ≤ _
    unfold formula
    linarith only [(prod a b c).2.2, uu c a b,uu a b c,uu b c a,(correction_bound bd a b c).2]
  refine ⟨fh,?_⟩
  intro a
  have u := av_mono fun b => av_mono (split a b)
  simp only [av_add, av_div, av_mul, av_mul', av_const, xm] at u
  rw [av_swap (fun b c => R a c b)] at u
  change row p a ≤ x a*h*h/h + row (line R) a + s a * av (row p) +
    row (line R) a + 0.00001 at u
  have mu : av (row p) = (1+h)*(1-h)/2 := by
    rw [show row p = _ from funext rt]
    simp only [av_div, av_mul, av_sub, av_const, xm]
  have sm : s a * av (row p) = (1+x a)*(1-h)/2 := by
    rw [mu]
    unfold s coef
    field_simp
  have r : row (line R) a ≤ 0.250001*(1-x a) := by
    apply (tr a).trans
    rw [show row p a = _ from rt a]
    apply le_of_eq
    field_simp
  rw [sm, mul_div_cancel_right₀ _ hp.ne', show row p a = _ from rt a] at u
  nlinarith only [u,r,mul_le_mul_of_nonneg_right hu (xn a),hl,xn a]


private def auxPair (W : α → α → α → ℝ) (g : α × α × α → ℝ) (a b : α) :=
  av fun c => W a b c * ((g (a,b,c) + g (b,a,c))/2)

private def rawPair (W : α → α → α → ℝ) (g : α × α × α → ℝ) (r : ℝ) (a b : α) :=
  r * auxPair W g a b

private def height (p : α → α → ℝ) := max 0.5001 (Real.sqrt (1-2*av (row p)))
private def coord (p : α → α → ℝ) (a : α) := 1-2*row p a/(1+height p)
private def slacks (p : α → α → ℝ) : Option α → ℝ
  | none => 1-2*av (row p)-0.5001^2
  | some i => coord p i - 0.00001

private lemma auxPair_sym {W : α → α → α → ℝ} (s : ∀ a b c, W a b c = W b a c)
    (g : α × α × α → ℝ) (a b : α) : auxPair W g a b = auxPair W g b a := by
  apply av_eq
  intro c
  rw [s a b c, add_comm]

private lemma height_props {p : α → α → ℝ} (pp : ∀ a b, 0 ≤ p a b)
    (nn : ∀ j, 0 ≤ slacks p j) :
    0.5001 ≤ height p ∧ height p ≤ 1 ∧ (∀ a, 0.00001 ≤ coord p a) ∧
    (∀ a, coord p a ≤ 1) ∧ av (coord p) = height p ∧
    (∀ a, row p a = (1+height p)*(1-coord p a)/2) ∧
    (0.5001 < height p → (∀ a, 0.00001 < coord p a) → ∀ j, 0 < slacks p j) := by
  have hl : 0.5001 ≤ height p := le_max_left _ _
  have hp : 0 < height p := by linarith
  have kh : 0 < 1+height p := by positivity
  have v := nn none
  change 0 ≤ 1-2*av (row p)-0.5001^2 at v
  have m : 0 ≤ av (row p) := av_nn fun a => av_nn (pp a)
  have he : height p ^2 = 1-2*av (row p) := by
    have r := Real.sq_sqrt (by linarith : 0 ≤ 1-2*av (row p))
    have j := Real.sqrt_nonneg (1-2*av (row p))
    have z : 0.5001 ≤ Real.sqrt (1-2*av (row p)) := by nlinarith
    unfold height
    rw [max_eq_right z,r]
  have rt (a) : row p a = (1+height p)*(1-coord p a)/2 := by
    unfold coord
    field_simp
    <;> ring
  refine ⟨hl,by nlinarith,fun a => sub_nonneg.mp (nn (some a)),?_,?_,rt,?_⟩
  · intro a
    exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (av_nn (pp a))) kh.le)
  · have t := av_eq rt
    rw [av_div, av_mul, av_sub, av_const] at t
    apply mul_left_cancel₀ kh.ne'
    linarith
  · intro h x j
    cases j with
    | none => simp only [slacks]; nlinarith
    | some j => exact sub_pos.mpr (x j)

private lemma auxPair_line {W : α → α → α → ℝ} {g : α × α × α → ℝ}
    (sg : sy (fun a b c => g (a,b,c))) (a b : α) :
    auxPair W g a b = av (fun c => W a b c * g (a,b,c)) := by
  apply av_eq
  intro c
  have t : g (a,b,c) = g (b,a,c) := sg.2 a b c
  rw [t]
  ring

set_option maxHeartbeats 1600000 in
private lemma prep_cont (B E : α → α → α → ℝ) :
    Continuous (fun z : (α × α × α → ℝ) × ℝ =>
      let p := rawPair B z.1 z.2
      fun i : α × α × α => formula (height p) (coord p) p (auxPair E z.1) i.1 i.2.1 i.2.2) ∧
    Continuous (fun z : (α × α × α → ℝ) × ℝ => slacks (rawPair B z.1 z.2)) := by
  let p := fun z : (α × α × α → ℝ) × ℝ => rawPair B z.1 z.2
  let e := fun z : (α × α × α → ℝ) × ℝ => auxPair E z.1
  have pc (a b) : Continuous (fun z => p z a b) := by
    unfold p rawPair auxPair av
    fun_prop
  have ec (a b) : Continuous (fun z => e z a b) := by
    unfold e auxPair av
    fun_prop
  have rc (a) : Continuous (fun z => row (p z) a) := by
    unfold row av
    fun_prop
  have mc : Continuous (fun z => av (row (p z))) := by
    unfold av
    fun_prop
  have hc : Continuous (fun z => height (p z)) := by
    unfold height
    fun_prop
  have hp (z) : 0 < height (p z) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.5001)
    (le_max_left _ _)
  have kh (z) : 0 < 1 + height (p z) := by linarith [hp z]
  have xc (a) : Continuous (fun z => coord (p z) a) := by
    unfold coord
    fun_prop (disch := intros; apply ne_of_gt; apply kh)
  constructor
  · apply continuous_pi
    intro i
    change Continuous (fun z => formula (height (p z)) (coord (p z)) (p z) (e z)
      i.1 i.2.1 i.2.2)
    unfold formula coef correction row av
    fun_prop (disch := intros; apply ne_of_gt; first | apply kh | apply hp)
  · apply continuous_pi
    intro i
    change Continuous (fun z => slacks (p z) i)
    cases i <;> simp only [slacks] <;> fun_prop

set_option maxHeartbeats 1600000 in
private lemma ordered (B E : α → α → α → ℝ)
    (sb : sy B) (se : ∀ a b c, E a b c = E b a c)
    (bn : ∀ a b c, 0 ≤ B a b c) (bu : ∀ a b c, B a b c ≤ 1)
    (en : ∀ a b c, 0 ≤ E a b c)
    (bp : ∀ a b, line B a b ≤ 0.250001) (ep : ∀ a b, line E a b ≤ 2*beta) :
    ∃ f : α → α → α → ℝ, sy f ∧ (∀ a b c, 0 ≤ f a b c ∧ f a b c ≤ 32) ∧
      ∀ a b, av (fun c => (1-B a b c-E a b c)*f a b c) = 1 := by
  let F := fun (g : α × α × α → ℝ) (r : ℝ) (i : α × α × α) =>
    let p := rawPair B g r
    formula (height p) (coord p) p (auxPair E g) i.1 i.2.1 i.2.2
  let S := fun (g : α × α × α → ℝ) (r : ℝ) => slacks (rawPair B g r)
  have init (g j) : 0 < S g 0 j := by
    cases j <;> norm_num [S,slacks,coord,row,rawPair,av]
  obtain ⟨fc,sc⟩ := prep_cont B E
  obtain ⟨g,r,gb,rn,ru,ge,nn,top⟩ := balanced F S fc sc init
  let p := rawPair B g r
  let d := auxPair E g
  let f := fun a b c => g (a,b,c)
  let H := formula (height p) (coord p) p d
  have ps (a b) : p a b = p b a := congrArg (r * ·) (auxPair_sym sb.2 g a b)
  have ds (a b) : d a b = d b a := auxPair_sym se g a b
  have fs : sy H := formula_sy _ _ ps ds
  have fg (a b c) : f a b c = trunc (H a b c) := ge (a,b,c)
  have sf : sy f := by
    constructor
    · intro a b c
      rw [fg,fg b c a,fs.1 a b c]
    · intro a b c
      rw [fg,fg b a c,fs.2 a b c]
  let P := fun a b c => r * (B a b c * f a b c)
  have sp : sy P := by
    constructor
    · intro a b c
      unfold P
      rw [sb.1 a b c,sf.1 a b c]
    · intro a b c
      unfold P
      rw [sb.2 a b c,sf.2 a b c]
  have pn (a b c) : 0 ≤ P a b c :=
    mul_nonneg rn (mul_nonneg (bn a b c) (gb (a,b,c)).1)
  have pe : p = line P := by
    funext a b
    unfold p rawPair line P
    rw [av_mul, auxPair_line (g := g) sf]
  have pp (a b) : 0 ≤ p a b := by rw [pe]; exact av_nn (pn a b)
  have bd (a b) : 0 ≤ d a b ∧ d a b ≤ 1/10^18 := by
    unfold d
    rw [auxPair_line (g := g) sf]
    refine ⟨av_nn fun c => mul_nonneg (en a b c) (gb (a,b,c)).1, ?_⟩
    calc
      _ ≤ av (fun c => E a b c * 32) := av_mono fun c =>
        mul_le_mul_of_nonneg_left (gb (a,b,c)).2 (en a b c)
      _ ≤ _ := by
        rw [av_mul']
        change line E a b * 32 ≤ _
        exact (mul_le_mul_of_nonneg_right (ep a b) (by norm_num : (0:ℝ) ≤ 32)).trans
          (by norm_num [beta])
  obtain ⟨hl,hu,xl,xu,xm,rt,strict⟩ := height_props pp nn
  have ll (a b c) : P a b c ≤ B a b c * trunc (formula (height p) (coord p) p d a b c) := by
    change _ ≤ B a b c * trunc (H a b c)
    rw [← fg a b c]
    exact mul_le_of_le_one_left (mul_nonneg (bn a b c) (gb (a,b,c)).1) ru
  have r' : ∀ a, row (line P) a = (1+height p)*(1-coord p a)/2 := by
    rw [← pe]
    exact rt
  have l' : ∀ a b c, P a b c ≤ B a b c * trunc (formula (height p) (coord p) (line P) d a b c) := by
    rw [← pe]
    exact ll
  obtain ⟨bnd,hgt,xgt⟩ := analytic sb sp bp bn bu pn bd hl hu xl xu xm r' l'
  rw [← pe] at bnd
  have one := top (strict hgt xgt)
  have fe : f = formula (height p) (coord p) p d := by
    funext a b c
    rw [fg]
    exact (max_eq_right ((le_min (by norm_num) (bnd a b c).1) : (0:ℝ) ≤
      min 32 (H a b c))).trans (min_eq_right (bnd a b c).2)
  refine ⟨f,sf,fun a b c => gb (a,b,c),?_⟩
  intro a b
  have h1 : line f a b = 1 + p a b + d a b := by
    rw [fe]
    exact formula_line (by linarith) xm ps ds rt a b
  have h2 : av (fun c => B a b c * f a b c) = p a b := by
    rw [pe]
    unfold line P
    simp only [one, one_mul]
  have h3 : av (fun c => E a b c * f a b c) = d a b := (auxPair_line (g := g) sf a b).symm
  simp only [sub_mul, one_mul, av_sub, h2, h3]
  unfold line at h1
  linarith
end


private def tri {V : Points n} (a b c : ↥V) : Points n := {a.val,b.val,c.val}

private lemma tri_swap {V : Points n} (a b c : ↥V) : tri a b c = tri b a c := by
  unfold tri
  rw [Finset.insert_comm]

private lemma tri_rot {V : Points n} (a b c : ↥V) : tri a b c = tri b c a := by
  unfold tri
  ext i
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma tri_card {V : Points n} (a b c : ↥V) :
    (tri a b c).card = 3 ↔ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  by_cases h : a = b
  · subst b
    have t : ({a.val,c.val} : Points n).card ≤ 2 := by
      by_cases e : a.val = c.val <;> simp [e]
    simp [tri,show ({a.val,c.val} : Points n).card ≠ 3 by omega]
  by_cases k : b = c
  · subst c
    simp [tri,show a.val ≠ b.val from fun e => h (Subtype.ext e)]
  by_cases m : c = a
  · subst c
    rw [tri_rot]
    simp [tri,show b.val ≠ a.val from fun e => h (Subtype.ext e.symm)]
  have ab : a.val ≠ b.val := fun e => h (Subtype.ext e)
  have bc : b.val ≠ c.val := fun e => k (Subtype.ext e)
  have ac : a.val ≠ c.val := fun e => m (Subtype.ext e.symm)
  simp [tri,h,k,m,ab,bc,ac]

private def allowed (h : Set (Points n)) (V : Points n) (G : Graph n) (t : Points n) :=
  t ∈ V.powersetCard 3 ∧ pairs t ⊆ G ∧ t ∈ h

private def blockB (h : Set (Points n)) {V : Points n} (a b c : ↥V) : ℝ :=
  if (tri a b c).card = 3 ∧ tri a b c ∉ h then 1 else 0

private def defect (h : Set (Points n)) (G : Graph n) {V : Points n} (a b c : ↥V) : ℝ :=
  if ({a.val,b.val} : Points n) ∈ G ∧ ¬allowed h V G (tri a b c) then
    1 - blockB h a b c else 0

private lemma av_count {V : Points n} [Nonempty ↥V] (p : Fin n → Prop) [DecidablePred p] :
    av (fun c : ↥V => if p c.val then (1:ℝ) else 0) =
      ((V.filter p).card : ℝ)/V.card := by
  have e : (∑ c : ↥V, if p c.val then (1:ℝ) else 0) =
      ∑ i ∈ V, if p i then (1:ℝ) else 0 := by
    apply Finset.sum_bij (fun c _ => c.val)
    · exact fun c _ => c.property
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun i hi => ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
    · intro c _
      rfl
  unfold av
  rw [e, ← Finset.sum_filter, Fintype.card_coe]
  simp

private lemma order_pos {V : Points n} [Nonempty ↥V] : 0 < (V.card : ℝ) := by
  obtain ⟨a⟩ := ‹Nonempty ↥V›
  exact_mod_cast Finset.card_pos.mpr (show V.Nonempty from ⟨a.val,a.property⟩)

private lemma block_bound {V : Points n} [Nonempty ↥V] (h : Set (Points n))
    (codeg : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → density * V.card ≤ (completions h V x y : ℝ))
    (a b : ↥V) : line (blockB h) a b ≤ 0.250001 := by
  by_cases ab : a = b
  · subst b
    apply av_le
    intro c
    norm_num [blockB,tri_card]
  let p := fun i : Fin n => i ≠ a.val ∧ i ≠ b.val ∧ (insert i {a.val,b.val} : Points n) ∈ h
  have e : line (blockB h) a b ≤
      av (fun c : ↥V => 1 - (if p c.val then (1:ℝ) else 0)) := by
    apply av_mono
    intro c
    by_cases hp : p c.val
    · have ht : tri a b c ∈ h := by rw [← tri_rot c a b]; exact hp.2.2
      simp [hp,blockB,ht]
    · rw [if_neg hp,sub_zero]
      unfold blockB
      split <;> norm_num
  rw [av_sub, av_const, av_count] at e
  have t : density * V.card ≤ ((V.filter p).card : ℝ) :=
    codeg a.val a.property b.val b.property (fun e => ab (Subtype.ext e))
  have u := (le_div_iff₀ (order_pos (V := V))).mpr t
  unfold density at u
  linarith

private lemma edge_ne {V : Points n} {G : Graph n} (dg : dense G V)
    {a b : ↥V} (ab : ({a.val,b.val} : Points n) ∈ G) : a ≠ b := by
  intro h
  subst b
  have e := (Finset.mem_powersetCard.mp (dg.1 ab)).2
  simp at e

private def missing {V : Points n} (G : Graph n) (a b : ↥V) : ℝ :=
  if ({a.val,b.val} : Points n) ∈ G then 0 else 1

private lemma missing_bound {V : Points n} [Nonempty ↥V] {G : Graph n} (dg : dense G V)
    (a : ↥V) : av (missing G a) ≤ beta := by
  let U := V.filter fun c => ({a.val,c} : Points n) ∉ G
  let D := (pairs V \ G).filter (a.val ∈ ·)
  have h : (U.erase a.val).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun c => ({a.val,c} : Points n))
    · intro c hc
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hc
      obtain ⟨inV,ng⟩ := Finset.mem_filter.mp mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_,ng⟩,by simp⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
        ⟨a.property, Finset.singleton_subset_iff.mpr inV⟩, by simp [Ne.symm ne]⟩
    · intro c hc d _ e
      have ne := (Finset.mem_erase.mp hc).1
      change ({a.val,c} : Points n) = {a.val,d} at e
      have t : c ∈ ({a.val,d} : Points n) := by rw [← e]; simp
      simpa [ne] using t
  have k : U.card ≤ D.card + 1 := by
    by_cases e : a.val ∈ U
    · have t := Finset.card_erase_add_one e
      omega
    · rw [Finset.erase_eq_of_notMem e] at h
      omega
  have l : (U.card : ℝ) ≤ (D.card : ℝ)+1 := by exact_mod_cast k
  have m : av (missing G a) = (U.card : ℝ)/V.card := by
    convert av_count (V := V) (fun c => ({a.val,c} : Points n) ∉ G) using 1
    apply av_eq
    intro c
    by_cases w : ({a.val,c.val} : Points n) ∈ G <;> simp [missing,w]
  rw [m]
  exact (div_le_iff₀ (order_pos (V := V))).mpr (l.trans (dg.2 a.val a.property))

private lemma edges_tri {V : Points n} {G : Graph n} {a b c : ↥V}
    (ab : ({a.val,b.val} : Points n) ∈ G) (ac : ({a.val,c.val} : Points n) ∈ G)
    (bc : ({b.val,c.val} : Points n) ∈ G) : pairs (tri a b c) ⊆ G := by
  intro e he
  obtain ⟨s,k⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp k
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, tri,
    Finset.mem_insert, Finset.mem_singleton] at s
  rcases s with ⟨x'|x'|x',y'|y'|y'⟩ <;> subst x <;> subst y <;>
    first | contradiction | assumption | rw [Finset.pair_comm]; assumption

set_option maxHeartbeats 500000 in
private lemma defect_bound {V : Points n} [Nonempty ↥V] {G : Graph n}
    (h : Set (Points n)) (dg : dense G V) (a b : ↥V) :
    line (defect h G) a b ≤ 2*beta := by
  calc
    _ ≤ av (fun c => missing G a c + missing G b c) := by
      apply av_mono
      intro c
      by_cases ac : ({a.val,c.val} : Points n) ∈ G
      · by_cases bc : ({b.val,c.val} : Points n) ∈ G
        · simp only [missing,if_pos ac,if_pos bc,zero_add]
          unfold defect
          split
          next p =>
            have card := (tri_card a b c).2
              ⟨edge_ne dg p.1,edge_ne dg bc,Ne.symm (edge_ne dg ac)⟩
            have t : tri a b c ∉ h := by
              intro g
              exact p.2 ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset_iff.mpr ⟨a.property, Finset.insert_subset_iff.mpr
                  ⟨b.property, Finset.singleton_subset_iff.mpr c.property⟩⟩,card⟩,
                edges_tri p.1 ac bc,g⟩
            simp [blockB,card,t]
          next => exact le_rfl
        · simp only [missing, if_pos ac, if_neg bc,zero_add]
          unfold defect blockB
          split_ifs <;> norm_num
      · simp only [missing,if_neg ac]
        unfold defect blockB
        split_ifs <;> norm_num
    _ ≤ _ := by
      rw [av_add]
      linarith only [missing_bound dg a, missing_bound dg b]

private lemma ordered_graph {V : Points n} [Nonempty ↥V] {G : Graph n}
    (h : Set (Points n)) (dg : dense G V)
    (codeg : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → density * V.card ≤ (completions h V x y : ℝ)) :
    ∃ f : ↥V → ↥V → ↥V → ℝ, sy f ∧ (∀ a b c, 0 ≤ f a b c ∧ f a b c ≤ 32) ∧
      ∀ a b : ↥V, ({a.val,b.val} : Points n) ∈ G →
        av (fun c => if allowed h V G (tri a b c) then f a b c else 0) = 1 := by
  have sb : sy (blockB h (V := V)) := by
    constructor
    · intro a b c
      unfold blockB
      rw [tri_rot a b c]
    · intro a b c
      unfold blockB
      rw [tri_swap a b c]
  have se (a b c : ↥V) : defect h G a b c = defect h G b a c := by
    unfold defect
    rw [Finset.pair_comm a.val b.val,tri_swap a b c,sb.2 a b c]
  obtain ⟨f,sf,bf,avf⟩ := ordered (blockB h) (defect h G) sb se
    (by intro a b c; unfold blockB; split <;> norm_num)
    (by intro a b c; unfold blockB; split <;> norm_num)
    (by intro a b c; unfold defect blockB; split_ifs <;> norm_num)
    (block_bound h codeg) (defect_bound h dg)
  refine ⟨f,sf,bf,?_⟩
  intro a b e
  rw [← avf a b]
  apply av_eq
  intro c
  by_cases t : allowed h V G (tri a b c)
  · simp [defect,t,blockB,t.2.2]
  · simp [defect,t,e]


private lemma tri_member {V : Points n} (a b c d : ↥V) :
    d.val ∈ tri a b c ↔ d = a ∨ d = b ∨ d = c := by
  simp only [tri,Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff]

private lemma tri_ne {V : Points n} {h : Set (Points n)} {G : Graph n} {a b c : ↥V}
    (t : allowed h V G (tri a b c)) : a ≠ b ∧ b ≠ c ∧ c ≠ a :=
  (tri_card a b c).mp (Finset.mem_powersetCard.mp t.1).2

private lemma tri_inj {V : Points n} {h : Set (Points n)} {G : Graph n} {a b c d : ↥V}
    (t : allowed h V G (tri a b c)) (e : tri a b c = tri a b d) : c = d := by
  have p := (tri_member a b d c).mp (by rw [← e]; simp [tri])
  exact (p.resolve_left (tri_ne t).2.2).resolve_left (Ne.symm (tri_ne t).2.1)

set_option maxHeartbeats 500000 in
private lemma tri_value {V : Points n} {h : Set (Points n)} {G : Graph n}
    {f : ↥V → ↥V → ↥V → ℝ} (s : sy f) {a b c i j k : ↥V}
    (t : allowed h V G (tri i j k)) (e : tri i j k = tri a b c) : f i j k = f a b c := by
  have u (l : ↥V) (m : l.val ∈ tri i j k) := (tri_member a b c l).mp (e ▸ m)
  have ui := u i (by simp [tri])
  have uj := u j (by simp [tri])
  have uk := u k (by simp [tri])
  obtain ⟨ij,jk,ki⟩ := tri_ne t
  have abc := s.1 a b c
  have bca := s.1 b c a
  have bac := s.2 a b c
  have cab := s.2 c a b
  have cba := s.2 b c a
  grind only

private lemma third_vertex {V : Points n} {h : Set (Points n)} {G : Graph n}
    {a b : ↥V} (ab : a ≠ b) {t : Points n} (ok : allowed h V G t)
    (sub : ({a.val,b.val} : Points n) ⊆ t) : ∃ c : ↥V, tri a b c = t := by
  obtain ⟨tv,tc⟩ := Finset.mem_powersetCard.mp ok.1
  have k : ({a.val,b.val} : Points n).card < t.card := by
    rw [tc]
    simp [show a.val ≠ b.val from fun e => ab (Subtype.ext e)]
  obtain ⟨i,hi,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card k
  let c : ↥V := ⟨i,tv hi⟩
  have l : tri a b c ⊆ t := by
    rw [← tri_rot c a b]
    exact Finset.insert_subset_iff.mpr ⟨hi, sub⟩
  have m : b ≠ c := by
    intro e
    apply ne
    change c.val ∈ _
    rw [← e]
    simp
  have n' : c ≠ a := by
    intro e
    apply ne
    change c.val ∈ _
    rw [e]
    simp
  exact ⟨c,Finset.eq_of_subset_of_card_le l (by rw [tc,(tri_card a b c).2 ⟨ab,m,n'⟩])⟩

set_option maxHeartbeats 700000 in
private lemma descend {V : Points n} [Nonempty ↥V] {G : Graph n}
    (h : Set (Points n)) (dg : dense G V)
    (f : ↥V → ↥V → ↥V → ℝ) (sf : sy f) (bf : ∀ a b c, 0 ≤ f a b c ∧ f a b c ≤ 32)
    (af : ∀ a b : ↥V, ({a.val,b.val} : Points n) ∈ G →
      av (fun c => if allowed h V G (tri a b c) then f a b c else 0) = 1) :
    weighted h V G := by
  let Rep := fun t : Points n => ∃ u : ↥V × ↥V × ↥V,
    allowed h V G t ∧ tri u.1 u.2.1 u.2.2 = t
  let w := fun t : Points n => if r : Rep t then
    f r.choose.1 r.choose.2.1 r.choose.2.2 / V.card else 0
  have zero (t) (hn : ¬allowed h V G t) : w t = 0 := by
    have r : ¬Rep t := fun s => hn s.choose_spec.1
    exact dif_neg r
  have val (a b c : ↥V) (ok : allowed h V G (tri a b c)) :
      w (tri a b c) = f a b c / V.card := by
    have s : Rep (tri a b c) := ⟨(a,b,c),ok,rfl⟩
    have u := s.choose_spec.2
    unfold w
    rw [dif_pos s]
    have t : allowed h V G (tri s.choose.1 s.choose.2.1 s.choose.2.2) := by
      rw [u]
      exact ok
    exact congrArg (· / (V.card : ℝ)) (tri_value sf t u)
  refine ⟨w,?_,?_,?_⟩
  · intro t
    unfold w
    split
    next r =>
      have b := bf r.choose.1 r.choose.2.1 r.choose.2.2
      exact ⟨div_nonneg b.1 (by positivity),div_le_div_of_nonneg_right b.2 (by positivity)⟩
    next => exact ⟨le_rfl,by positivity⟩
  · intro t ht
    by_contra e
    exact ht (zero t e)
  · intro e he
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp (dg.1 he)
    obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp card
    let a : ↥V := ⟨x,sub (by simp)⟩
    let b : ↥V := ⟨y,sub (by simp)⟩
    have ab : a ≠ b := fun e => ne (congrArg Subtype.val e)
    let U := Finset.univ.filter (fun c : ↥V => allowed h V G (tri a b c))
    let T := Finset.univ.filter (fun t : Points n =>
      allowed h V G t ∧ ({x,y} : Points n) ⊆ t)
    have eq : (∑ c ∈ U, f a b c / (V.card : ℝ)) = ∑ t ∈ T, w t := by
      apply Finset.sum_bij (fun c _ => tri a b c)
      · intro c hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hc).2,
          by simp [tri,a,b]⟩
      · intro c hc d _ t
        exact tri_inj (Finset.mem_filter.mp hc).2 t
      · intro t ht
        obtain ⟨ok,sub'⟩ := (Finset.mem_filter.mp ht).2
        obtain ⟨c,e⟩ := third_vertex ab ok sub'
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm ▸ ok⟩,e⟩
      · intro c hc
        exact (val a b c (Finset.mem_filter.mp hc).2).symm
    have t : (∑ t : Points n, if ({x,y} : Points n) ⊆ t then w t else 0) =
        ∑ t ∈ T, w t := by
      unfold T
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h' : allowed h V G i
      · simp [h']
      · simp [h', zero i h']
    rw [t,← eq,← Finset.sum_div]
    unfold U
    rw [Finset.sum_filter]
    simpa only [av,Fintype.card_coe] using af a b he


theorem fractional : Fractional := by
  intro m V G h dg _ codeg
  by_cases empty : V = ∅
  · subst V
    have s : G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro e he
      obtain ⟨l,k⟩ := Finset.mem_powersetCard.mp (dg.1 he)
      have t := Finset.card_le_card l
      simp [k] at t)
    subst G
    refine ⟨fun _ => 0,fun _ => ⟨le_rfl,by simp⟩,?_,?_⟩ <;> simp
  have vn := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨a,ha⟩ := vn
  letI : Nonempty ↥V := ⟨⟨a,ha⟩⟩
  obtain ⟨f,sf,bf,af⟩ := ordered_graph h dg codeg
  exact descend h dg f sf bf af

section

variable {α γ ι : Type} [DecidableEq α]

private def load (E : Finset γ) (F : γ → Finset α) (w : γ → ℝ) (x : α) : ℝ :=
  ∑ e ∈ E, if x ∈ F e then w e else 0

private def joint (E : Finset γ) (F : γ → Finset α) (w : γ → ℝ) (x y : α) : ℝ :=
  ∑ e ∈ E, if x ∈ F e ∧ y ∈ F e then w e else 0

-- Use distinct indices even when their four resource sets coincide.
private def Pack4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, ∀ {α γ ι : Type} [DecidableEq α]
    (v : ℕ) (R : Finset α) (E : Finset γ) (F : γ → Finset α) (w : γ → ℝ)
    (X : Finset ι) (S : ι → Finset α),
    b ≤ v → R.card ≤ 2 * v^2 → X.card ≤ v →
    (∀ i ∈ X, S i ⊆ R ∧ (S i).card ≤ v) →
    (∀ e ∈ E, F e ⊆ R ∧ (F e).card = 4 ∧ 0 ≤ w e) →
    (∀ x ∈ R, load E F w x = 1) →
    (∀ x ∈ R, ∀ y ∈ R, x ≠ y → joint E F w x y ≤ (32:ℝ) / v) →
    ∃ M ⊆ E, (∀ e ∈ M, ∀ f ∈ M, ∀ x ∈ F e, x ∈ F f → e = f) ∧
      ∀ i ∈ X, (((S i) \ (M.biUnion F)).card : ℝ) ≤ ε * v

private def footprint (e : Hue n × Points n) : Finset (Points n ⊕ Hue n) :=
  (pairs e.2).disjSum {e.1}

private def family (H : SystemH n) (V : Points n) (G : Graph n) (A : Colors n) :=
  (A ×ˢ (Finset.univ : Graph n)).filter (fun e =>
    e.2 ∈ V.powersetCard 3 ∧ pairs e.2 ⊆ G ∧ e.2 ∈ H e.1)

private theorem star_card (V : Points n) (x : Fin n) (hx : x ∈ V) :
    deg (pairs V) x = V.card - 1 := by
  have h : (pairs V).filter (x ∈ ·) =
      (V.erase x).image (fun y => ({x,y} : Points n)) := by
    ext e
    constructor
    · intro he
      obtain ⟨hp,hx'⟩ := Finset.mem_filter.mp he
      obtain ⟨sub,size⟩ := Finset.mem_powersetCard.mp hp
      have size' : (e.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx', size]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp size'
      have hy' : y ∈ e.erase x := by simp [hy]
      obtain ⟨ne, ym⟩ := Finset.mem_erase.mp hy'
      refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨ne,sub ym⟩, ?_⟩
      rw [← hy, Finset.insert_erase hx']
    · intro he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨ne, ym⟩ := Finset.mem_erase.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr ym⟩,
          by simp [Ne.symm ne]⟩, by simp⟩
  unfold deg
  rw [h, Finset.card_image_of_injOn, Finset.card_erase_of_mem hx]
  intro y hy z _ eq
  change ({x,y} : Points n) = {x,z} at eq
  have : y ∈ ({x,z} : Points n) := by rw [← eq]; simp
  exact (Finset.mem_insert.mp this).resolve_left (Finset.mem_erase.mp hy).1 |>
    Finset.mem_singleton.mp

private theorem graph_sizes {V : Points n} {G : Graph n} {A : Colors n}
    (big : 8 ≤ V.card) (d : dense G V) (count : G.card = 3 * A.card) :
    0 < (A.card : ℝ) ∧ 1 / (A.card : ℝ) ≤ (32:ℝ) / V.card ∧
      G.card + A.card ≤ 2 * V.card^2 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  have hle : deg (pairs V) x ≤ G.card + deg (pairs V \ G) x := by
    refine (Finset.card_le_card (show (pairs V).filter (x ∈ ·) ⊆
      G ∪ (pairs V \ G).filter (x ∈ ·) from ?_)).trans (Finset.card_union_le _ _)
    intro e he
    obtain ⟨he',xm⟩ := Finset.mem_filter.mp he
    by_cases hg : e ∈ G
    · exact Finset.mem_union_left _ hg
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨he',hg⟩,xm⟩)
  rw [star_card V x hx, count] at hle
  have hn : V.card ≤ 3 * A.card + deg (pairs V \ G) x + 1 := by omega
  have hd := d.2 x hx
  have hd' : (deg (pairs V \ G) x : ℝ) + 1 ≤ (V.card : ℝ) / 2 := by
    have : beta ≤ 1 / 2 := by norm_num [beta]
    linarith only [hd, mul_le_mul_of_nonneg_right this (Nat.cast_nonneg V.card : (0:ℝ) ≤ _)]
  have hv : (0 : ℝ) < V.card := by exact_mod_cast (show 0 < V.card by omega)
  have ha : (V.card : ℝ) ≤ 6 * A.card := by
    have hn' : (V.card : ℝ) ≤ 3 * A.card + deg (pairs V \ G) x + 1 := by exact_mod_cast hn
    linarith
  have pa : (0:ℝ) < A.card := by linarith
  refine ⟨pa,(div_le_div_iff₀ pa hv).mpr (by linarith),?_⟩
  have cg := Finset.card_le_card d.1
  rw [pairs, Finset.card_powersetCard] at cg
  have : G.card ≤ V.card^2 := cg.trans (Nat.choose_le_pow _ _)
  omega

private theorem triangle_total {V : Points n} {G : Graph n} {A : Colors n}
    (pg : G ⊆ pairs V) (count : G.card = 3 * A.card)
    (w : Points n → ℝ)
    (supp : ∀ t, w t ≠ 0 → t ∈ V.powersetCard 3 ∧ pairs t ⊆ G)
    (loads : ∀ e ∈ G, (∑ t : Points n, if e ⊆ t then w t else 0) = 1) :
    ∑ t, w t = (A.card : ℝ) := by
  have h : (3 : ℝ) * (∑ t, w t) = G.card := by
    calc
      _ = ∑ t, ∑ e ∈ G, if e ⊆ t then w t else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : w t = 0
        · simp [ht]
        obtain ⟨mem,sub⟩ := supp t ht
        have c := (Finset.mem_powersetCard.mp mem).2
        have hf : G.filter (· ⊆ t) = pairs t := by
          ext e
          exact ⟨fun he => Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,
            (Finset.mem_powersetCard.mp (pg (Finset.mem_filter.mp he).1)).2⟩,
            fun he => Finset.mem_filter.mpr ⟨sub he, (Finset.mem_powersetCard.mp he).1⟩⟩
        rw [← Finset.sum_filter, hf, Finset.sum_const, pairs, Finset.card_powersetCard, c]
        norm_num [Nat.choose, nsmul_eq_mul]
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_congr rfl loads]
        simp
  rw [count, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith

private theorem two_pairs_determine {V a b : Points n} (neq : a ≠ b)
    (ca : a.card = 2) (cb : b.card = 2) (t : Points n)
    (mem : t ∈ V.powersetCard 3) (ha : a ⊆ t) (hb : b ⊆ t) : t = a ∪ b := by
  have s := Finset.union_subset ha hb
  have lt : 2 < (a ∪ b).card := by
    by_contra! le
    exact neq ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (le.trans ca.ge)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (le.trans cb.ge)).symm)
  exact (Finset.eq_of_subset_of_card_le s
    (by rw [(Finset.mem_powersetCard.mp mem).2]; omega)).symm

private theorem family_sum {H : SystemH n} {G : Graph n} {A : Colors n}
    {V : Points n} {w : Hue n → Points n → ℝ}
    (hs : ∀ i ∈ A, ∀ t, w i t ≠ 0 →
      t ∈ V.powersetCard 3 ∧ pairs t ⊆ G ∧ t ∈ H i)
    (P : Hue n × Points n → Prop) [DecidablePred P] :
    (∑ e ∈ family H V G A, if P e then w e.1 e.2 / A.card else 0) =
      (∑ i ∈ A, ∑ t, if P (i,t) then w i t else 0) / A.card := by
  unfold family
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : w i t = 0
  · simp [h]
  have h' := hs i hi t h
  simp only [h', and_self, if_true]
  split <;> simp

-- The weights are divided by the number of colors. The per-color sum is that number.
private theorem family_loads {H : SystemH n} {V : Points n} {G : Graph n} {A : Colors n}
    {w : Hue n → Points n → ℝ} (pg : G ⊆ pairs V) (count : G.card = 3 * A.card)
    (pa : 0 < (A.card : ℝ)) (small : 1 / (A.card : ℝ) ≤ (32:ℝ) / V.card)
    (hw : ∀ i ∈ A, ∀ t, 0 ≤ w i t ∧ w i t ≤ (32:ℝ) / V.card)
    (hs : ∀ i ∈ A, ∀ t, w i t ≠ 0 → t ∈ V.powersetCard 3 ∧ pairs t ⊆ G ∧ t ∈ H i)
    (hl : ∀ i ∈ A, ∀ e ∈ G, (∑ t, if e ⊆ t then w i t else 0) = 1) :
    let W := fun e : Hue n × Points n => w e.1 e.2 / A.card
    let E := family H V G A
    let R := G.disjSum A
    (∀ e ∈ E, footprint e ⊆ R ∧ (footprint e).card = 4 ∧ 0 ≤ W e) ∧
    (∀ x ∈ R, load E footprint W x = 1) ∧
    (∀ x ∈ R, ∀ y ∈ R, x ≠ y → joint E footprint W x y ≤ (32:ℝ) / V.card) := by
  have color (i : Hue n) (hi : i ∈ A) : ∑ t, w i t = (A.card : ℝ) :=
    triangle_total pg count (w i) (fun t h => ⟨(hs i hi t h).1, (hs i hi t h).2.1⟩) (hl i hi)
  have edge (a : Points n) (ha : a ∈ G) (i : Hue n) (hi : i ∈ A) :
      (∑ t, if a ∈ pairs t then w i t else 0) = 1 := by
    have ca := (Finset.mem_powersetCard.mp (pg ha)).2
    simpa only [pairs, Finset.mem_powersetCard, ca, eq_self, and_true] using hl i hi a ha
  have rc (a : Points n) (ha : a ∈ G) (j : Hue n) (hj : j ∈ A) :
      joint (family H V G A) footprint (fun e => w e.1 e.2 / A.card)
        (.inl a) (.inr j) ≤ (32:ℝ) / V.card := by
    unfold joint
    rw [family_sum hs, Finset.sum_eq_single_of_mem j hj]
    · simpa only [footprint, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
        Finset.mem_singleton, eq_self, and_true, edge a ha j hj] using
        (show ((∑ t, if a ∈ pairs t then w j t else 0) / A.card ≤ (32:ℝ) / V.card) by
          rw [edge a ha j hj]; exact small)
    · intro i _ ne
      simp [footprint, Ne.symm ne]
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨mem,ht,hg,_⟩ := Finset.mem_filter.mp he
    have hi := (Finset.mem_product.mp mem).1
    refine ⟨?_,?_,div_nonneg (hw _ hi _).1 pa.le⟩
    · rintro (a | j) hx
      · simp only [footprint,Finset.inl_mem_disjSum] at hx
        exact Finset.inl_mem_disjSum.mpr (hg hx)
      · simp only [footprint,Finset.inr_mem_disjSum, Finset.mem_singleton] at hx
        exact Finset.inr_mem_disjSum.mpr (hx.symm ▸ hi)
    · norm_num [footprint, Finset.card_disjSum, pairs, Finset.card_powersetCard,
        (Finset.mem_powersetCard.mp ht).2, Nat.choose]
  · rintro (a | j) hx
    · have ha := Finset.inl_mem_disjSum.mp hx
      unfold load
      rw [family_sum hs]
      simp only [footprint, Finset.inl_mem_disjSum]
      rw [Finset.sum_congr rfl (edge a ha)]
      simp [ne_of_gt pa]
    · have hj := Finset.inr_mem_disjSum.mp hx
      unfold load
      rw [family_sum hs, Finset.sum_eq_single_of_mem j hj]
      · simp [footprint, color j hj, ne_of_gt pa]
      · intro i _ ne
        simp [footprint, Ne.symm ne]
  · rintro (a | i) hx (b | j) hy ne
    · have ha := Finset.inl_mem_disjSum.mp hx
      have hb := Finset.inl_mem_disjSum.mp hy
      have ca := (Finset.mem_powersetCard.mp (pg ha)).2
      have cb := (Finset.mem_powersetCard.mp (pg hb)).2
      have ab : a ≠ b := fun h => ne (congrArg Sum.inl h)
      unfold joint
      rw [family_sum hs, div_le_iff₀ pa, mul_comm]
      have goal : (A.card : ℝ) * ((32:ℝ) / V.card) = ∑ _i ∈ A, (32 : ℝ) / V.card := by
        simp [nsmul_eq_mul]
      rw [goal]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem (a ∪ b) (Finset.mem_univ _)]
      · split
        · exact (hw i hi _).2
        · positivity
      · intro t _ hne
        split
        · rename_i h
          by_contra hwt
          simp only [footprint, Finset.inl_mem_disjSum, pairs, Finset.mem_powersetCard] at h
          exact hne (two_pairs_determine ab ca cb t (hs i hi t hwt).1 h.1.1 h.2.1)
        · rfl
    · exact rc a (Finset.inl_mem_disjSum.mp hx) j (Finset.inr_mem_disjSum.mp hy)
    · simpa only [joint, and_comm] using
        rc b (Finset.inl_mem_disjSum.mp hy) i (Finset.inr_mem_disjSum.mp hx)
    · have ij : i ≠ j := fun h => ne (congrArg Sum.inr h)
      have z (e : Hue n × Points n) :
          ¬ (Sum.inr i ∈ footprint e ∧ Sum.inr j ∈ footprint e) := by
        simp only [footprint,Finset.inr_mem_disjSum, Finset.mem_singleton]
        exact fun h => ij (h.1.trans h.2.symm)
      simp only [joint, z, if_false, Finset.sum_const_zero]
      positivity

private def track (G : Graph n) (x : Fin n) : Finset (Points n ⊕ Hue n) :=
  (G.filter (x ∈ ·)).disjSum ∅

private theorem extract_tiles {H : SystemH n} {V : Points n} {G : Graph n}
    {A : Colors n} {ε : ℝ} {M : Finset (Hue n × Points n)}
    (hm : M ⊆ family H V G A)
    (sep : ∀ e ∈ M, ∀ f ∈ M, ∀ x ∈ footprint e, x ∈ footprint f → e = f)
    (bound : ∀ x ∈ V, ((track G x \ M.biUnion footprint).card : ℝ) ≤ ε * V.card) :
    ∃ L ⊆ G, ∃ I ⊆ A, tiles H (G \ L) (A \ I) ∧
      ∀ x ∈ V, (deg L x : ℝ) ≤ ε * V.card := by
  let B := M.biUnion footprint
  let L := G.filter (fun a => Sum.inl a ∉ B)
  let I := A.filter (fun i => Sum.inr i ∉ B)
  have active (i) (hi : i ∈ A \ I) : ∃ t, (i,t) ∈ M := by
    obtain ⟨ia,ni⟩ := Finset.mem_sdiff.mp hi
    have m : Sum.inr i ∈ B := by
      by_contra h
      exact ni (Finset.mem_filter.mpr ⟨ia,h⟩)
    obtain ⟨e,he,mem⟩ := Finset.mem_biUnion.mp m
    simp only [footprint, Finset.inr_mem_disjSum, Finset.mem_singleton] at mem
    exact ⟨e.2, by rw [mem]; exact he⟩
  choose! T hT using active
  have used (e) (he : e ∈ M) : e.1 ∈ A \ I := by
    have ia := (Finset.mem_product.mp (Finset.mem_filter.mp (hm he)).1).1
    have m : Sum.inr e.1 ∈ B := Finset.mem_biUnion.mpr ⟨e,he, by simp [footprint]⟩
    exact Finset.mem_sdiff.mpr ⟨ia,fun h => (Finset.mem_filter.mp h).2 m⟩
  refine ⟨L,Finset.filter_subset _ _,I,Finset.filter_subset _ _,⟨T,?_,?_⟩,?_⟩
  · exact fun i hi => (Finset.mem_filter.mp (hm (hT i hi))).2.2.2
  · intro a ca
    have incl (i) (s : a ⊆ T i) : Sum.inl a ∈ footprint (i,T i) :=
      Finset.inl_mem_disjSum.mpr (Finset.mem_powersetCard.mpr ⟨s,ca⟩)
    constructor
    · intro i hi s
      have hg := (Finset.mem_filter.mp (hm (hT i hi))).2.2.1
      have m : Sum.inl a ∈ B := Finset.mem_biUnion.mpr ⟨_,hT i hi,incl i s⟩
      exact Finset.mem_sdiff.mpr ⟨hg (Finset.mem_powersetCard.mpr ⟨s,ca⟩),
        fun h => (Finset.mem_filter.mp h).2 m⟩
    · intro ha
      obtain ⟨ag,na⟩ := Finset.mem_sdiff.mp ha
      have m : Sum.inl a ∈ B := by
        by_contra h
        exact na (Finset.mem_filter.mpr ⟨ag,h⟩)
      obtain ⟨e,he,mem⟩ := Finset.mem_biUnion.mp m
      have hi := used e he
      have eq := sep e he _ (hT _ hi) (Sum.inr e.1)
        (by simp [footprint]) (by simp [footprint])
      refine ⟨e.1, ⟨hi,?_⟩,?_⟩
      · have et : e.2 = T e.1 := congrArg Prod.snd eq
        rw [← et]
        exact (Finset.mem_powersetCard.mp (Finset.inl_mem_disjSum.mp mem)).1
      · rintro j ⟨hj,s⟩
        exact congrArg Prod.fst (sep _ (hT j hj) e he _ (incl j s) mem)
  · intro x hx
    apply le_trans _ (bound x hx)
    suffices deg L x ≤ (track G x \ M.biUnion footprint).card by exact_mod_cast this
    apply Finset.card_le_card_of_injOn (Sum.inl : Points n → Points n ⊕ Hue n)
    · intro a ha
      obtain ⟨al,xa⟩ := Finset.mem_filter.mp ha
      obtain ⟨ag,na⟩ := Finset.mem_filter.mp al
      exact Finset.mem_sdiff.mpr
        ⟨Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨ag,xa⟩),na⟩
    · intro _ _ _ _ eq
      exact Sum.inl.inj eq

private theorem nibble_of_pack (pack : Pack4) : Nibble := by
  intro ε pos
  obtain ⟨b,step⟩ := pack ε pos
  refine ⟨max 8 b,?_⟩
  intro m H V G A big _ d count weights
  obtain ⟨pa,small,size⟩ := graph_sizes (le_of_max_le_left big) d count
  choose! w hw hs hl using weights
  obtain ⟨fe,loads,codes⟩ := family_loads d.1 count pa small hw hs hl
  have tr (x) (hx : x ∈ V) : track G x ⊆ G.disjSum A ∧ (track G x).card ≤ V.card := by
    constructor
    · rintro (a|i) h
      · exact Finset.inl_mem_disjSum.mpr
          (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp h)).1
      · simp [track] at h
    rw [track, Finset.card_disjSum, Finset.card_empty, add_zero]
    refine (Finset.card_le_card (show G.filter (x ∈ ·) ⊆ (pairs V).filter (x ∈ ·) from
      Finset.filter_subset_filter _ d.1)).trans ?_
    change deg (pairs V) x ≤ _
    rw [star_card V x hx]
    omega
  obtain ⟨M,hm,sep,cov⟩ := step V.card (G.disjSum A) (family H V G A) footprint
    (fun e => w e.1 e.2 / A.card) V (track G) (le_of_max_le_right big)
    (by rwa [Finset.card_disjSum]) le_rfl tr fe loads codes
  exact extract_tiles hm sep cov

-- Finite expectation for a probability vector on D. All updates below use finite sums.
private def mean (D : Finset γ) (p h : γ → ℝ) : ℝ :=
  ∑ j ∈ D, p j * h j

private theorem mean_le {D : Finset γ} {p f g : γ → ℝ}
    (hp : ∀ j ∈ D, 0 ≤ p j) (h : ∀ j ∈ D, f j ≤ g j) :
    mean D p f ≤ mean D p g :=
  Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (hp j hj)

private theorem mean_const {D : Finset γ} {p : γ → ℝ} (one : ∑ j ∈ D, p j = 1)
    (a : ℝ) : mean D p (fun _ => a) = a := by
  rw [mean, ← Finset.sum_mul, one, one_mul]

private theorem mean_add (D : Finset γ) (p f g : γ → ℝ) :
    mean D p (fun j => f j + g j) = mean D p f + mean D p g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

private theorem mean_sub (D : Finset γ) (p f g : γ → ℝ) :
    mean D p (fun j => f j - g j) = mean D p f - mean D p g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

private theorem mean_mul (D : Finset γ) (p : γ → ℝ) (a : ℝ) (f : γ → ℝ) :
    mean D p (fun j => a * f j) = a * mean D p f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem mean_sum (D : Finset γ) (p : γ → ℝ) (B : Finset ι) (f : γ → ι → ℝ) :
    mean D p (fun j => ∑ i ∈ B, f j i) = ∑ i ∈ B, mean D p (fun j => f j i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem mean_choice {D : Finset γ} {p f : γ → ℝ} {b : ℝ}
    (hp : ∀ j ∈ D, 0 ≤ p j) (one : ∑ j ∈ D, p j = 1)
    (h : mean D p f ≤ b) : ∃ j ∈ D, f j ≤ b := by
  by_contra! bad
  have ex : ∃ j ∈ D, 0 < p j := by
    by_contra! neg
    have := Finset.sum_nonpos neg
    linarith
  obtain ⟨j,hj,pos⟩ := ex
  have lt : mean D p (fun _ => b) < mean D p f :=
    Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (bad i hi).le (hp i hi))
      ⟨j,hj,mul_lt_mul_of_pos_left (bad j hj) pos⟩
  rw [mean_const one] at lt
  exact (not_lt_of_ge h) lt

-- Total weight of the indices whose sets meet A.
private def touch (D : Finset γ) (F : γ → Finset α) (p : γ → ℝ) (A : Finset α) :=
  ∑ j ∈ D, if Disjoint A (F j) then 0 else p j

private theorem touch_upper {D : Finset γ} {F : γ → Finset α} {p : γ → ℝ}
    (hp : ∀ j ∈ D, 0 ≤ p j) (A : Finset α) :
    touch D F p A ≤ ∑ x ∈ A, load D F p x := by
  unfold touch load
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj => ?_
  have pos : ∀ x ∈ A, 0 ≤ if x ∈ F j then p j else 0 := by
    intro x _
    split
    · exact hp j hj
    · exact le_rfl
  split
  · exact Finset.sum_nonneg pos
  · rename_i h
    obtain ⟨x,hx,hf⟩ := Finset.not_disjoint_iff.mp h
    simpa only [if_pos hf] using Finset.single_le_sum pos hx

-- Insert one resource at a time, charging the intersections against joint loads.
private theorem touch_lower {D : Finset γ} {F : γ → Finset α} {p : γ → ℝ}
    {U : Finset α} {r d : ℝ} (hp : ∀ j ∈ D, 0 ≤ p j) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (lo : ∀ x ∈ U, (1 - r) * d ≤ load D F p x)
    (co : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → joint D F p x y ≤ r * d)
    (A : Finset α) (sub : A ⊆ U) (card : A.card ≤ 3) :
    (A.card : ℝ) * ((1 - 4*r) * d) ≤ touch D F p A := by
  induction A using Finset.induction_on with
  | empty => simp [touch]
  | @insert x A nx ih =>
    rw [Finset.card_insert_of_notMem nx] at card ⊢
    obtain ⟨hx,ha⟩ := Finset.insert_subset_iff.mp sub
    have h := ih ha (by omega)
    let q := fun j => if x ∈ F j then p j else (0 : ℝ)
    have qp : ∀ j ∈ D, 0 ≤ q j := by
      intro j hj
      unfold q
      split
      · exact hp j hj
      · exact le_rfl
    have qle : touch D F q A ≤ 3 * (r * d) := by
      apply (touch_upper qp A).trans
      calc
        _ ≤ ∑ _y ∈ A, r * d := by
          refine Finset.sum_le_sum fun y hy => ?_
          have ne : x ≠ y := by rintro rfl; exact nx hy
          have eq : load D F q y = joint D F p x y := by
            unfold load joint
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h1 : x ∈ F j <;> by_cases h2 : y ∈ F j <;> simp [q,h1,h2]
          rw [eq]
          exact co _ hx _ (ha hy) ne
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show A.card ≤ 3 by omega))
            (mul_nonneg hr hd)
    have sum : touch D F (p) (insert x A) + touch D F q A =
        touch D F p A + load D F p x := by
      unfold touch load
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : x ∈ F j <;> by_cases h2 : Disjoint A (F j) <;>
        simp [Finset.disjoint_insert_left, h1,h2,q]
    push_cast
    linarith only [h, lo x hx, qle, sum]

private theorem touch_bounds {D : Finset γ} {F : γ → Finset α} {p : γ → ℝ}
    {U : Finset α} {r d : ℝ} (hp : ∀ j ∈ D, 0 ≤ p j) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (deg : ∀ x ∈ U, (1 - r) * d ≤ load D F p x ∧ load D F p x ≤ (1 + r) * d)
    (co : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → joint D F p x y ≤ r * d)
    (A : Finset α) (sub : A ⊆ U) (card : A.card ≤ 3) :
    (A.card : ℝ) * ((1 - 4*r) * d) ≤ touch D F p A ∧
      touch D F p A ≤ (A.card : ℝ) * ((1 + r) * d) := by
  refine ⟨touch_lower hp hr hd (fun x h => (deg x h).1) co A sub card,?_⟩
  apply (touch_upper hp A).trans
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := A) fun x hx => (deg x (sub hx)).2)

set_option maxHeartbeats 1000000 in
private theorem mean_exp {D : Finset γ} {p f : γ → ℝ} {r B : ℝ}
    (hp : ∀ j ∈ D, 0 ≤ p j) (one : ∑ j ∈ D, p j = 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (small : ∀ j ∈ D, |f j| ≤ r)
    (avg : mean D p f + r * mean D p (fun j => |f j|) ≤ B) :
    mean D p (fun j => Real.exp (f j)) ≤ Real.exp B := by
  calc
    _ ≤ mean D p (fun j => 1 + f j + r * |f j|) := by
      apply mean_le hp
      intro j hj
      have h := small j hj
      have t := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (h.trans hr1))
      have s := mul_le_mul_of_nonneg_right h (abs_nonneg (f j))
      rw [← sq, sq_abs] at s
      linarith
    _ ≤ _ := by
      rw [mean_add, mean_add, mean_const one, mean_mul]
      linarith only [avg,Real.add_one_le_exp B]

-- L is the mean loss. Bound the absolute drift plus the penalty from the exponential remainder.
private theorem step_arith {r d k z L : ℝ}
    (r0 : 0 ≤ r) (r1 : r ≤ 1) (d0 : 0 ≤ d) (dr : d ≤ r)
    (k0 : 0 ≤ k) (k3 : k ≤ 3) (z0 : 0 ≤ z) (z2 : z ≤ 2) (l0 : 0 ≤ L)
    (low : z * (k * ((1 - 4*r) * d)) ≤ L)
    (high : L ≤ z * (k * ((1 + r) * d))) :
    |k*d*z - (1+k*d)*L| + r * (6*d + 4*L) ≤ 200*d*r := by
  have kz : k*z ≤ 6 := by nlinarith [mul_le_mul k3 z2 z0 (by norm_num : (0:ℝ) ≤ 3)]
  have c : k*z*d ≤ 6*d := mul_le_mul_of_nonneg_right kz d0
  have cr := mul_le_mul_of_nonneg_right c r0
  have c1 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ k*z*d by positivity)
  have l12 : L ≤ 12*d := by linarith only [high,c,c1]
  have lr := mul_le_mul_of_nonneg_left l12 r0
  have kl : k*d*L ≤ 3*r*L := mul_le_mul_of_nonneg_right
    (mul_le_mul k3 dr d0 (by norm_num)) l0
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [low,high,cr,lr,kl,mul_nonneg d0 r0,
    show 0 ≤ k*d*L by positivity]

-- Use either sign of the rate. The mean absolute increment is bounded by 6*d + 4*mean L.
set_option maxHeartbeats 1000000 in
private theorem scaled_exp {D : Finset γ} {p L : γ → ℝ} {r d k z eta a : ℝ}
    (hp : ∀ j ∈ D, 0 ≤ p j) (one : ∑ j ∈ D, p j = 1)
    (r0 : 0 ≤ r) (r1 : r ≤ 1) (d0 : 0 ≤ d) (dr : d ≤ r)
    (k0 : 0 ≤ k) (k3 : k ≤ 3) (z0 : 0 ≤ z) (z2 : z ≤ 2)
    (l0 : ∀ j ∈ D, 0 ≤ L j) (la : 0 ≤ eta) (aa : |a| = eta)
    (jump : ∀ j ∈ D, eta * (6*d + 4*L j) ≤ r)
    (low : z * (k * ((1 - 4*r) * d)) ≤ mean D p L)
    (high : mean D p L ≤ z * (k * ((1 + r) * d))) :
    mean D p (fun j => Real.exp (a * (k*d*z - (1+k*d)*L j))) ≤
      Real.exp (eta * (200*d*r)) := by
  have ctrl (j) (hj : j ∈ D) :
      |a * (k*d*z - (1+k*d)*L j)| ≤ eta * (6*d + 4*L j) := by
    rw [abs_mul,aa]
    apply mul_le_mul_of_nonneg_left _ la
    have c := mul_le_mul_of_nonneg_right
      (mul_le_mul k3 z2 z0 (by norm_num : (0:ℝ) ≤ 3)) d0
    have u : 1+k*d ≤ 4 := by
      linarith [mul_le_mul k3 (dr.trans r1) d0 (by norm_num : (0:ℝ) ≤ 3)]
    have co := mul_le_mul_of_nonneg_right u (l0 j hj)
    have t := l0 j hj
    rw [abs_le]
    constructor <;> linarith only [c,co,t, d0, show 0 ≤ k*d*z by positivity,
      show 0 ≤ (1+k*d)*L j by positivity]
  refine mean_exp hp one r0 r1 (fun j hj => (ctrl j hj).trans (jump j hj)) ?_
  have m := mean_le hp ctrl
  rw [mean_mul D p eta, mean_add, mean_const one, mean_mul] at m
  rw [mean_mul, mean_sub, mean_const one, mean_mul]
  have m0 : 0 ≤ mean D p L := Finset.sum_nonneg fun j hj => mul_nonneg (hp j hj) (l0 j hj)
  have st := step_arith r0 r1 d0 dr k0 k3 z0 z2 m0 low high
  have aux := le_abs_self (a * (k*d*z - (1+k*d)*mean D p L))
  rw [abs_mul,aa] at aux
  linarith only [mul_le_mul_of_nonneg_left st la,aux,mul_le_mul_of_nonneg_left m r0]

-- A value below one forces absolute deviation less than r.
private def alarm (eta r z : ℝ) : ℝ :=
  Real.exp (eta * (z - r)) + Real.exp (eta * (-z - r))

set_option maxHeartbeats 1000000 in
private theorem alarm_small {eta r z : ℝ} (la : 0 < eta) (h : alarm eta r z < 1) :
    |z| < r := by
  unfold alarm at h
  have h1 : Real.exp (eta * (z-r)) < Real.exp 0 := by
    rw [Real.exp_zero]
    linarith only [h,Real.exp_pos (eta * (-z-r))]
  have h2 : Real.exp (eta * (-z-r)) < Real.exp 0 := by
    rw [Real.exp_zero]
    linarith only [h,Real.exp_pos (eta * (z-r))]
  rw [Real.exp_lt_exp] at h1 h2
  rw [abs_lt]
  constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
private theorem alarm_step {D : Finset γ} {p L Z : γ → ℝ} {r d k z c eta : ℝ}
    (hp : ∀ j ∈ D, 0 ≤ p j) (one : ∑ j ∈ D, p j = 1)
    (r0 : 0 ≤ r) (r1 : r ≤ 1) (d0 : 0 ≤ d) (dr : d ≤ r)
    (k0 : 0 ≤ k) (k3 : k ≤ 3) (z0 : 0 ≤ z) (z2 : z ≤ 2)
    (l0 : ∀ j ∈ D, 0 ≤ L j) (la : 0 ≤ eta)
    (jump : ∀ j ∈ D, eta * (6*d + 4*L j) ≤ r)
    (low : z * (k * ((1 - 4*r) * d)) ≤ mean D p L)
    (high : mean D p L ≤ z * (k * ((1 + r) * d)))
    (upd : ∀ j, Z j = (1+k*d)*(z-L j)) :
    mean D p (fun j => alarm eta ((1+200*d)*r) (Z j - c)) ≤ alarm eta r (z - c) := by
  have aux (a : ℝ) (aa : |a| = eta) :
      mean D p (fun j => Real.exp (a * (Z j - c) - eta * ((1+200*d)*r))) ≤
      Real.exp (a * (z - c) - eta * r) := by
    let m := a * (z - c) - eta * ((1+200*d)*r)
    have eq (j : γ) : Real.exp (a * (Z j - c) - eta * ((1+200*d)*r)) =
        Real.exp m * Real.exp (a * (k*d*z - (1+k*d)*L j)) := by
      rw [← Real.exp_add,upd]
      unfold m
      congr 1
      ring
    simp only [eq]
    rw [mean_mul]
    apply (mul_le_mul_of_nonneg_left
      (scaled_exp hp one r0 r1 d0 dr k0 k3 z0 z2 l0 la aa jump low high)
      (Real.exp_pos m).le).trans
    rw [← Real.exp_add]
    unfold m
    apply le_of_eq
    congr 1
    ring
  have pos := aux eta (abs_of_nonneg la)
  have neg := aux (-eta) (by rw [abs_neg,abs_of_nonneg la])
  unfold alarm
  rw [mean_add]
  have eq (z r : ℝ) : eta * (z - r) = eta * z - eta * r := mul_sub _ _ _
  have en (b x : ℝ) : eta * (-(b - c) - x) = -eta * (b - c) - eta * x := by ring
  have ep (b x : ℝ) : eta * ((b - c) - x) = eta * (b - c) - eta * x := eq _ _
  simp only [ep,en]
  exact add_le_add pos neg

-- A statistic supported on k-sets, with a small total weight through any given resource.
private def test (v : ℕ) (R : Finset α) (k : ℕ) (f : Finset α → ℝ) : Prop :=
  k ≤ 3 ∧ f R ≤ 1 ∧
  ∃ (β : Type) (A : Finset β) (B : β → Finset α) (u : β → ℝ),
    (∀ i ∈ A, B i ⊆ R ∧ (B i).card = k ∧ 0 ≤ u i) ∧
    (∀ x ∈ R, load A B u x ≤ (32:ℝ) / v) ∧
    (∀ U, f U = ∑ i ∈ A, if B i ⊆ U then u i else 0)

private def score (k : ℕ) (f : Finset α → ℝ) (d : ℝ) (t : ℕ) (U : Finset α) : ℝ :=
  (1 + k*d)^t * f U

-- Keep only atoms contained in U and absorb the current scale into their weights.
private theorem score_atoms {v k : ℕ} {R : Finset α} {f : Finset α → ℝ}
    (h : test v R k f) {U : Finset α} {C d : ℝ} {t : ℕ}
    (d0 : 0 ≤ d) (hc : (1+(k:ℝ)*d)^t * 32 ≤ C) :
    ∃ (β : Type) (A : Finset β) (B : β → Finset α) (w : β → ℝ),
    (∀ i ∈ A, B i ⊆ U ∧ (B i).card = k ∧ 0 ≤ w i) ∧
    (∀ x ∈ R, load A B w x ≤ C / v) ∧
    score k f d t U = ∑ i ∈ A, w i ∧
    (∀ Y : Finset α, score k f d (t+1) (U \ Y) =
      (1+k*d)*(score k f d t U - touch A B w Y)) := by
  obtain ⟨_,_,β,A,B,u,atom,bnd,eq⟩ := h
  let a := (1 + (k:ℝ)*d)^t
  have pa : 0 ≤ a := by unfold a; positivity
  let W := A.filter (fun i => B i ⊆ U)
  let w := fun i => a * u i
  have total : score k f d t U = ∑ i ∈ W, w i := by
    unfold score W w
    rw [eq,← Finset.sum_filter,Finset.mul_sum]
  refine ⟨β,W,B,w,?_,?_,total,?_⟩
  · intro i hi
    obtain ⟨hi',sub⟩ := Finset.mem_filter.mp hi
    exact ⟨sub,(atom i hi').2.1, mul_nonneg pa (atom i hi').2.2⟩
  · intro x hx
    calc
      _ ≤ load A B w x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i hi _
        split
        · exact mul_nonneg pa (atom i hi).2.2
        · exact le_rfl
      _ = a * load A B u x := by simp only [load,Finset.mul_sum,mul_ite,mul_zero,w]
      _ ≤ a * ((32:ℝ) / v) := mul_le_mul_of_nonneg_left (bnd x hx) pa
      _ ≤ C / v := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hc (by positivity)
  · intro Y
    rw [total,score,eq,pow_succ',mul_assoc]
    congr 1
    change a * _ = _
    rw [touch, ← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eqs : B i ⊆ U \ Y ↔ B i ⊆ U ∧ Disjoint Y (B i) := by
      rw [Finset.disjoint_left]
      constructor
      · intro s
        exact ⟨fun _ h => (Finset.mem_sdiff.mp (s h)).1,
          fun _ hy hb => (Finset.mem_sdiff.mp (s hb)).2 hy⟩
      · rintro ⟨s,y⟩ x hx
        exact Finset.mem_sdiff.mpr ⟨s hx,fun hy => y hy hx⟩
    by_cases sub : B i ⊆ U <;> by_cases hy : Disjoint Y (B i) <;> simp [eqs,sub,hy,w]

private theorem mean_touch {β : Type} {D : Finset γ} {F : γ → Finset α} {p : γ → ℝ}
    {U : Finset α} {r d : ℝ} (hp : ∀ j ∈ D, 0 ≤ p j) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (deg : ∀ x ∈ U, (1 - r) * d ≤ load D F p x ∧ load D F p x ≤ (1 + r) * d)
    (co : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → joint D F p x y ≤ r * d)
    {A : Finset β} {B : β → Finset α} {w : β → ℝ} {k : ℕ} (hk : k ≤ 3)
    (atom : ∀ i ∈ A, B i ⊆ U ∧ (B i).card = k ∧ 0 ≤ w i) :
    (∑ i ∈ A, w i) * (k * ((1 - 4*r) * d)) ≤ mean D p (fun j => touch A B w (F j)) ∧
      mean D p (fun j => touch A B w (F j)) ≤ (∑ i ∈ A, w i) * (k * ((1 + r) * d)) := by
  have swap : mean D p (fun j => touch A B w (F j)) = ∑ i ∈ A, w i * touch D F p (B i) := by
    unfold touch
    rw [mean_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : Disjoint (B i) (F j)
    · simp [h,h.symm]
    · have hh : ¬ Disjoint (F j) (B i) := fun r => h r.symm
      simp [h,hh,mul_comm]
  have h (i) (hi : i ∈ A) := touch_bounds hp hr hd deg co (B i) (atom i hi).1
    ((atom i hi).2.1.le.trans hk)
  rw [swap, Finset.sum_mul, Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (atom i hi).2.2
    simpa only [(atom i hi).2.1] using (h i hi).1
  · refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (atom i hi).2.2
    simpa only [(atom i hi).2.1] using (h i hi).2

-- The mean of the next two exponential terms is at most their current sum.
set_option maxHeartbeats 1000000 in
private theorem test_step {v k : ℕ} {R U : Finset α} {f : Finset α → ℝ}
    (h : test v R k f) {C d r eta : ℝ} {t : ℕ}
    (d0 : 0 ≤ d) (dr : d ≤ r) (r1 : r ≤ 1) (la : 0 < eta)
    (hc : (1+(k:ℝ)*d)^t * 32 ≤ C) (c0 : 0 ≤ C)
    (jump : eta * (6*d + 4*(4*(C/v))) ≤ r)
    {D : Finset γ} {F : γ → Finset α} {p : γ → ℝ}
    (hp : ∀ j ∈ D, 0 ≤ p j) (one : ∑ j ∈ D, p j = 1)
    (size : ∀ j ∈ D, F j ⊆ R ∧ (F j).card ≤ 4)
    (deg : ∀ x ∈ U, (1 - r) * d ≤ load D F p x ∧ load D F p x ≤ (1 + r) * d)
    (co : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → joint D F p x y ≤ r * d)
    (ok : |score k f d t U - f R| < r) :
    mean D p (fun j => alarm eta ((1+200*d)*r) (score k f d (t+1) (U \ F j) - f R))
      ≤ alarm eta r (score k f d t U - f R) := by
  obtain ⟨β,A,B,w,atoms,bnd,total,upd⟩ := score_atoms (U:=U) h d0 hc
  have wp : ∀ i ∈ A, 0 ≤ w i := fun i hi => (atoms i hi).2.2
  have z0 : 0 ≤ score k f d t U := by rw [total]; exact Finset.sum_nonneg wp
  have z2 : score k f d t U ≤ 2 := by linarith only [(abs_lt.mp ok).2,h.2.1,r1]
  have avg := mean_touch hp (d0.trans dr) d0 deg co h.1 atoms
  rw [← total] at avg
  refine alarm_step hp one (d0.trans dr) r1 d0 dr (Nat.cast_nonneg k)
    (by exact_mod_cast h.1) z0 z2 ?_ la.le ?_ avg.1 avg.2 (fun j => upd (F j))
  · intro j _
    unfold touch
    apply Finset.sum_nonneg
    intro i hi
    split
    · exact le_rfl
    · exact wp i hi
  · intro j hj
    have lim : touch A B w (F j) ≤ 4*(C/v) := by
      apply (touch_upper wp (F j)).trans
      calc
        _ ≤ ∑ _x ∈ F j, C/v := Finset.sum_le_sum fun x hx => bnd _ ((size j hj).1 hx)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (size j hj).2) (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left lim (by norm_num : (0:ℝ) ≤ 4))) la.le) jump

-- Leave the root out of the survival condition, even if the root was previously deleted.
private def through (E : Finset γ) (F : γ → Finset α) (w : γ → ℝ)
    (x : α) (U : Finset α) : ℝ :=
  ∑ e ∈ E.filter (fun e => x ∈ F e), if (F e).erase x ⊆ U then w e else 0

private theorem through_load {E : Finset γ} {F : γ → Finset α} {w : γ → ℝ}
    {U : Finset α} {x : α} (hx : x ∈ U) :
    through E F w x U = load (E.filter (fun e => F e ⊆ U)) F w x := by
  unfold through load
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  have er : (F e).erase x ⊆ U ↔ F e ⊆ U := by
    refine ⟨fun sub y hy => ?_,fun h => (Finset.erase_subset _ _).trans h⟩
    by_cases h : y = x
    · exact h.symm ▸ hx
    exact sub (Finset.mem_erase.mpr ⟨h,hy⟩)
  by_cases h : x ∈ F e <;> simp [er,h]

private theorem through_test {E : Finset γ} {F : γ → Finset α} {w : γ → ℝ}
    {R : Finset α} {v : ℕ}
    (fe : ∀ e ∈ E, F e ⊆ R ∧ (F e).card = 4 ∧ 0 ≤ w e)
    (ld : ∀ x ∈ R, load E F w x = 1)
    (co : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → joint E F w x y ≤ (32:ℝ) / v)
    (x : α) (hx : x ∈ R) :
    test v R 3 (through E F w x) ∧ through E F w x R = 1 := by
  have one : through E F w x R = 1 := by
    rw [through_load hx, Finset.filter_true_of_mem (fun e he => (fe e he).1),ld x hx]
  refine ⟨⟨by decide,one.le,γ,E.filter (fun e => x ∈ F e),fun e => (F e).erase x,
    w,?_,?_,fun _ => rfl⟩,one⟩
  · intro i hi
    obtain ⟨hi',mem⟩ := Finset.mem_filter.mp hi
    obtain ⟨sub,card,nonneg⟩ := fe i hi'
    exact ⟨(Finset.erase_subset _ _).trans sub,by rw [Finset.card_erase_of_mem mem,card],
      nonneg⟩
  · intro y hy
    by_cases h : y = x
    · subst y
      simp [load]
      positivity
    have eq : load (E.filter (fun e => x ∈ F e)) (fun e => (F e).erase x) w y =
        joint E F w x y := by
      unfold load joint
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : x ∈ F e <;> simp [h1,h]
    rw [eq]
    exact co x hx y hy (Ne.symm h)

private def fraction (v : ℕ) (A U : Finset α) : ℝ := ((A ∩ U).card : ℝ) / v

private theorem fraction_test {R A : Finset α} {v : ℕ} (pv : 0 < (v:ℝ))
    (sub : A ⊆ R) (size : A.card ≤ v) : test v R 1 (fraction v A) := by
  refine ⟨by decide,?_,α,A,fun y => {y},fun _ => 1/(v:ℝ),?_,?_,?_⟩
  · rw [fraction,Finset.inter_eq_left.mpr sub,div_le_iff₀ pv,one_mul]
    exact_mod_cast size
  · intro y hy
    exact ⟨Finset.singleton_subset_iff.mpr (sub hy),Finset.card_singleton _,by positivity⟩
  · intro x hx
    by_cases h : x ∈ A
    · unfold load
      rw [Finset.sum_eq_single_of_mem x h]
      · simp only [Finset.mem_singleton, if_true]
        exact div_le_div_of_nonneg_right (by norm_num) pv.le
      · intro y _ ne
        simp [Ne.symm ne]
    · have no (y) (hy : y ∈ A) : x ∉ ({y} : Finset α) := by
        simp only [Finset.mem_singleton]
        rintro rfl
        exact h hy
      unfold load
      rw [Finset.sum_eq_zero (fun y hy => if_neg (no y hy))]
      positivity
  · intro U
    simp only [Finset.singleton_subset_iff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have eq : A.filter (· ∈ U) = A ∩ U := by ext; simp
    rw [eq,fraction]
    ring

private def indexK : α ⊕ ι → ℕ := Sum.elim (fun _ => 3) (fun _ => 1)

private def indexF (v : ℕ) (E : Finset γ) (F : γ → Finset α) (w : γ → ℝ)
    (S : ι → Finset α) : α ⊕ ι → Finset α → ℝ :=
  Sum.elim (through E F w) (fun i => fraction v (S i))

private theorem index_test {E : Finset γ} {F : γ → Finset α} {w : γ → ℝ}
    {R : Finset α} {v : ℕ} {X : Finset ι} {S : ι → Finset α}
    (pv : 0 < (v:ℝ)) (tr : ∀ i ∈ X, S i ⊆ R ∧ (S i).card ≤ v)
    (fe : ∀ e ∈ E, F e ⊆ R ∧ (F e).card = 4 ∧ 0 ≤ w e)
    (ld : ∀ x ∈ R, load E F w x = 1)
    (co : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → joint E F w x y ≤ (32:ℝ) / v)
    (j) (hj : j ∈ R.disjSum X) :
    test v R (indexK j) (indexF v E F w S j) := by
  cases j with
  | inl x => exact (through_test fe ld co x (Finset.inl_mem_disjSum.mp hj)).1
  | inr i =>
    obtain ⟨sub,sz⟩ := tr i (Finset.inr_mem_disjSum.mp hj)
    exact fraction_test pv sub sz

private theorem total_le {E : Finset γ} {F : γ → Finset α} {w : γ → ℝ} {U : Finset α}
    (fe : ∀ e ∈ E, F e ⊆ U ∧ (F e).card = 4 ∧ 0 ≤ w e)
    (ld : ∀ x ∈ U, load E F w x ≤ 2) : ∑ e ∈ E, w e ≤ (U.card:ℝ)*2 := by
  calc
    _ ≤ ∑ x ∈ U, load E F w x := by
      unfold load
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun e he => ?_
      obtain ⟨sub,sz,pos⟩ := fe e he
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (F e).card by omega)
      have h (y) (_ : y ∈ U) : 0 ≤ if y ∈ F e then w e else 0 := by split <;> simp [pos]
      simpa only [if_pos hx] using Finset.single_le_sum h (sub hx)
    _ ≤ _ := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum ld)

-- Complete a subprobability vector by adding an outcome with no deletions.
private theorem add_idle (E : Finset γ) (F : γ → Finset α) (p : γ → ℝ)
    (hp : ∀ e ∈ E, 0 ≤ p e) (sum : ∑ e ∈ E, p e ≤ 1) :
    ∃ (D : Finset (Option γ)) (Y : Option γ → Finset α) (q : Option γ → ℝ),
    (∀ j ∈ D, 0 ≤ q j) ∧ (∑ j ∈ D, q j = 1) ∧
    (∀ j ∈ D, Y j = ∅ ∨ ∃ e ∈ E, Y j = F e) ∧
    (∀ x, load D Y q x = load E F p x) ∧
    (∀ x y, joint D Y q x y = joint E F p x y) := by
  let D := insert (none : Option γ) (E.image some)
  let Y := fun j => Option.elim j (∅ : Finset α) F
  let q := fun j => Option.elim j (1 - ∑ e ∈ E, p e) p
  have aux (f : Option γ → ℝ) : ∑ j ∈ D, f j = f none + ∑ e ∈ E, f (some e) := by
    unfold D
    rw [Finset.sum_insert (by simp),Finset.sum_image]
    intro a _ b _ eq
    exact Option.some.inj eq
  have mem (j : Option γ) (hj : j ∈ D) : j = none ∨ ∃ e ∈ E, some e = j :=
    (Finset.mem_insert.mp hj).imp_right Finset.mem_image.mp
  refine ⟨D,Y,q,?_,?_,?_,?_,?_⟩
  · intro j hj
    rcases mem j hj with rfl | ⟨e,he,rfl⟩
    · exact sub_nonneg.mpr sum
    · exact hp _ he
  · rw [aux]
    exact sub_add_cancel _ _
  · intro j hj
    rcases mem j hj with rfl | ⟨e,he,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e,he,rfl⟩
  · intro x
    have no : x ∉ Y none := by simp [Y]
    rw [load,aux,if_neg no,zero_add] <;> rfl
  · intro x y
    have no : ¬ (x ∈ Y none ∧ y ∈ Y none) := by simp [Y]
    rw [joint,aux,if_neg no,zero_add] <;> rfl

-- Choose a live candidate with probability d times its current scaled weight, or do nothing.
private theorem make_kernel {E : Finset γ} {F : γ → Finset α} {w : γ → ℝ}
    {U R : Finset α} {v t : ℕ} {r C d : ℝ}
    (fe : ∀ e ∈ E, F e ⊆ R ∧ (F e).card = 4 ∧ 0 ≤ w e)
    (co : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → joint E F w x y ≤ (32:ℝ) / v)
    (live : ∀ x ∈ U, |score 3 (through E F w x) d t U - 1| < r)
    (ur : U ⊆ R) (size : R.card ≤ 2 * v^2)
    (d0 : 0 ≤ d) (dv : d * (4 * (v:ℝ)^2) = 1) (r1 : r ≤ 1)
    (hc : (1+3*d)^t * 32 ≤ C) (cv : C / v ≤ r) :
    ∃ (D : Finset (Option γ)) (Y : Option γ → Finset α) (q : Option γ → ℝ),
    (∀ j ∈ D, 0 ≤ q j) ∧ (∑ j ∈ D, q j = 1) ∧
    (∀ j ∈ D, Y j = ∅ ∨ ∃ e ∈ E, F e ⊆ U ∧ Y j = F e) ∧
    (∀ j ∈ D, Y j ⊆ R ∧ (Y j).card ≤ 4) ∧
    (∀ x ∈ U, (1 - r) * d ≤ load D Y q x ∧ load D Y q x ≤ (1 + r) * d) ∧
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → joint D Y q x y ≤ r * d) := by
  let N := E.filter (fun e => F e ⊆ U)
  let a := (1 + 3*d)^t
  let g := fun e => a * w e
  let p := fun e => d * g e
  have pa : 0 ≤ a := by unfold a; positivity
  have ng (e) (he : e ∈ N) : F e ⊆ U ∧ (F e).card = 4 ∧ 0 ≤ g e := by
    obtain ⟨he',sub⟩ := Finset.mem_filter.mp he
    exact ⟨sub,(fe e he').2.1,mul_nonneg pa (fe e he').2.2⟩
  have deg (x) (hx : x ∈ U) : 1-r ≤ load N F g x ∧ load N F g x ≤ 1+r := by
    have eq : score 3 (through E F w x) d t U = load N F g x := by
      rw [score,through_load hx]
      simp only [load,N,g,a,Nat.cast_ofNat,Finset.mul_sum,mul_ite,mul_zero]
    have z := abs_lt.mp (live x hx)
    rw [eq] at z
    constructor <;> linarith only [z.1,z.2]
  have tot := total_le ng (fun x hx => (deg x hx).2.trans (by linarith))
  have bound : ∑ e ∈ N, p e ≤ 1 := by
    have uc : (U.card : ℝ) ≤ 2 * (v:ℝ)^2 := by
      exact_mod_cast (Finset.card_le_card ur).trans size
    unfold p
    rw [← Finset.mul_sum, ← dv]
    apply mul_le_mul_of_nonneg_left _ d0
    linarith only [uc, tot]
  obtain ⟨D,Y,q,hq,one,allowed,eqL,eqJ⟩ :=
    add_idle N F p (fun e he => mul_nonneg d0 (ng e he).2.2) bound
  refine ⟨D,Y,q,hq,one,?_,?_,?_,?_⟩
  · intro j hj
    rcases allowed j hj with h | ⟨e,he,hy⟩
    · exact Or.inl h
    obtain ⟨he',sub⟩ := Finset.mem_filter.mp he
    exact Or.inr ⟨e,he',sub,hy⟩
  · intro j hj
    rcases allowed j hj with h | ⟨e,he,hy⟩
    · simp [h]
    rw [hy]
    exact ⟨(ng e he).1.trans ur,(ng e he).2.1.le⟩
  · intro x hx
    have eq : load N F p x = d * load N F g x := by
      simp only [load,p,Finset.mul_sum,mul_ite,mul_zero]
    rw [eqL,eq,mul_comm d]
    exact ⟨mul_le_mul_of_nonneg_right (deg x hx).1 d0,
      mul_le_mul_of_nonneg_right (deg x hx).2 d0⟩
  · intro x hx y hy ne
    have eq : joint N F p x y = d * (a * joint N F w x y) := by
      simp only [joint,p,g,Finset.mul_sum,mul_ite,mul_zero]
    rw [eqJ,eq,mul_comm d]
    apply mul_le_mul_of_nonneg_right _ d0
    calc
      _ ≤ a * joint E F w x y := by
        apply mul_le_mul_of_nonneg_left _ pa
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro e he _
        split
        · exact (fe e he).2.2
        · exact le_rfl
      _ ≤ a * ((32:ℝ) / v) := mul_le_mul_of_nonneg_left (co x (ur hx) y (ur hy) ne) pa
      _ ≤ C / v := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hc (by positivity)
      _ ≤ _ := cv

-- All numerical estimates are uniform over the combinatorial instance and its ambient types.
private structure Plan (v : ℕ) (ε : ℝ) where
  steps : ℕ
  d : ℝ
  C : ℝ
  a : ℝ
  r : ℕ → ℝ
  pv : 0 < (v:ℝ)
  d0 : 0 ≤ d
  dv : d * (4 * (v:ℝ)^2) = 1
  c0 : 0 ≤ C
  pa : 0 < a
  init : 6 * (v:ℝ)^2 < Real.exp (a * r 0)
  limit : 2 ≤ (1+d)^steps * ε
  change : ∀ t, r (t+1) = (1+200*d) * r t
  control : ∀ t ≤ steps, d ≤ r t ∧ r t ≤ 1 ∧ C / v ≤ r t ∧
    a * (6*d + 4*(4*(C/v))) ≤ r t ∧
    ∀ k : ℕ, k ≤ 3 → (1+(k:ℝ)*d)^t * 32 ≤ C

private theorem exp_cube {x : ℝ} (pos : 0 ≤ x) : x^3 ≤ 27 * Real.exp x := by
  have h : x/3 ≤ Real.exp (x/3) := by linarith only [Real.add_one_le_exp (x/3)]
  have eq : Real.exp (x/3)^3 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h' := pow_le_pow_left₀ (by positivity) h 3
  rw [eq] at h'
  linarith only [h']

private theorem build_plan (ε : ℝ) (pos : 0 < ε) :
    ∃ b : ℕ, ∀ v : ℕ, b ≤ v → Nonempty (Plan v ε) := by
  obtain ⟨T,hT⟩ := exists_nat_ge (2 / ε)
  let C := Real.exp (200 * (T:ℝ)) * 32
  have cp : 0 < C := by unfold C; positivity
  have c1 : 1 ≤ C := by
    have z : Real.exp 0 ≤ Real.exp (200*(T:ℝ)) := Real.exp_le_exp.mpr (by positivity)
    rw [Real.exp_zero] at z
    unfold C
    linarith
  let r := 1 / C
  have rp : 0 < r := by unfold r; positivity
  let a := r / (22*C)
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt (max 1 (max (C/r) (162 / (a*r)^3)))
  refine ⟨b,?_⟩
  intro v hv
  have g := hb.trans_le (show (b:ℝ) ≤ v by exact_mod_cast hv)
  obtain ⟨v1,g'⟩ := max_lt_iff.mp g
  obtain ⟨v2,v3⟩ := max_lt_iff.mp g'
  have pv : (0:ℝ) < v := by linarith
  let d := 1 / (4 * (v:ℝ)^2)
  let N := 4 * v^2 * T
  have dp : 0 < d := by unfold d; positivity
  have dv : d * (4 * (v:ℝ)^2) = 1 := by
    unfold d
    exact div_mul_cancel₀ _ (by positivity)
  have nd : (N:ℝ) * d = T := by
    unfold N
    push_cast
    linear_combination (T:ℝ) * dv
  have cv : C/v ≤ r := by
    rw [div_le_iff₀ pv]
    linarith only [(div_lt_iff₀ rp).mp v2]
  have dc : d ≤ C/v := by
    rw [le_div_iff₀ pv]
    apply le_trans _ c1
    calc
      d * v ≤ d * (4 * (v:ℝ)^2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [v1]) dp.le
      _ = _ := dv
  have amp (t : ℕ) (ht : t ≤ N) :
      (1+200*d)^t * 32 ≤ C := by
    unfold C
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ Real.exp (200*d) ^ t := pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (200*d)]) t
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        have t' : (t:ℝ) ≤ N := by exact_mod_cast ht
        linarith only [nd, mul_le_mul_of_nonneg_right t' dp.le]
  refine ⟨⟨N,d,C,a*v,fun t => (1+200*d)^t * r,pv,dp.le,dv,cp.le,
    by positivity,?_,?_,?_,?_⟩⟩
  · rw [pow_zero,one_mul]
    have lt : 162 < (v:ℝ) * (a*r)^3 := (div_lt_iff₀ (by positivity)).mp v3
    have h := exp_cube (show 0 ≤ a * (v:ℝ) * r by positivity)
    linarith only [h,mul_lt_mul_of_pos_right lt (show 0 < (v:ℝ)^2 by positivity)]
  · have h : 1 + (N:ℝ)*d ≤ (1+d)^N := one_add_mul_le_pow (by linarith only [dp] : -2 ≤ d) N
    rw [nd] at h
    exact (div_le_iff₀ pos).mp (hT.trans (by linarith))
  · intro t
    rw [pow_succ',mul_assoc]
  · intro t ht
    have ge : r ≤ (1+200*d)^t * r := by
      exact le_mul_of_one_le_left rp.le (one_le_pow₀ (by linarith))
    refine ⟨(dc.trans cv).trans ge,?_,cv.trans ge,?_,?_⟩
    · change _ * (1/C) ≤ _
      rw [← mul_div_assoc,mul_one,div_le_iff₀ cp]
      linarith only [amp t ht,cp]
    · apply le_trans _ ge
      calc
        _ ≤ a * v * (22*(C/v)) := mul_le_mul_of_nonneg_left (by linarith only [dc])
            (by positivity)
        _ = r := by
          unfold a
          field_simp
    · intro k hk
      apply le_trans _ (amp t ht)
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      apply pow_le_pow_left₀ (by positivity)
      have k' : (k:ℝ) ≤ 3 := by exact_mod_cast hk
      linarith only [mul_le_mul_of_nonneg_right k' dp.le,dp]

-- Sum the two-sided exponential bounds over resources and tracked sets.
private def potential {v : ℕ} {ε : ℝ} (P : Plan v ε)
    (J : Finset ι) (k : ι → ℕ) (f : ι → Finset α → ℝ) (R : Finset α)
    (t : ℕ) (U : Finset α) : ℝ :=
  ∑ i ∈ J, alarm P.a (P.r t) (score (k i) (f i) P.d t U - f i R)

set_option maxHeartbeats 1000000 in
private theorem start_potential {v : ℕ} {ε : ℝ} (P : Plan v ε)
    {J : Finset ι} (size : J.card ≤ 3*v^2) (k : ι → ℕ) (f : ι → Finset α → ℝ)
    (R : Finset α) : potential P J k f R 0 R < 1 := by
  have h : (J.card : ℝ) ≤ 3 * (v:ℝ)^2 := by exact_mod_cast size
  unfold potential
  simp only [score,pow_zero,one_mul,sub_self,alarm,neg_zero,zero_sub,mul_neg,
    Real.exp_neg,Finset.sum_const,nsmul_eq_mul]
  have eq (x : ℝ) : (J.card : ℝ) * (x⁻¹ + x⁻¹) = (2*(J.card:ℝ)) / x := by
    rw [div_eq_mul_inv]
    ring
  rw [eq,div_lt_iff₀ (Real.exp_pos _)]
  linarith only [h,P.init]

private theorem potential_controls {v t : ℕ} {ε : ℝ} {P : Plan v ε}
    {J : Finset ι} {k : ι → ℕ} {f : ι → Finset α → ℝ} {R U : Finset α}
    (h : potential P J k f R t U < 1) (i) (hi : i ∈ J) :
    |score (k i) (f i) P.d t U - f i R| < P.r t := by
  apply alarm_small P.pa
  refine lt_of_le_of_lt ?_ h
  unfold potential
  apply Finset.single_le_sum _ hi
  intro j _
  unfold alarm
  positivity

set_option maxHeartbeats 1000000 in
private theorem potential_next {v t : ℕ} {ε : ℝ} {P : Plan v ε}
    {J : Finset ι} {k : ι → ℕ} {f : ι → Finset α → ℝ} {R U : Finset α}
    (tests : ∀ i ∈ J, test v R (k i) (f i)) (ht : t ≤ P.steps)
    (h : potential P J k f R t U < 1)
    {D : Finset γ} {Y : γ → Finset α} {p : γ → ℝ}
    (hp : ∀ j ∈ D, 0 ≤ p j) (one : ∑ j ∈ D, p j = 1)
    (size : ∀ j ∈ D, Y j ⊆ R ∧ (Y j).card ≤ 4)
    (deg : ∀ x ∈ U, (1 - P.r t) * P.d ≤ load D Y p x ∧
      load D Y p x ≤ (1 + P.r t) * P.d)
    (co : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → joint D Y p x y ≤ P.r t * P.d) :
    ∃ j ∈ D, potential P J k f R (t+1) (U \ Y j) < 1 := by
  obtain ⟨dr,r1,_,jump,hc⟩ := P.control t ht
  have m : mean D p (fun j => potential P J k f R (t+1) (U \ Y j)) ≤
      potential P J k f R t U := by
    unfold potential
    rw [mean_sum,P.change]
    refine Finset.sum_le_sum fun i hi => ?_
    have a := tests i hi
    exact test_step a P.d0 dr r1 P.pa (hc _ a.1) P.c0 jump hp one size deg co
      (potential_controls h i hi)
  obtain ⟨j,hj,b⟩ := mean_choice hp one m
  exact ⟨j,hj,b.trans_lt h⟩

private def separated (F : γ → Finset α) (M : Finset γ) :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ x ∈ F e, x ∈ F f → e = f

private theorem extend_sep {E M : Finset γ} {F : γ → Finset α} {R Y : Finset α}
    (me : M ⊆ E) (s : separated F M)
    (h : Y = ∅ ∨ ∃ e ∈ E, F e ⊆ R \ M.biUnion F ∧ Y = F e) :
    ∃ M' ⊆ E, separated F M' ∧ R \ M'.biUnion F = (R \ M.biUnion F) \ Y := by
  rcases h with rfl | ⟨e,he,sub,rfl⟩
  · exact ⟨M,me,s,by simp⟩
  refine ⟨insert e M,Finset.insert_subset_iff.mpr ⟨he,me⟩,?_,?_⟩
  · have ex (f) (hf : f ∈ M) (x) (hx : x ∈ F e) (hy : x ∈ F f) : False :=
      (Finset.mem_sdiff.mp (sub hx)).2 (Finset.mem_biUnion.mpr ⟨f,hf,hy⟩)
    intro a ha b hb x hx hy
    rcases Finset.mem_insert.mp ha with rfl | h1 <;>
      rcases Finset.mem_insert.mp hb with rfl | h2
    · rfl
    · exact (ex _ h2 x hx hy).elim
    · exact (ex _ h1 x hy hx).elim
    · exact s a h1 b h2 x hx hy
  · rw [Finset.biUnion_insert]
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto

-- At each step take an outcome keeping the potential below one and extend the matching.
private theorem pack4_proof : Pack4 := by
  intro ε pos
  obtain ⟨b,plan⟩ := build_plan ε pos
  refine ⟨b,?_⟩
  intro α γ ι inst v R E F w X S big size xsize tr fe ld co
  obtain ⟨P⟩ := plan v big
  let J := R.disjSum X
  let k : α ⊕ ι → ℕ := indexK
  let f := indexF v E F w S
  have ts : ∀ i ∈ J, test v R (k i) (f i) := index_test P.pv tr fe ld co
  have js : J.card ≤ 3*v^2 := by
    unfold J
    rw [Finset.card_disjSum]
    have hv : 0 < v := by exact_mod_cast P.pv
    have vv : v ≤ v^2 := by nlinarith
    omega
  have run (t : ℕ) (ht : t ≤ P.steps) :
      ∃ M ⊆ E, separated F M ∧ potential P J k f R t (R \ M.biUnion F) < 1 := by
    induction t with
    | zero =>
      exact ⟨∅,Finset.empty_subset _,by simp [separated],
        by simpa using start_potential P js k f R⟩
    | succ t ih =>
      have ht' : t ≤ P.steps := by omega
      obtain ⟨M,me,s,h⟩ := ih ht'
      let U := R \ M.biUnion F
      have ur : U ⊆ R := Finset.sdiff_subset
      have live (x) (hx : x ∈ U) :
          |score 3 (through E F w x) P.d t U - 1| < P.r t := by
        have hj : Sum.inl x ∈ J := Finset.inl_mem_disjSum.mpr (ur hx)
        have a := potential_controls h _ hj
        change |score 3 (through E F w x) P.d t U - through E F w x R| < P.r t at a
        rwa [(through_test fe ld co x (ur hx)).2] at a
      obtain ⟨_,r1,cv,_,hc⟩ := P.control t ht'
      have h3 : (1+3*P.d)^t * 32 ≤ P.C := by simpa using hc 3 le_rfl
      obtain ⟨D,Y,q,hq,one,allowed,ys,deg,codeg⟩ :=
        make_kernel fe co live ur size P.d0 P.dv r1 h3 cv
      obtain ⟨j,hj,h'⟩ := potential_next ts ht' h hq one ys deg codeg
      obtain ⟨M',me',s',eq⟩ := extend_sep me s (allowed j hj)
      exact ⟨M',me',s',by rw [eq]; exact h'⟩
  obtain ⟨M,me,s,h⟩ := run P.steps le_rfl
  refine ⟨M,me,s,?_⟩
  intro i hi
  let U := R \ M.biUnion F
  have hj : Sum.inr i ∈ J := Finset.inr_mem_disjSum.mpr hi
  have a := (abs_lt.mp (potential_controls h _ hj)).2
  have z := (ts _ hj).2.1
  have r1 := (P.control P.steps le_rfl).2.1
  have fin : score 1 (fraction v (S i)) P.d P.steps U ≤ 2 := by
    change score 1 (fraction v (S i)) P.d P.steps U - fraction v (S i) R < P.r P.steps at a
    change fraction v (S i) R ≤ 1 at z
    linarith only [r1,a,z]
  have eq : S i ∩ U = S i \ M.biUnion F := by
    ext x
    have sub := (tr i hi).1
    simp only [U,Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  rw [score, Nat.cast_one, one_mul] at fin
  have base : 0 < 1+P.d := by linarith only [P.d0]
  have bnd := le_of_mul_le_mul_left (fin.trans P.limit) (pow_pos base P.steps)
  rwa [fraction,eq,div_le_iff₀ P.pv] at bnd

end

theorem nibble : Nibble := by
  exact nibble_of_pack pack4_proof


/- Assign the two slots of each color to the points by an equivalence.
   A switch below changes the assignment at only four colors. -/
private def rbSet {X : Type} [Fintype X] (P : X → Prop) : Finset X :=
  Finset.univ.filter P

private theorem rbMem {X : Type} [Fintype X] {P : X → Prop} {x : X} :
    x ∈ rbSet P ↔ P x := by
  simp [rbSet]

private theorem rbReindex {X Y : Type} [Fintype X] [Fintype Y]
    (f : X ≃ Y) (P : Y → Prop) :
    (rbSet (fun x => P (f x))).card = (rbSet P).card := by
  simp only [rbSet, Finset.card_filter]
  exact Equiv.sum_comp f (fun y => if P y then (1 : ℕ) else 0)

private theorem rbAverage {X : Type} [Fintype X] [Nonempty X] (P : X → X → Prop)
    (b : ℕ) (h : ∀ t, b < 2 * (rbSet (fun w => P w t)).card) :
    ∃ w, b < 2 * (rbSet (P w)).card := by
  have he : (∑ t, (rbSet (fun w => P w t)).card) =
      ∑ w, (rbSet (P w)).card := by
    simp only [rbSet, Finset.card_filter]
    exact Finset.sum_comm
  have hlt : (∑ _t : X, b) < ∑ t, 2 * (rbSet (fun w => P w t)).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => h t)
  rw [← Finset.mul_sum, he, Finset.mul_sum] at hlt
  obtain ⟨w, _, hw⟩ := Finset.exists_lt_of_sum_lt hlt
  exact ⟨w, hw⟩

private def rbFlip {C : Type} : (C × Bool) ≃ (C × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

private theorem rbRemove {C : Type} [Fintype C] (c : C) (Q : C × Bool → Prop)
    (h : Fintype.card (C × Bool) + 10 < 2 * (rbSet Q).card) :
    Fintype.card (C × Bool) + 6 <
      2 * (rbSet (fun w : C × Bool => w.1 ≠ c ∧ Q w)).card := by
  let D := rbSet (fun w : C × Bool => w.1 ≠ c ∧ Q w)
  let B := ({c} : Finset C) ×ˢ (Finset.univ : Finset Bool)
  have hb : B.card = 2 := by simp [B]
  have hs : rbSet Q ⊆ D ∪ B := by
    intro w hw
    by_cases hc : w.1 = c
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr hc, Finset.mem_univ _⟩)
    exact Finset.mem_union_left _ (rbMem.mpr ⟨hc, rbMem.mp hw⟩)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le D B)
  change Fintype.card (C × Bool) + 6 < 2 * D.card
  omega

private theorem rbMeet {C : Type} [Fintype C] (c d e : C) (P Q : C × Bool → Prop)
    (hp : Fintype.card (C × Bool) + 6 < 2 * (rbSet P).card)
    (hq : Fintype.card (C × Bool) + 6 < 2 * (rbSet Q).card) :
    ∃ a : C × Bool, a.1 ≠ c ∧ a.1 ≠ d ∧ a.1 ≠ e ∧ P a ∧ Q a := by
  let I : Finset C := {c,d,e}
  have hi : I.card ≤ 3 := by
    have hde := Finset.card_insert_le d ({e} : Finset C)
    have hc := Finset.card_insert_le c ({d,e} : Finset C)
    rw [Finset.card_singleton] at hde
    unfold I
    omega
  let B := I ×ˢ (Finset.univ : Finset Bool)
  have hb : B.card ≤ 6 := by
    simp only [B, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    omega
  have hcard := Finset.card_union_add_card_inter (rbSet P) (rbSet Q)
  have hu := Finset.card_le_univ (rbSet P ∪ rbSet Q)
  by_contra hn
  have hs : rbSet P ∩ rbSet Q ⊆ B := by
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
    apply Finset.mem_product.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    by_contra h
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact hn ⟨a, h.1, h.2.1, h.2.2, rbMem.mp ha₁, rbMem.mp ha₂⟩
  have hle := Finset.card_le_card hs
  omega

private def rbHit {C V : Type} (R : C → V → V → Prop)
    (f : (C × Bool) ≃ V) (i : C) : Prop :=
  R i (f (i, false)) (f (i, true))

private theorem rbOrient {C V : Type} {R : C → V → V → Prop}
    (sym : ∀ i x y, R i x y → R i y x)
    (f : (C × Bool) ≃ V) (i : C) (u : Bool)
    (h : R i (f (i, u)) (f (i, !u))) : rbHit R f i := by
  cases u
  · exact h
  · exact sym _ _ _ h

private theorem rbSwap {X : Type} [DecidableEq X] (x y z : X) :
    Equiv.swap x y z = if z = x then y else if z = y then x else z := by
  by_cases hx : z = x
  · rw [if_pos hx, hx, Equiv.swap_apply_left]
  rw [if_neg hx]
  by_cases hy : z = y
  · rw [if_pos hy, hy, Equiv.swap_apply_right]
  rw [if_neg hy, Equiv.swap_apply_of_ne_of_ne hx hy]

/- The bad color c takes the first end of i. The other end goes to j,
   the displaced end of j goes to l, and i takes the two remaining ends. -/
set_option maxHeartbeats 800000 in
private theorem rbSwitch {C V : Type} [Fintype C] {R : C → V → V → Prop}
    (sym : ∀ i x y, R i x y → R i y x) (f : (C × Bool) ≃ V)
    (c j i l : C) (u v z : Bool)
    (hj : j ≠ c) (hi : i ≠ c) (hij : i ≠ j)
    (hl : l ≠ c) (hlj : l ≠ j) (hli : l ≠ i)
    (bad : ¬ rbHit R f c)
    (ec : R c (f (c, false)) (f (i, v)))
    (ej : R j (f (j, !u)) (f (i, !v)))
    (ei : R i (f (c, true)) (f (l, z)))
    (el : R l (f (j, u)) (f (l, !z))) :
    ∃ g : (C × Bool) ≃ V, (rbSet (rbHit R f)).card < (rbSet (rbHit R g)).card := by
  let g := (Equiv.swap (i, !v) (l, z)).trans
    ((Equiv.swap (i, !v) (j, u)).trans ((Equiv.swap (c, true) (i, v)).trans f))
  have bn (b : Bool) : b ≠ (!b) := by cases b <;> decide
  have nb (b : Bool) : (!b) ≠ b := (bn b).symm
  have gc : rbHit R g c := by
    simpa [rbHit, g, rbSwap, hi.symm, hj.symm, hl.symm] using ec
  have gj : rbHit R g j := by
    apply rbOrient sym g j u
    simpa [g, rbSwap, hij.symm, hlj.symm, nb, hj, hi] using sym _ _ _ ej
  have gi : rbHit R g i := by
    apply rbOrient sym g i v
    simpa [g, rbSwap, hi, hij, hli.symm, hl, hlj, hli, bn] using ei
  have gl : rbHit R g l := by
    apply rbOrient sym g l z
    simpa [g, rbSwap, hli, hlj, hl, hj, hij.symm, nb] using el
  refine ⟨g, Finset.card_lt_card ⟨?_, ?_⟩⟩
  · intro k hk
    apply rbMem.mpr
    by_cases kc : k = c
    · exact kc.symm ▸ gc
    by_cases kj : k = j
    · exact kj.symm ▸ gj
    by_cases ki : k = i
    · exact ki.symm ▸ gi
    by_cases kl : k = l
    · exact kl.symm ▸ gl
    simpa [rbHit, g, rbSwap, kc, kj, ki, kl] using (rbMem.mp hk)
  · intro hs
    exact bad (rbMem.mp (hs (rbMem.mpr gc)))

/- A slot w can go into slot t's color if its point sees t's partner
   in that color. Each column t has high degree even excluding color c.
   Choose a row w of high degree, then choose i and l by intersection. -/
private theorem rbOne {C V : Type} [Fintype C] [Fintype V]
    (e : (C × Bool) ≃ V) (R : C → V → V → Prop)
    (sym : ∀ i x y, R i x y → R i y x)
    (degR : ∀ i x, Fintype.card V + 10 < 2 * (rbSet (R i x)).card) :
    ∃ f : (C × Bool) ≃ V, ∀ i, rbHit R f i := by
  obtain ⟨f, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset ((C × Bool) ≃ V)) (fun g => (rbSet (rbHit R g)).card)
    ⟨e, Finset.mem_univ _⟩
  refine ⟨f, ?_⟩
  intro c
  by_contra bad
  let _ : Nonempty (C × Bool) := ⟨(c, false)⟩
  have hd (i : C) (x : V) (g : (C × Bool) ≃ V) :
      Fintype.card (C × Bool) + 10 < 2 * (rbSet (fun a => R i x (g a))).card := by
    rw [rbReindex g (R i x), Fintype.card_congr g]
    exact degR i x
  have hd' (i : C) (x : V) (g : (C × Bool) ≃ V) :
      Fintype.card (C × Bool) + 6 < 2 * (rbSet (fun a => R i x (g a))).card :=
    lt_trans (by omega) (hd i x g)
  let P := fun w t : C × Bool => w.1 ≠ c ∧ R t.1 (f (rbFlip t)) (f w)
  have hc (t : C × Bool) : Fintype.card (C × Bool) + 6 <
      2 * (rbSet (fun w => P w t)).card :=
    rbRemove c _ (hd t.1 (f (rbFlip t)) f)
  obtain ⟨w, hw⟩ := rbAverage P _ hc
  have hj : w.1 ≠ c := by
    have hpos : 0 < (rbSet (P w)).card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    exact (rbMem.mp ht).1
  obtain ⟨a, ha, haw, _, ec, ej⟩ := rbMeet c w.1 c _ _
    (hd' c (f (c, false)) f) (hd' w.1 (f (rbFlip w)) (rbFlip.trans f))
  obtain ⟨t, ht, htw, hta, ei, hwt⟩ := rbMeet c w.1 a.1 _ _
    (hd' a.1 (f (c, true)) f) hw
  have el := sym _ _ _ hwt.2
  obtain ⟨g, hg⟩ := rbSwitch sym f c w.1 a.1 t.1 w.2 a.2 t.2
    hj ha haw ht htw hta bad ec ej ei el
  exact (not_lt_of_ge (hmax g (Finset.mem_univ _))) hg

private def rbMate {C V : Type} (f : (C × Bool) ≃ V) (x : V) : V :=
  f (rbFlip (f.symm x))

private theorem rbMateAt {C V : Type} (f : (C × Bool) ≃ V) (i : C) (u : Bool) :
    rbMate f (f (i,u)) = f (i,!u) := by
  unfold rbMate
  rw [Equiv.symm_apply_apply]
  rfl

private theorem rbMateInv {C V : Type} (f : (C × Bool) ≃ V) (x : V) :
    rbMate f (rbMate f x) = x := by
  obtain ⟨⟨i, u⟩, rfl⟩ := f.surjective x
  rw [rbMateAt, rbMateAt, Bool.not_not]

private theorem rbMany {C V : Type} [Fintype C] [Fintype V]
    (e : (C × Bool) ≃ V) (R : C → V → V → Prop)
    (sym : ∀ i x y, R i x y → R i y x)
    (degR : ∀ i x, 3 * Fintype.card V ≤ 5 * (rbSet (R i x)).card)
    (big : 100 ≤ Fintype.card V) (k : ℕ) (bound : 40 * k ≤ Fintype.card V + 39) :
    ∃ F : Fin k → (C × Bool) ≃ V, (∀ p i, rbHit R (F p) i) ∧
      ∀ p q, p ≠ q → ∀ x, rbMate (F p) x ≠ rbMate (F q) x := by
  induction k with
  | zero =>
    exact ⟨fun _ => e, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
  | succ k ih =>
    obtain ⟨F, old, sep⟩ := ih (by omega)
    let Q := fun i x y => R i x y ∧ ∀ p, y ≠ rbMate (F p) x
    have sq (i : C) (x y : V) (h : Q i x y) : Q i y x := by
      refine ⟨sym i _ _ h.1, ?_⟩
      intro p hp
      apply h.2 p
      rw [hp, rbMateInv]
    have dq (i : C) (x : V) :
        Fintype.card V + 10 < 2 * (rbSet (Q i x)).card := by
      let D := Finset.univ.image (fun p => rbMate (F p) x)
      have hd : D.card ≤ k := by
        unfold D
        exact (Finset.card_image_le).trans (by simp)
      have hs : rbSet (R i x) ⊆ rbSet (Q i x) ∪ D := by
        intro y hy
        by_cases h : y ∈ D
        · exact Finset.mem_union_right _ h
        apply Finset.mem_union_left
        apply rbMem.mpr
        exact ⟨rbMem.mp hy, fun p heq => h (Finset.mem_image.mpr
          ⟨p, Finset.mem_univ _, heq.symm⟩)⟩
      have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      have hr := degR i x
      omega
    obtain ⟨f, good⟩ := rbOne e Q sq dq
    have fresh (p : Fin k) (x : V) : rbMate f x ≠ rbMate (F p) x := by
      obtain ⟨⟨i, u⟩, rfl⟩ := f.surjective x
      rw [rbMateAt]
      have h : Q i (f (i, false)) (f (i, true)) := good i
      cases u
      · exact h.2 p
      · exact (sq i _ _ h).2 p
    refine ⟨Fin.cons f F, ?_, ?_⟩
    · intro p
      cases p using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact fun i => (show Q i _ _ from good i).1
      | succ p =>
        rw [Fin.cons_succ]
        exact old p
    intro p q hpq x
    cases p using Fin.cases with
    | zero =>
      cases q using Fin.cases with
      | zero => exact (hpq rfl).elim
      | succ q =>
        rw [Fin.cons_zero, Fin.cons_succ]
        exact fresh q x
    | succ p =>
      cases q using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, Fin.cons_succ]
        exact (fresh p x).symm
      | succ q =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact sep p q (fun heq => hpq (congrArg Fin.succ heq)) x

private theorem rbDegree {S : Points n} {G : Graph n} (h : G ⊆ pairs S) (x : ↥S) :
    deg G x.val ≤ (rbSet (fun y : ↥S => ({x.val, y.val} : Points n) ∈ G)).card := by
  let N := rbSet (fun y : ↥S => ({x.val, y.val} : Points n) ∈ G)
  let edge := fun y : ↥S => ({x.val, y.val} : Points n)
  have sub : G.filter (x.val ∈ ·) ⊆ N.image edge := by
    intro e he
    obtain ⟨eg, xe⟩ := Finset.mem_filter.mp he
    obtain ⟨es, ce⟩ := Finset.mem_powersetCard.mp (h eg)
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp ce
    have hm : x.val = u ∨ x.val = v := by simpa using xe
    rcases hm with hu | hv
    · subst u
      let y : ↥S := ⟨v, es (by simp)⟩
      exact Finset.mem_image.mpr ⟨y, rbMem.mpr eg, rfl⟩
    · subst v
      let y : ↥S := ⟨u, es (by simp)⟩
      have eq : edge y = ({u, x.val} : Points n) := Finset.pair_comm _ _
      exact Finset.mem_image.mpr ⟨y, rbMem.mpr (show edge y ∈ G by rw [eq]; exact eg), eq⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

private def rbEdge {S : Points n} {A : Colors n} (f : (↥A × Bool) ≃ ↥S)
    (i : ↥A) : Points n := {(f (i, false)).val, (f (i, true)).val}

private theorem rbCover {S : Points n} {A : Colors n}
    (f : (↥A × Bool) ≃ ↥S) (x : ↥S) (i : ↥A) :
    x.val ∈ rbEdge f i ↔ (f.symm x).1 = i := by
  obtain ⟨⟨j, u⟩, rfl⟩ := f.surjective x
  rw [Equiv.symm_apply_apply]
  cases u <;> simp [rbEdge, f.injective.eq_iff]

private theorem rbDisjoint {S : Points n} {A : Colors n}
    (f g : (↥A × Bool) ≃ ↥S) (sep : ∀ x, rbMate f x ≠ rbMate g x)
    (i h : ↥A) : rbEdge f i ≠ rbEdge g h := by
  intro he
  have mem (b : Bool) : (f (i,b)).val ∈ rbEdge g h := by
    rw [← he]
    cases b <;> simp [rbEdge]
  have eq (b : Bool) : (g.symm (f (i,b))).1 = h :=
    (rbCover g _ h).mp (mem b)
  let a := fun b => (g.symm (f (i,b))).2
  have ha (b : Bool) : f (i,b) = g (h, a b) := by
    change f (i,b) = g (h, (g.symm (f (i,b))).2)
    rw [← eq b]
    exact (g.apply_symm_apply _).symm
  have ne : a true ≠ a false := by
    intro e
    have heq : f (i,true) = f (i,false) := by rw [ha true, ha false, e]
    have := f.injective heq
    simp at this
  have hf : a true = (!a false) := by
    revert ne
    cases a true <;> cases a false <;> simp
  apply sep (f (i,false))
  rw [rbMateAt]
  change f (i,true) = rbMate g (f (i,false))
  rw [ha true, ha false, rbMateAt, hf]

theorem rainbow : Rainbow := by
  refine ⟨100, ?_⟩
  intro m S A E big size data
  let R := fun (i : ↥A) (x y : ↥S) => ({x.val,y.val} : Points m) ∈ E i.val
  have sym (i : ↥A) (x y : ↥S) : R i x y → R i y x := by
    unfold R
    rw [Finset.pair_comm]
    exact id
  have cardS : Fintype.card ↥S = S.card := Fintype.card_coe _
  have sz : Fintype.card (↥A × Bool) = Fintype.card ↥S := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, cardS, size, Nat.mul_comm]
  let e := Fintype.equivOfCardEq sz
  have hd (i : ↥A) (x : ↥S) : 3 * Fintype.card ↥S ≤ 5 * (rbSet (R i x)).card := by
    obtain ⟨sub, bound⟩ := data i.val i.property
    rw [cardS]
    exact (bound x.val x.property).trans (Nat.mul_le_mul_left 5 (rbDegree sub x))
  let k := (S.card + 39) / 40
  obtain ⟨F, allowed, sep⟩ := rbMany e R sym hd (by omega) k (by unfold k; omega)
  let T := fun (p : Fin k) (i : Hue m) =>
    if hi : i ∈ A then rbEdge (F p) ⟨i, hi⟩ else ∅
  have atA (p : Fin k) (i : Hue m) (hi : i ∈ A) :
      T p i = rbEdge (F p) ⟨i, hi⟩ := by simp [T, hi]
  refine ⟨k, by unfold k; omega, by unfold k; omega, T, ?_, ?_, ?_⟩
  · intro p i hi
    rw [atA p i hi]
    exact allowed p ⟨i, hi⟩
  · intro p x hx
    let y : ↥S := ⟨x,hx⟩
    let i := ((F p).symm y).1
    refine ⟨i.val, ⟨i.property, ?_⟩, ?_⟩
    · rw [atA p i.val i.property]
      exact (rbCover (F p) y i).mpr rfl
    · rintro h ⟨hh, hm⟩
      rw [atA p h hh] at hm
      exact congrArg Subtype.val ((rbCover (F p) y ⟨h, hh⟩).mp hm).symm
  · intro p q ne i hi h hh
    rw [atA p i hi, atA q h hh]
    exact rbDisjoint (F p) (F q) (sep p q ne) _ _

/- All neighborhoods below are sets of points, with both orientations of an edge read through its two-element finset. The stronger target_pk011 also records inclusion of the unused colors in the current palette. -/
private def nb (G : Graph n) (x : Fin n) : Points n :=
  Finset.univ.filter (fun y => x ≠ y ∧ ({x,y} : Points n) ∈ G)

private theorem nb_mem {G : Graph n} {x y : Fin n} :
    y ∈ nb G x ↔ x ≠ y ∧ ({x,y} : Points n) ∈ G := by simp [nb]

private theorem pair_mem {U : Points n} {x y : Fin n} :
    ({x,y} : Points n) ∈ pairs U ↔ x ∈ U ∧ y ∈ U ∧ x ≠ y := by
  by_cases h : x = y <;> simp [pairs, Finset.mem_powersetCard, h, Finset.insert_subset_iff, Finset.singleton_subset_iff]

private theorem unpack {V : Points n} {e : Points n} (he : e ∈ pairs V) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ e = {x,y} := by
  obtain ⟨sub, c⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨x,y,h,rfl⟩ := Finset.card_eq_two.mp c
  exact ⟨x,sub (by simp),y,sub (by simp),h,rfl⟩

private theorem nb_deg {V : Points n} {G : Graph n} (g : G ⊆ pairs V) (x : Fin n) :
    (nb G x).card = deg G x := by
  unfold deg
  apply Finset.card_bij (fun y _ => ({x,y} : Points n))
  · intro y hy
    exact Finset.mem_filter.mpr ⟨(nb_mem.mp hy).2, by simp⟩
  · intro y hy z hz eq
    have := show y ∈ ({x,z} : Points n) by rw [← eq]; simp
    simpa [Ne.symm (nb_mem.mp hy).1] using this
  · intro e he
    obtain ⟨eg, xe⟩ := Finset.mem_filter.mp he
    obtain ⟨y, _, z, _, yz, rfl⟩ := unpack (g eg)
    simp only [Finset.mem_insert, Finset.mem_singleton] at xe
    rcases xe with rfl | rfl
    · exact ⟨z, nb_mem.mpr ⟨yz,eg⟩, rfl⟩
    · rw [Finset.pair_comm] at eg
      exact ⟨y, nb_mem.mpr ⟨yz.symm,eg⟩, Finset.pair_comm _ _⟩

private theorem deg_pairs {V : Points n} {x : Fin n} (hx : x ∈ V) :
    deg (pairs V) x + 1 = V.card := by
  rw [← nb_deg (Finset.Subset.refl _) x]
  have e : nb (pairs V) x = V.erase x := by
    ext y
    simp [nb_mem, pair_mem, hx, ne_comm, and_comm]
  rw [e, Finset.card_erase_add_one hx]

private theorem deg_out {V : Points n} {G : Graph n} (g : G ⊆ pairs V)
    {x : Fin n} (hx : x ∉ V) : deg G x = 0 := by
  rw [← nb_deg g x]
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_iff_forall_notMem.mpr fun _ h =>
    hx (pair_mem.mp (g (nb_mem.mp h).2)).1

private theorem deg_mono {G L : Graph n} (h : G ⊆ L) (x : Fin n) :
    deg G x ≤ deg L x :=
  Finset.card_le_card (fun _ he =>
    Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩)

private theorem deg_sub {G L : Graph n} (h : L ⊆ G) (x : Fin n) :
    deg (G \ L) x + deg L x = deg G x := by
  have eq : (G \ L).filter (x ∈ ·) = G.filter (x ∈ ·) \ L.filter (x ∈ ·) := by
    ext; simp; tauto
  unfold deg
  have sub : L.filter (x ∈ ·) ⊆ G.filter (x ∈ ·) :=
    fun _ he => Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
  rw [eq,Finset.card_sdiff_of_subset sub]
  exact Nat.sub_add_cancel (Finset.card_le_card sub)

private theorem deg_union (G L : Graph n) (x : Fin n) :
    deg (G ∪ L) x ≤ deg G x + deg L x := by
  unfold deg
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

private theorem deg_card (G : Graph n) (x : Fin n) : deg G x ≤ G.card :=
  Finset.card_filter_le _ _

private theorem incidence (X : Points n) (G : Graph n) :
    ∑ x ∈ X, deg G x = ∑ e ∈ G, (e ∩ X).card := by
  have h : ∀ x, deg G x = ∑ e ∈ G, if x ∈ e then 1 else 0 := by
    intro x
    simp [deg]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have eq : X.filter (· ∈ e) = e ∩ X := by ext; simp [and_comm]
  rw [← Finset.sum_filter,eq]
  simp

private theorem handshake {V : Points n} {G : Graph n} (g : G ⊆ pairs V) :
    ∑ x ∈ V, deg G x = 2 * G.card := by
  have h : ∀ e ∈ G, (e ∩ V).card = 2 := by
    intro e he
    obtain ⟨s,c⟩ := Finset.mem_powersetCard.mp (g he)
    rw [Finset.inter_eq_left.mpr s, c]
  rw [incidence, Finset.sum_congr rfl h]
  simp [mul_comm]

private theorem few_edges {V : Points n} {G : Graph n} {r : ℝ}
    (g : G ⊆ pairs V) (h : ∀ x ∈ V, (deg G x : ℝ) ≤ r) :
    2 * (G.card : ℝ) ≤ V.card * r := by
  have a := Finset.sum_le_sum h
  rw [← Nat.cast_sum, handshake g] at a
  simpa using a

private theorem card_pairs (U : Points n) :
    2 * (pairs U).card + U.card = U.card * U.card := by
  calc
    _ = ∑ x ∈ U, (deg (pairs U) x + 1) := by
      rw [Finset.sum_add_distrib, handshake (Finset.Subset.refl _)]
      simp
    _ = ∑ _ ∈ U, U.card := Finset.sum_congr rfl fun _ hx => deg_pairs hx
    _ = _ := by simp

private theorem pair_quota (U : Points n) : (pairs U).card / 3 = quota U.card := by
  have h : 2 * (pairs U).card = U.card * (U.card - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have := card_pairs U
    omega
  unfold quota
  rw [← h]
  omega

set_option maxHeartbeats 1800000 in
private theorem tile_valid {H : SystemH n} {G : Graph n} {A : Colors n} {V : Points n}
    (u : uniform H) (g : G ⊆ pairs V) (t : tiles H G A) : valid V G A := by
  obtain ⟨T,ok,cov⟩ := t
  have eq : G = A.biUnion (fun i => pairs (T i)) := by
    ext e
    constructor
    · intro he
      have ec := (Finset.mem_powersetCard.mp (g he)).2
      obtain ⟨i,⟨hi,s⟩,_⟩ := (cov e ec).2 he
      exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_powersetCard.mpr ⟨s,ec⟩⟩
    · intro he
      obtain ⟨i,hi,p⟩ := Finset.mem_biUnion.mp he
      obtain ⟨s,c⟩ := Finset.mem_powersetCard.mp p
      exact (cov e c).1 i hi s
  have dis : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (pairs (T i)) (pairs (T j)) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro e a b
    obtain ⟨s,c⟩ := Finset.mem_powersetCard.mp a
    exact ne (((cov e c).2 ((cov e c).1 i hi s)).unique ⟨hi,s⟩
      ⟨hj,(Finset.mem_powersetCard.mp b).1⟩)
  refine ⟨g, ?_, ?_⟩
  · intro x
    have d : deg G x = ∑ i ∈ A, deg (pairs (T i)) x := by
      unfold deg
      have e : G.filter (x ∈ ·) = A.biUnion (fun i => (pairs (T i)).filter (x ∈ ·)) := by
        rw [eq]
        ext p
        simp only [Finset.mem_filter,Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨i,hi,h⟩,a⟩
          exact ⟨i,hi,h,a⟩
        rintro ⟨i,hi,h,a⟩
        exact ⟨⟨i,hi,h⟩,a⟩
      rw [e,Finset.card_biUnion]
      intro i hi j hj ne
      exact (dis i hi j hj ne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have k : ∀ i ∈ A, deg (pairs (T i)) x = if x ∈ T i then 2 else 0 := by
      intro i hi
      split
      next b =>
        have := deg_pairs b
        rw [u i _ (ok i hi)] at this
        omega
      next b => exact deg_out (Finset.Subset.refl _) b
    rw [d, Finset.sum_congr rfl k, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    exact ⟨(A.filter fun i => x ∈ T i).card, by omega⟩
  · have k : ∀ i ∈ A, (pairs (T i)).card = 3 := by
      intro i hi
      have := card_pairs (T i)
      rw [u i _ (ok i hi)] at this
      omega
    rw [eq, Finset.card_biUnion (fun i hi j hj ne => dis i hi j hj ne),
      Finset.sum_congr rfl k]
    simp [mul_comm]

private theorem remain {H : SystemH n} {V : Points n} {G F : Graph n} {A B : Colors n}
    (u : uniform H) (v : valid V G A) (fg : F ⊆ G) (ba : B ⊆ A)
    (t : tiles H F B) : valid V (G \ F) (A \ B) := by
  obtain ⟨_,e,c⟩ := tile_valid u (fg.trans v.1) t
  refine ⟨Finset.sdiff_subset.trans v.1, ?_, ?_⟩
  · intro x
    obtain ⟨a,ha⟩ := v.2.1 x
    obtain ⟨b,hb⟩ := e x
    have := deg_sub fg x
    exact ⟨a-b, by omega⟩
  · rw [Finset.card_sdiff_of_subset fg, Finset.card_sdiff_of_subset ba, v.2.2, c,
      Nat.mul_sub]

private def target_pk011 (H : SystemH n) (U W : Points n) (G : Graph n) (A D J : Colors n) : Prop :=
  ∃ L ⊆ G, ∃ I ⊆ D, I ⊆ A ∧ J ⊆ I ∧ valid U L I ∧ near (theta^2) L U ∧
    pairs W \ L = pairs W \ G ∧ tiles H (G \ L) (A \ I)

private theorem restore_step {α : Type} [DecidableEq α] {X B L : Finset α}
    (bx : B ⊆ X) (lb : L ⊆ X \ B) :
    B ∪ ((X \ B) \ L) = X \ L := by
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff]
  have ib : i ∈ B → i ∈ X := fun h => bx h
  have il : i ∈ L → i ∈ X ∧ i ∉ B := fun h => Finset.mem_sdiff.mp (lb h)
  tauto

private theorem agree_step {W : Points n} {G F : Graph n}
    (dis : Disjoint F (pairs W)) : pairs W \ (G \ F) = pairs W \ G := by
  ext e
  simp only [Finset.mem_sdiff]
  have h : e ∈ F → e ∉ pairs W := fun hf => Finset.disjoint_left.mp dis hf
  tauto

private theorem prepend {H : SystemH n} {U W : Points n} {G F : Graph n}
    {A B D J : Colors n}
    (fg : F ⊆ G) (ba : B ⊆ A) (t : tiles H F B)
    (dis : Disjoint F (pairs W)) (rest : target_pk011 H U W (G \ F) (A \ B) D J) :
    target_pk011 H U W G A D J := by
  obtain ⟨L,l,I,id',ia,ji,ok,ne,ag,more⟩ := rest
  refine ⟨L,l.trans Finset.sdiff_subset,I,id',ia.trans Finset.sdiff_subset,ji,ok,ne,ag.trans (agree_step dis),?_⟩
  rw [← restore_step fg l, ← restore_step ba ia]
  exact t.join more
    (Finset.disjoint_left.mpr fun _ h k =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp k).1).2 h)
    (Finset.disjoint_left.mpr fun _ h k =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp k).1).2 h)

/- The potential for a test is exp ((ε/32) * (score + ε/2 * remaining)). The step may depend on all current weights. The bound is used before every step as well as at the end. -/
private theorem pow_room {ε : ℝ} (hp : 0 < ε) :
    ∃ b : ℕ, ∀ v : ℝ, b ≤ v → v^6 < Real.exp (ε * v) := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((7/ε)^7)
  refine ⟨b, fun v hv => ?_⟩
  have h : (7/ε)^7 < v := hb.trans_le hv
  have vp : 0 < v := lt_trans (by positivity) h
  have hd : (1:ℝ) < v * (ε / 7)^7 := by
    have := mul_lt_mul_of_pos_right h (by positivity : 0 < (ε / 7)^7)
    rw [← mul_pow, show 7 / ε * (ε / 7) = 1 by field_simp, one_pow] at this
    exact this
  calc
    _ < v^6 * (v * (ε/7)^7) := lt_mul_of_one_lt_right (by positivity) hd
    _ = (ε*v/7)^7 := by ring
    _ ≤ (Real.exp (ε*v/7))^7 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ε*v/7)]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num; ring_nf

private theorem cd_exp {ε d : ℝ} (hp : 0 < ε) (he : ε ≤ 1)
    (h₁ : -2 ≤ d) (h₂ : d ≤ 2) :
    Real.exp (ε/32 * (d-ε/2)) ≤ 1 + ε/32 * d := by
  let r := ε/32
  have hr : 0 < r := by unfold r; positivity
  have hd : d*d ≤ 4 := by nlinarith
  have hb : 0 ≤ 1 + r*d := by unfold r; nlinarith
  have hc : 1 ≤ (1 + r*d) * (-(r*(d-ε/2)) + 1) := by
    have h : 0 ≤ 16 - d*d + d*ε/2 := by nlinarith
    have hh := mul_nonneg (sq_nonneg r) h
    dsimp [r] at hh ⊢
    ring_nf at hh ⊢
    linarith only [hh]
  change Real.exp (r * (d - ε/2)) ≤ 1 + r*d
  calc
    _ = 1 / Real.exp (-(r * (d-ε/2))) := by rw [Real.exp_neg, one_div, inv_inv]
    _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr (hc.trans
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hb))

private theorem cancel_pos {a b c : ℝ} (h : a*b < a*c) (ha : 0 < a) : b < c := by
  by_contra! n
  exact (not_le_of_gt h) (mul_le_mul_of_nonneg_left n ha.le)

set_option maxHeartbeats 1800000 in
private theorem walk {α σ ι : Type} [DecidableEq α] {ε v : ℝ} (hp : 0 < ε) (he : ε ≤ 1)
    (X : Finset α) (T : Finset ι) (vx : (X.card : ℝ) ≤ v)
    (size : (T.card : ℝ) < Real.exp (ε/32 * (ε/2) * v))
    (P : Finset α → σ → Prop) (F : Finset α → σ → ι → ℝ)
    (s₀ : σ) (p₀ : P X s₀) (f₀ : ∀ i ∈ T, F X s₀ i ≤ 0)
    (step : ∀ (x : α) (R : Finset α), x ∉ R → insert x R ⊆ X →
      ∀ s, P (insert x R) s → (∀ i ∈ T, F (insert x R) s i ≤ ε*v) →
      ∀ w : ι → ℝ, (∀ i ∈ T, 0 ≤ w i) →
      ∃ t, P R t ∧ (∀ i ∈ T, -2 ≤ F R t i - F (insert x R) s i ∧
        F R t i - F (insert x R) s i ≤ 2) ∧
        ∑ i ∈ T, w i * (F R t i - F (insert x R) s i) ≤ 0) :
    ∃ t, P ∅ t ∧ ∀ i ∈ T, F ∅ t i ≤ ε*v := by
  let B := Real.exp (ε/32 * (ε*v))
  let L (R : Finset α) (s : σ) (i : ι) :=
    Real.exp (ε/32 * (F R s i + ε/2 * R.card))
  have run : ∀ R ⊆ X, ∀ s, P R s → ∑ i ∈ T, L R s i < B →
      ∃ t, P ∅ t ∧ ∀ i ∈ T, F ∅ t i ≤ ε*v := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _ s ps hs
      refine ⟨s,ps,fun i hi => ?_⟩
      have a := lt_of_le_of_lt (Finset.single_le_sum
        (f := L ∅ s) (fun _ _ => (Real.exp_pos _).le) hi) hs
      simp only [L,B,Real.exp_lt_exp,Finset.card_empty,Nat.cast_zero,mul_zero,add_zero] at a
      exact (cancel_pos a (by positivity)).le
    | @insert x R nx ih =>
      intro sub s ps hs
      have good : ∀ i ∈ T, F (insert x R) s i ≤ ε*v := by
        intro i hi
        have a := lt_of_le_of_lt (Finset.single_le_sum
          (f := L (insert x R) s) (fun _ _ => (Real.exp_pos _).le) hi) hs
        simp only [L,B,Real.exp_lt_exp] at a
        exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ ε/2 *
          (insert x R : Finset α).card)).trans (cancel_pos a (by positivity)).le
      let w := L (insert x R) s
      obtain ⟨t,pt,bnd,drift⟩ := step x R nx sub s ps good w
        (fun _ _ => (Real.exp_pos _).le)
      refine ih (fun _ h => sub (Finset.mem_insert_of_mem h)) t pt (lt_of_le_of_lt ?_ hs)
      calc
        _ ≤ ∑ i ∈ T, (w i + ε/32 * (w i * (F R t i - F (insert x R) s i))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          let d := F R t i - F (insert x R) s i
          have eq : L R t i = w i * Real.exp (ε/32 * (d - ε/2)) := by
            simp only [L,w,d,← Real.exp_add,Finset.card_insert_of_notMem nx,Nat.cast_add,
              Nat.cast_one]
            congr 1
            ring
          rw [eq]
          have a := mul_le_mul_of_nonneg_left (cd_exp hp he (bnd i hi).1 (bnd i hi).2)
            (show 0 ≤ w i from (Real.exp_pos _).le)
          dsimp [d]
          ring_nf at a ⊢
          linarith only [a]
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) drift)
  refine run X (Finset.Subset.refl _) s₀ p₀ ?_
  calc
    _ ≤ ∑ _ ∈ T, Real.exp (ε/32 * (ε/2) * v) := by
      refine Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((add_le_of_nonpos_left (f₀ i hi)).trans
        (mul_le_mul_of_nonneg_left vx (by positivity))) (by positivity)
    _ < B := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right size (Real.exp_pos _))
      rw [← Real.exp_add]
      unfold B
      congr 1
      ring

/- On a fixed family of tests partition the points into 1 / rho classes. Control both signs of every error for every class, then take a class of at most average cost. -/
private def tiny : ℝ := rho^3 * theta
private def parts : ℕ := scale^4

private theorem tiny_pos : 0 < tiny := by norm_num [tiny,rho,theta,scale]
private theorem tiny_one : tiny ≤ 1 := by norm_num [tiny,rho,theta,scale]
private theorem rho_pos : 0 < rho := by norm_num [rho,theta,scale]
private theorem rho_one : rho ≤ 1 := by norm_num [rho,theta,scale]
private theorem parts_inv : (parts : ℝ) * rho = 1 := by
  norm_num [parts, rho, theta, scale]

private theorem avg_choice {α ι : Type} (K : Finset α) (T : Finset ι) (hK : K.Nonempty)
    (w : ι → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i) (d : α → ι → ℝ)
    (hd : ∀ i ∈ T, ∑ k ∈ K, d k i ≤ 0) :
    ∃ k ∈ K, ∑ i ∈ T, w i * d k i ≤ 0 := by
  by_contra! h
  have a := Finset.sum_pos h hK
  rw [Finset.sum_comm] at a
  exact (not_le_of_gt a) (Finset.sum_nonpos fun i hi => by
    rw [← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hd i hi))

private def loss {q : ℕ} (j k : Fin q) : ℝ := (if j = k then 1 else 0) - rho

private def discrepancy {q : ℕ} (R : Points n) (f : Fin n → Fin q)
    (i : Points n × Fin q × Bool) : ℝ :=
  (if i.2.2 then (1 : ℝ) else -1) *
    ∑ y ∈ i.1, if y ∈ R then 0 else loss (f y) i.2.1

private theorem disc_diff {q : ℕ} (R : Points n) (x : Fin n) (nx : x ∉ R)
    (f : Fin n → Fin q) (j : Fin q) (i : Points n × Fin q × Bool) :
    discrepancy R (Function.update f x j) i - discrepancy (insert x R) f i =
    (if i.2.2 then (1:ℝ) else -1) * (if x ∈ i.1 then loss j i.2.1 else 0) := by
  unfold discrepancy
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  calc
    _ = ∑ y ∈ i.1, if y = x then loss j i.2.1 else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : y = x
      · simp [h,nx]
      · simp [h]
    _ = _ := by simp

set_option maxHeartbeats 1800000 in
private theorem sample_row {q : ℕ} (kp : 0 < q) (inv : (q : ℝ) * rho = 1) (U : Points n) (T : Finset (Points n))
    (sub : ∀ S ∈ T, S ⊆ U) (v : ℝ) (uv : (U.card : ℝ) ≤ v)
    (size : 2 * (T.card : ℝ) * q < Real.exp (tiny/32 * (tiny/2) * v))
    (w : Fin n → ℝ) :
    ∃ Y ⊆ U, (∀ S ∈ T, |((Y ∩ S).card : ℝ) - rho * S.card| ≤ tiny * v) ∧
      ∑ y ∈ Y, w y ≤ rho * ∑ y ∈ U, w y := by
  let K := (Finset.univ : Finset (Fin q))
  let I := T ×ˢ (K ×ˢ (Finset.univ : Finset Bool))

  have ne : K.Nonempty := ⟨⟨0,kp⟩,Finset.mem_univ _⟩
  have s : (I.card : ℝ) < Real.exp (tiny/32 * (tiny/2) * v) := by
    simp only [I,K,Finset.card_product,Finset.card_univ,Fintype.card_fin,
      Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [size]
  have make : ∃ f : Fin n → Fin q, True ∧
      ∀ i ∈ I, discrepancy ∅ f i ≤ tiny*v := by
    refine walk tiny_pos tiny_one U I uv s (fun _ _ => True) discrepancy
      (fun _ => ⟨0,kp⟩) trivial ?_ ?_
    · intro i hi
      have si := sub _ (Finset.mem_product.mp hi).1
      unfold discrepancy
      have e : ∑ y ∈ i.1, (if y ∈ U then 0 else loss ((⟨0,kp⟩ : Fin q)) i.2.1) = 0 :=
        Finset.sum_eq_zero fun y hy => if_pos (si hy)
      rw [e,mul_zero]
    intro x R nx _ f _ _ a ha
    let d (j : Fin q) (i : Points n × Fin q × Bool) :=
      discrepancy R (Function.update f x j) i - discrepancy (insert x R) f i
    have hd : ∀ i ∈ I, ∑ j ∈ K, d j i ≤ 0 := by
      intro i _
      simp only [d,disc_diff R x nx,← Finset.mul_sum]
      by_cases h : x ∈ i.1
      · simp [h,loss,Finset.sum_sub_distrib,K,inv]
      · simp [h]
    obtain ⟨j,_,hj⟩ := avg_choice K I ne a ha d hd
    refine ⟨Function.update f x j,trivial,?_,hj⟩
    intro i _
    rw [disc_diff _ _ nx]
    unfold loss
    have h₁ := rho_pos
    have h₂ := rho_one
    split_ifs <;> constructor <;> linarith only [h₁,h₂]
  obtain ⟨f,_,hf⟩ := make
  let Y (j : Fin q) := U.filter (fun y => f y = j)
  have hs : ∑ j ∈ K, (∑ y ∈ Y j, w y) = ∑ y ∈ U, w y := by
    simp only [Y,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [K]
  have small : ∃ j ∈ K, ∑ y ∈ Y j, w y ≤ rho * ∑ y ∈ U, w y := by
    by_contra! h
    have a := Finset.sum_lt_sum_of_nonempty ne h
    rw [hs,Finset.sum_const,nsmul_eq_mul,← mul_assoc] at a
    simp [K,inv] at a
  obtain ⟨j,_,hj⟩ := small
  refine ⟨Y j, Finset.filter_subset _ _, ?_, hj⟩
  intro S hS
  have e : ∑ y ∈ S, loss (f y) j = ((Y j ∩ S).card : ℝ) - rho * S.card := by
    have eq : Y j ∩ S = S.filter (fun y => f y = j) := by
      ext y
      simp only [Y,Finset.mem_inter,Finset.mem_filter]
      have : y ∈ S → y ∈ U := fun h => sub S hS h
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨this h.1,h.2⟩,h.1⟩⟩
    simp [loss,Finset.sum_sub_distrib,eq,mul_comm]
  have h₁ := hf (S,j,true) (by simp [I,K,hS])
  have h₂ := hf (S,j,false) (by simp [I,K,hS])
  simp [discrepancy,e] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/- On processing a row add all its intersections with earlier rows to the tests. The outer potential controls the column loads. -/
private def bal (v : ℝ) (T : Finset (Points n)) (U P : Points n)
    (s : Fin n → Points n) : Prop :=
  (∀ x ∈ P, s x ⊆ U ∧ ∀ S ∈ T,
    |((s x ∩ S).card : ℝ) - rho * S.card| ≤ tiny * v) ∧
  (∀ x ∈ P, ∀ z ∈ P, x ≠ z → ∀ S ∈ T,
    |((s x ∩ (s z ∩ S)).card : ℝ) - rho^2 * S.card| ≤ 2 * tiny * v)

private def load_pk011 (P : Points n) (s : Fin n → Points n) (y : Fin n) : ℝ :=
  ((P.filter (fun x => y ∈ s x)).card : ℝ) - rho * P.card

set_option maxHeartbeats 1800000 in
private theorem sample_rows (U X : Points n) (T : Finset (Points n))
    (sub : ∀ S ∈ T, S ⊆ U) (v : ℝ) (uv : (U.card : ℝ) ≤ v) (xv : (X.card : ℝ) ≤ v)
    (s₁ : v < Real.exp (tiny/32 * (tiny/2) * v))
    (s₂ : 2 * ((X.card : ℝ) + 1) * T.card * parts < Real.exp (tiny/32 * (tiny/2) * v)) :
    ∃ s : Fin n → Points n, bal v T U X s ∧ ∀ y ∈ U, load_pk011 X s y ≤ tiny*v := by
  let P (R : Points n) := X \ R
  suffices ∃ t, bal v T U (P ∅) t ∧ ∀ i ∈ U, load_pk011 (P ∅) t i ≤ tiny*v by
    simpa [P] using this
  refine walk tiny_pos tiny_one X U xv (uv.trans_lt s₁)
    (fun R => bal v T U (P R)) (fun R => load_pk011 (P R)) (fun _ => ∅)
    (by simp [P,bal]) (by simp [P,load_pk011]) ?_
  intro x R nx subX s ps _ w hw
  let Z := P (insert x R)
  have zsub : Z ⊆ X := Finset.sdiff_subset
  have xn : x ∉ Z := by simp [Z,P]
  have xX := subX (Finset.mem_insert_self _ _)
  have eq : P R = insert x Z := by
    ext i
    by_cases h : i = x <;> simp [Z,P,h,nx,xX]
  let B := insert U (Z.image s)
  let T' := (B ×ˢ T).image fun p => p.1 ∩ p.2
  have hT' : ∀ S ∈ T', S ⊆ U := by
    intro S h
    obtain ⟨⟨Y,L⟩,a,rfl⟩ := Finset.mem_image.mp h
    exact Finset.inter_subset_right.trans (sub L (Finset.mem_product.mp a).2)
  have size : 2 * (T'.card : ℝ) * parts < Real.exp (tiny/32 * (tiny/2) * v) := by
    have cb : B.card ≤ X.card + 1 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans (Finset.card_le_card zsub)) le_rfl)
    have ct : T'.card ≤ (X.card+1) * T.card := by
      apply Finset.card_image_le.trans
      rw [Finset.card_product]
      exact Nat.mul_le_mul_right _ cb
    have c : (T'.card : ℝ) ≤ (X.card + (1:ℝ)) * T.card := by exact_mod_cast ct
    refine lt_of_le_of_lt ?_ s₂
    rw [mul_assoc 2 (X.card + (1:ℝ)) (T.card : ℝ)]
    gcongr
  obtain ⟨Y,yu,test,cost⟩ := sample_row (by norm_num [parts,scale]) parts_inv U T' hT' v uv size w
  let t := Function.update s x Y
  have tx : t x = Y := by simp [t]
  have tz : ∀ z ∈ Z, t z = s z :=
    fun z hz => Function.update_of_ne (show z ≠ x by rintro rfl; contradiction) _ _
  have hy : ∀ z ∈ Z, ∀ S ∈ T,
      |((t x ∩ (t z ∩ S)).card : ℝ) - rho^2 * S.card| ≤ 2 * tiny * v := by
    intro z hz S hS
    rw [tx,tz z hz]
    have b : s z ∩ S ∈ T' := Finset.mem_image.mpr ⟨(s z,S),
      Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem s hz),hS⟩,rfl⟩
    have hh := test _ b
    have a := (ps.1 z hz).2 S hS
    have a' := (mul_le_mul_of_nonneg_left a rho_pos.le).trans
      (mul_le_of_le_one_left (abs_nonneg _ |>.trans a) rho_one)
    rw [← show |rho * (((s z ∩ S).card : ℝ) - rho * S.card)| =
        rho * |((s z ∩ S).card : ℝ) - rho * S.card| by rw [abs_mul,abs_of_pos rho_pos]] at a'
    rw [abs_le] at hh a' ⊢
    ring_nf at hh a' ⊢
    constructor <;> linarith only [hh,a']
  have ht : bal v T U (P R) t := by
    rw [eq]
    constructor
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [tx]
        refine ⟨yu,fun S hS => test S (Finset.mem_image.mpr ⟨(U,S),
          Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,hS⟩,
          Finset.inter_eq_right.mpr (sub S hS)⟩)⟩
      · rw [tz z hz]
        exact ps.1 z hz
    intro y ay z az ne S hS
    rcases Finset.mem_insert.mp ay with rfl | by'
    · exact hy z ((Finset.mem_insert.mp az).resolve_left ne.symm) S hS
    rcases Finset.mem_insert.mp az with rfl | bz
    · have comm (u v w : Points n) : u ∩ (v ∩ w) = v ∩ (u ∩ w) := by
        exact Finset.inter_left_comm u v w
      rw [comm]
      exact hy y by' S hS
    rw [tz y by',tz z bz]
    exact ps.2 y by' z bz ne S hS
  have diff : ∀ y, load_pk011 (P R) t y - load_pk011 Z s y = (if y ∈ Y then 1 else 0) - rho := by
    intro y
    have fil : Z.filter (fun z => y ∈ t z) = Z.filter (fun z => y ∈ s z) := by
      ext z
      by_cases hz : z ∈ Z
      · simp [hz,tz z hz]
      · simp [hz]
    have hn : x ∉ Z.filter (fun z => y ∈ s z) :=
      fun h => xn (Finset.mem_filter.mp h).1
    unfold load_pk011
    rw [eq,Finset.filter_insert,tx,fil,Finset.card_insert_of_notMem xn]
    by_cases hy' : y ∈ Y <;> simp [hy',Finset.card_insert_of_notMem hn] <;> ring
  refine ⟨t,ht,?_,?_⟩
  · intro y _
    rw [diff]
    have h₁ := rho_pos
    have h₂ := rho_one
    split <;> constructor <;> linarith only [h₁,h₂]
  · change ∑ y ∈ U, w y * (load_pk011 (P R) t y - load_pk011 Z s y) ≤ 0
    simp_rw [diff,mul_sub,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.sum_mul,
      show U.filter (· ∈ Y) = Y by
        ext y
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨yu h,h⟩⟩, mul_comm _ rho]
    exact sub_nonpos.mpr cost

/- An exterior point with a matching in distinct colors on its neighborhood gives a tile on its incident edges and the edges of that matching. -/
private theorem nb_symm {G : Graph n} {x y : Fin n} :
    y ∈ nb G x ↔ x ∈ nb G y := by rw [nb_mem, nb_mem, Finset.pair_comm, ne_comm]

private theorem nb_mono {G L : Graph n} (h : G ⊆ L) (x : Fin n) : nb G x ⊆ nb L x :=
  fun _ hy => nb_mem.mpr ⟨(nb_mem.mp hy).1,h (nb_mem.mp hy).2⟩

private theorem nb_sub {V : Points n} {G : Graph n} (g : G ⊆ pairs V) (x : Fin n) :
    nb G x ⊆ V := fun _ h => (pair_mem.mp (g (nb_mem.mp h).2)).2.1

private theorem nb_diff (G L : Graph n) (x : Fin n) :
    nb (G \ L) x = nb G x \ nb L x := by
  ext; simp only [nb_mem,Finset.mem_sdiff]; tauto

private theorem nb_union (G L : Graph n) (x : Fin n) :
    nb (G ∪ L) x = nb G x ∪ nb L x := by
  ext; simp only [nb_mem,Finset.mem_union]; tauto

private theorem nb_inter (G L : Graph n) (x : Fin n) :
    nb (G ∩ L) x = nb G x ∩ nb L x := by
  ext; simp only [nb_mem,Finset.mem_inter]; tauto

private theorem misses {G : Graph n} {U : Points n} {x : Fin n} (h : x ∈ U) :
    (U \ nb G x).card = deg (pairs U \ G) x + 1 := by
  have eq : U \ nb G x = insert x (nb (pairs U \ G) x) := by
    ext y
    by_cases hy : x = y
    · subst y; simp [nb_mem,h]
    simp [nb_mem,hy,Ne.symm hy,pair_mem,h]
  have hx : x ∉ nb (pairs U \ G) x := by simp [nb_mem]
  rw [eq, Finset.card_insert_of_notMem hx, nb_deg Finset.sdiff_subset]

private theorem lift_sub {α : Type} [DecidableEq α] {B L : Finset α} (h : B ⊆ L)
    (C : Finset α) : B \ C ⊆ L \ C := fun _ he =>
  Finset.mem_sdiff.mpr ⟨h (Finset.mem_sdiff.mp he).1,(Finset.mem_sdiff.mp he).2⟩

private theorem take_set {α : Type} (A : Finset α) {k : ℕ} (h : k ≤ A.card) :
    ∃ B ⊆ A, B.card = k := by
  have h' : 0 < (A.powersetCard k).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos h
  obtain ⟨B,hB⟩ := Finset.card_pos.mp h'
  exact ⟨B,Finset.mem_powersetCard.mp hB⟩

set_option maxHeartbeats 1800000 in
private theorem choose_block {A D J : Colors n} (jd : J ⊆ D) (ja : J ⊆ A)
    {k : ℕ} (hk : k + J.card ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ J ⊆ A \ B ∧ ((A \ B) \ D).card = (A \ D).card - k := by
  have ds : A \ D ⊆ A \ J := by
    intro i hi
    obtain ⟨a,d⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨a,fun j => d (jd j)⟩
  have useB (B : Colors n) (b : B ⊆ A \ J) : B ⊆ A ∧ J ⊆ A \ B :=
    ⟨b.trans Finset.sdiff_subset,fun _ hi =>
      Finset.mem_sdiff.mpr ⟨ja hi,fun h => (Finset.mem_sdiff.mp (b h)).2 hi⟩⟩
  by_cases h : k ≤ (A \ D).card
  · obtain ⟨B,b,c⟩ := take_set _ h
    obtain ⟨a,j⟩ := useB B (b.trans ds)
    refine ⟨B,a,c,j,?_⟩
    rw [show (A \ B) \ D = (A \ D) \ B by ext; simp; tauto,
      Finset.card_sdiff_of_subset b,c]
  have hc : k - (A \ D).card ≤ ((A \ J) \ (A \ D)).card := by
    rw [Finset.card_sdiff_of_subset ds,Finset.card_sdiff_of_subset ja]
    omega
  obtain ⟨C,c,cc⟩ := take_set _ hc
  have d : Disjoint (A \ D) C :=
    Finset.disjoint_left.mpr fun _ hd hc => (Finset.mem_sdiff.mp (c hc)).2 hd
  obtain ⟨a,j⟩ := useB _ (Finset.union_subset ds (c.trans Finset.sdiff_subset))
  refine ⟨_,a,by rw [Finset.card_union_of_disjoint d,cc]; omega,j,?_⟩
  rw [show (A \ ((A \ D) ∪ C)) \ D = ∅ by ext; simp; tauto,Finset.card_empty]
  omega

private def hubEdges (G : Graph n) (x : Fin n) := G.filter (x ∈ ·)

private theorem star_dis {U : Points n} {x : Fin n} (xu : x ∉ U) (G : Graph n) :
    Disjoint (hubEdges G x) (pairs U) :=
  Finset.disjoint_left.mpr fun _ h p =>
    xu ((Finset.mem_powersetCard.mp p).1 (Finset.mem_filter.mp h).2)

private theorem split_hub {x : Fin n} {e f : Points n} (ec : e.card = 2)
    (fc : f.card = 2) :
    e ⊆ insert x f ↔ e = f ∨ ∃ y ∈ f, x ≠ y ∧ e = {x,y} := by
  obtain ⟨y,z,ne,rfl⟩ := Finset.card_eq_two.mp ec
  constructor
  · intro h
    have ay := Finset.mem_insert.mp (h (by simp : y ∈ ({y,z} : Points n)))
    have az := Finset.mem_insert.mp (h (by simp : z ∈ ({y,z} : Points n)))
    rcases ay with rfl|ay
    · exact Or.inr ⟨z,az.resolve_left ne.symm,ne,rfl⟩
    rcases az with rfl|az
    · exact Or.inr ⟨y,ay,ne.symm,Finset.pair_comm _ _⟩
    exact Or.inl (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ay,az]) (by simp [fc,ne]))
  · rintro (eq | ⟨a,ha,_,eq⟩)
    · rw [eq]; exact Finset.subset_insert _ _
    · rw [eq]; simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha]

private theorem star_spec {V : Points n} {G : Graph n} (g : G ⊆ pairs V) (x : Fin n)
    (e : Points n) :
    e ∈ hubEdges G x ↔ ∃ y ∈ nb G x, e = {x,y} := by
  constructor
  · intro he
    obtain ⟨h,hx⟩ := Finset.mem_filter.mp he
    obtain ⟨y,_,z,_,ne,rfl⟩ := unpack (g h)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨z, nb_mem.mpr ⟨ne,h⟩,rfl⟩
    · rw [Finset.pair_comm] at h
      exact ⟨y,nb_mem.mpr ⟨ne.symm,h⟩,Finset.pair_comm _ _⟩
  · rintro ⟨y,hy,rfl⟩
    exact Finset.mem_filter.mpr ⟨(nb_mem.mp hy).2,by simp⟩

set_option maxHeartbeats 1800000 in
private theorem star_match {H : SystemH n} {V U : Points n} {G : Graph n}
    (g : G ⊆ pairs V) {x : Fin n} (xu : x ∉ U) (s : nb G x ⊆ U)
    {B : Colors n} {T : Hue n → Points n}
    (ok : ∀ i ∈ B, T i ∈ pairs (nb G x) ∧ insert x (T i) ∈ H i)
    (uniq : ∀ y ∈ nb G x, ∃! i, i ∈ B ∧ y ∈ T i) :
    tiles H (hubEdges G x ∪ B.image T) B ∧
      ∀ y, (nb (B.image T) y).card ≤ 1 := by
  have sub (i) (hi : i ∈ B) := (Finset.mem_powersetCard.mp (ok i hi).1).1
  have card (i) (hi : i ∈ B) := (Finset.mem_powersetCard.mp (ok i hi).1).2
  have pair_unique {i j} (a : i ∈ B) (b : j ∈ B) {y} (p : y ∈ T i) (q : y ∈ T j) :
      i = j := (uniq y (sub i a p)).unique ⟨a,p⟩ ⟨b,q⟩
  constructor
  · refine ⟨fun i => insert x (T i),fun i h => (ok i h).2,?_⟩
    intro e ec
    constructor
    · intro i hi he
      rcases (split_hub ec (card i hi)).mp he with rfl|⟨y,hy,_,rfl⟩
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem T hi)
      · exact Finset.mem_union_left _ ((star_spec g x _).mpr ⟨y,sub i hi hy,rfl⟩)
    intro he
    rcases Finset.mem_union.mp he with a|a
    · obtain ⟨y,hy,rfl⟩ := (star_spec g x e).mp a
      obtain ⟨i,⟨b,p⟩,ui⟩ := uniq y hy
      refine ⟨i,⟨b,by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,p]⟩,?_⟩
      rintro j ⟨c,q⟩
      exact ui j ⟨c,(Finset.mem_insert.mp (q (by simp : y ∈ ({x,y} : Points n)))).resolve_left
        (nb_mem.mp hy).1.symm⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (T i).card by rw [card i hi]; decide)
      refine ⟨i,⟨hi,Finset.subset_insert _ _⟩,?_⟩
      rintro j ⟨hj,q⟩
      exact pair_unique hj hi ((Finset.mem_insert.mp (q hy)).resolve_left
        (by intro h; exact xu (h ▸ s (sub i hi hy)))) hy
  intro y
  apply Finset.card_le_one.mpr
  intro z hz w hw
  obtain ⟨nz,hz⟩ := nb_mem.mp hz
  obtain ⟨nw,hw⟩ := nb_mem.mp hw
  obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp hz
  obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hw
  have ij := pair_unique hi hj (show y ∈ T i by rw [ei];simp) (by rw [ej];simp)
  subst j
  have h : z ∈ ({y,w} : Points n) := by rw [← ej,ei];simp
  simpa [nz.symm] using h

/- Link graphs exclude pairs inside W. Count the new missing neighbors of y in a test set by the edges of the chosen matching. -/
private def hit (h : Set (Points n)) (U : Points n) (x y : Fin n) : Points n :=
  U.filter (fun z => z ≠ x ∧ z ≠ y ∧ (insert z {x,y} : Points n) ∈ h)

private def links (H : SystemH n) (G : Graph n) (W S : Points n)
    (x : Fin n) (i : Hue n) : Graph n :=
  (pairs S).filter (fun e => insert x e ∈ H i ∧ e ∈ G ∧ e ∉ pairs W)

set_option maxHeartbeats 1800000 in
private theorem link_deg {H : SystemH n} {G : Graph n} {W U S : Points n}
    {x y : Fin n} {i : Hue n} (hy : y ∈ S) :
    (S ∩ hit (H i) U x y).card ≤
      deg (links H G W S x i) y + (S \ nb G y).card + (S ∩ W).card := by
  have sub : S ∩ hit (H i) U x y ⊆ nb (links H G W S x i) y ∪
      (S \ nb G y) ∪ (S ∩ W) := by
    intro z hz
    obtain ⟨zs,zh⟩ := Finset.mem_inter.mp hz
    obtain ⟨_,_,ne,b⟩ := Finset.mem_filter.mp zh
    by_cases a : z ∈ W
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨zs,a⟩)
    apply Finset.mem_union_left
    by_cases c : z ∈ nb G y
    · refine Finset.mem_union_left _ (nb_mem.mpr ⟨ne.symm,Finset.mem_filter.mpr
        ⟨pair_mem.mpr ⟨hy,zs,ne.symm⟩,?_,(nb_mem.mp c).2,
          fun h => a (pair_mem.mp h).2.1⟩⟩)
      rw [Finset.insert_comm z x, Finset.pair_comm z y] at b
      exact b
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨zs,c⟩)
  have d : links H G W S x i ⊆ pairs S := Finset.filter_subset _ _
  rw [← nb_deg d]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))

set_option maxHeartbeats 1800000 in
private theorem lost_step {G M : Graph n} {S U : Points n}
    {x y : Fin n} (xu : x ∉ U) (yu : y ∈ U) (su : S ⊆ U)
    (mg : M ⊆ G) :
    (S \ nb (G \ (hubEdges G x ∪ M)) y).card =
      (S \ nb G y).card + (S ∩ nb M y).card := by
  have eq : S \ nb (G \ (hubEdges G x ∪ M)) y =
      (S \ nb G y) ∪ (S ∩ nb M y) := by
    ext z
    by_cases zs : z ∈ S
    · have h : z ∉ nb (hubEdges G x) y := by
        intro e
        exact Finset.disjoint_left.mp (star_dis xu G) (nb_mem.mp e).2
          (pair_mem.mpr ⟨yu,su zs,(nb_mem.mp e).1⟩)
      simp only [nb_diff,nb_union,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
      tauto
    · simp [zs]
  rw [eq, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_sdiff.mp a).2 (nb_mono mg y (Finset.mem_inter.mp b).2)

private theorem no_change {V U : Points n} {G M : Graph n} {x z : Fin n}
    (_g : G ⊆ pairs V) (sx : nb G x ⊆ U) (zu : z ∉ U) (mu : M ⊆ pairs U) :
    nb (G \ (hubEdges G x ∪ M)) z = if z = x then ∅ else nb G z := by
  ext y
  by_cases h : z = x
  · subst z
    simp [hubEdges, nb_mem]; tauto
  have a : ({z,y} : Points n) ∉ M := fun a => zu (pair_mem.mp (mu a)).1
  have b : ({z,y} : Points n) ∉ hubEdges G x := by
    intro hz
    obtain ⟨e,ex⟩ := Finset.mem_filter.mp hz
    have ex' : x = y := Finset.mem_singleton.mp ((Finset.mem_insert.mp ex).resolve_left (Ne.symm h))
    subst y
    exact zu (sx (nb_symm.mp (nb_mem.mpr ⟨h,e⟩)))
  simp [nb_mem,h,a,b]

private theorem match_cost {k : ℕ} {S L : Points n} {M : Fin k → Graph n}
    (m : ∀ j, M j ⊆ pairs S)
    (d : ∀ j l, j ≠ l → Disjoint (M j) (M l)) (y : Fin n) :
    ∑ j : Fin k, (L ∩ nb (M j) y).card ≤ (S ∩ L).card := by
  have p : (Finset.univ.biUnion (fun j => L ∩ nb (M j) y)) ⊆ S ∩ L := by
    intro z hz
    obtain ⟨j,_,a⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hz,h⟩ := Finset.mem_inter.mp a
    exact Finset.mem_inter.mpr ⟨nb_sub (m j) y h,hz⟩
  have a := Finset.card_le_card p
  rw [Finset.card_biUnion] at a
  · exact a
  intro j _ l _ ne
  exact Finset.disjoint_left.mpr fun _ u v =>
    Finset.disjoint_left.mp (d j l ne)
      (nb_mem.mp (Finset.mem_inter.mp u).2).2 (nb_mem.mp (Finset.mem_inter.mp v).2).2

/- The size threshold is independent of the ambient order. The credit includes one exceptional matching for each test. -/
private structure Ample (V U : Points n) (b : ℕ) : Prop where
  uv : U ⊆ V
  lo : theta * V.card ≤ 2 * (U.card : ℝ)
  hi : (U.card : ℝ) ≤ theta * V.card
  big : (1:ℝ) ≤ tiny * V.card
  rb : (b : ℝ) ≤ rho * U.card / 2
  room : (V.card : ℝ)^6 < Real.exp (tiny/32 * (tiny/2) * V.card)
  four : 8 * parts ≤ V.card

set_option maxHeartbeats 1800000 in
private theorem need {V U : Points n} {b : ℕ} (a : Ample V U b)
    {G : Graph n} {J A : Colors n} (ja : J.card ≤ quota (shrink U.card))
    (v : valid V G A) (small : near (theta^2) G U) :
    V.card + J.card ≤ A.card := by
  have sh : (shrink U.card : ℝ) ≤ theta * U.card := by
    have h : (shrink U.card : ℝ) * scale ≤ U.card := by
      exact_mod_cast Nat.div_mul_le_self U.card scale
    norm_num [theta,scale] at h ⊢
    linarith
  have jj : 6 * (J.card : ℝ) ≤ (theta * U.card)^2 := by
    have nat : 6 * J.card ≤ shrink U.card * shrink U.card := by
      have h : 6 * J.card ≤ shrink U.card * (shrink U.card - 1) := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mp ja
      exact h.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h : 6 * (J.card : ℝ) ≤ (shrink U.card : ℝ)^2 := by
      rw [sq]; exact_mod_cast nat
    exact h.trans (pow_le_pow_left₀ (by positivity) sh _)
  have miss := few_edges (G := pairs U \ G) Finset.sdiff_subset small
  have total : 2 * ((pairs U).card : ℝ) + U.card = (U.card : ℝ) * U.card := by
    exact_mod_cast card_pairs U
  have e : ((pairs U).card : ℝ) ≤ (pairs U \ G).card + 3 * (A.card : ℝ) := by
    have h : (pairs U).card ≤ (pairs U \ G).card + 3 * A.card := by
      rw [← v.2.2]
      exact (Finset.card_le_card (show pairs U ⊆ (pairs U \ G) ∪ G by
        intro i hi; simp; tauto)).trans (Finset.card_union_le _ _)
    exact_mod_cast h
  have z : 100 * (V.card : ℝ) ≤ U.card * (U.card : ℝ) := by
    have lo := a.lo
    have big := a.big
    have sq' := pow_le_pow_left₀ (by unfold theta; positivity) lo 2
    have mul := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) V.card)
    norm_num [theta,scale,tiny,rho] at sq' mul
    ring_nf at sq' mul ⊢
    linarith
  have uv : (U.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card a.uv
  suffices (V.card : ℝ) + J.card ≤ A.card by exact_mod_cast this
  norm_num [theta,scale] at miss jj
  ring_nf at miss jj total z
  linarith

private def col (R : Points n) (S : Fin n → Points n) (y : Fin n) :=
  (R.filter (fun x => y ∈ S x)).card

private theorem col_step {x : Fin n} {R : Points n} (nx : x ∉ R)
    (S : Fin n → Points n) (y : Fin n) :
    col (insert x R) S y = col R S y + if y ∈ S x then 1 else 0 := by
  have h : x ∉ R.filter (fun z => y ∈ S z) := fun h => nx (Finset.mem_filter.mp h).1
  unfold col
  rw [Finset.filter_insert]
  split <;> simp [Finset.card_insert_of_notMem h]

private def price : ℝ := 200 * rho
private def penalty (S : Fin n → Points n) (R : Points n)
    (G : Graph n) (i : Fin n × Fin n) : ℝ :=
  ((S i.1 \ nb G i.2).card : ℝ) + price * col R S i.2 + if i.1 ∈ R then 1 else 0

private def credit (V U : Points n) : ℝ :=
  rho^2 * U.card + 2 + price * (3 * rho * V.card)

private structure Suitable (H : SystemH n) (V U W : Points n) (C : Colors n)
    (S : Fin n → Points n) : Prop where
  sub : ∀ x ∈ V \ U, S x ⊆ U
  lo : ∀ x ∈ V \ U, 0.95 * rho * U.card ≤ (S x).card
  hi : ∀ x ∈ V \ U, ((S x).card : ℝ) ≤ 1.05 * rho * U.card
  wt : ∀ x ∈ V \ U, ((S x ∩ W).card : ℝ) ≤ 0.01 * rho * U.card
  cross : ∀ x ∈ V \ U, ∀ z ∈ V \ U, x ≠ z →
    ((S x ∩ S z).card : ℝ) ≤ 3 * rho^2 * U.card
  rich : ∀ x ∈ V \ U, ∀ y ∈ U, ∀ i ∈ C,
    0.70 * rho * U.card ≤ ((S x ∩ hit (H i) U x y).card : ℝ)
  few : ∀ y ∈ U, (col (V \ U) S y : ℝ) ≤ 3 * rho * V.card

set_option maxHeartbeats 1800000 in
private theorem link_ready {H : SystemH n} {V U W : Points n} {C : Colors n}
    {G : Graph n} {S : Fin n → Points n} {b : ℕ} (a : Ample V U b)
    (s : Suitable H V U W C S) {x : Fin n} (hx : x ∈ V \ U)
    {R : Points n} (low : ∀ y ∈ U, penalty S R G (x,y) - credit V U ≤ tiny * V.card)
    {i : Hue n} (hi : i ∈ C) : links H G W (S x) x i ⊆ pairs (S x) ∧
      ∀ y ∈ S x, 3 * (S x).card ≤ 5 * deg (links H G W (S x) x i) y := by
  refine ⟨Finset.filter_subset _ _,fun y hy => ?_⟩
  have yu := s.sub x hx hy
  have h := low y yu
  have e : ((S x \ nb G y).card : ℝ) ≤ credit V U + tiny * V.card := by
    have p : 0 ≤ price * col R S y :=
      mul_nonneg (mul_nonneg (by norm_num) rho_pos.le) (Nat.cast_nonneg _)
    simp only [penalty] at h
    split at h <;> linarith
  have d := link_deg (G := G) (U := U) (x := x) (W := W) (H := H) (i := i) hy
  have d' : ((S x ∩ hit (H i) U x y).card : ℝ) ≤
      deg (links H G W (S x) x i) y + ((S x \ nb G y).card : ℝ) + (S x ∩ W).card := by
    exact_mod_cast d
  suffices 3 * ((S x).card : ℝ) ≤ 5 * deg (links H G W (S x) x i) y by exact_mod_cast this
  have l := a.lo
  have b' := a.big
  have r := s.rich x hx y yu i hi
  have w := s.wt x hx
  have m := s.hi x hx
  norm_num [credit,price,tiny,rho,theta,scale] at l b' r w m e
  linarith

/- For a fixed later row z and point y the cost of the current row x, summed over the matchings, is at most the size of the overlap. Pay for this by decreasing the remaining column load_pk011. -/
set_option maxHeartbeats 1800000 in
private theorem penalty_step {H : SystemH n} {V U W : Points n} {C : Colors n}
    {G : Graph n} {S : Fin n → Points n} (s : Suitable H V U W C S)
    {x : Fin n} {R : Points n} (hx : x ∈ V \ U) (nx : x ∉ R)
    {k : ℕ} {M : Fin k → Graph n} (sk : (S x).card ≤ 40*k)
    (mg : ∀ j, M j ⊆ G) (ms : ∀ j, M j ⊆ pairs (S x))
    (md : ∀ j y, (nb (M j) y).card ≤ 1)
    (dis : ∀ j l, j ≠ l → Disjoint (M j) (M l))
    {z y : Fin n} (hz : z ∈ V \ U) (hy : y ∈ U) :
    let d := fun j => penalty S R (G \ (hubEdges G x ∪ M j)) (z,y) -
      penalty S (insert x R) G (z,y)
    (∀ j, -2 ≤ d j ∧ d j ≤ 2) ∧ ∑ j, d j ≤ 0 := by
  let f := fun j => ((S z ∩ nb (M j) y).card : ℝ)
  have price₀ : 0 ≤ price := by norm_num [price,rho,theta,scale]
  have price₁ : price ≤ 1 := by norm_num [price,rho,theta,scale]
  have f₀ : ∀ j, 0 ≤ f j := fun _ => Nat.cast_nonneg _
  have f₁ : ∀ j, f j ≤ 1 := by
    intro j
    have h : (S z ∩ nb (M j) y).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (md j y)
    unfold f
    exact_mod_cast h
  let c : ℝ := (if y ∈ S x then price else 0) + (if z = x then 1 else 0)
  have eq : ∀ j, penalty S R (G \ (hubEdges G x ∪ M j)) (z,y) -
      penalty S (insert x R) G (z,y) = f j - c := by
    intro j
    simp only [penalty, f,c,lost_step (Finset.mem_sdiff.mp hx).2 hy (s.sub z hz) (mg j),
      col_step nx,Nat.cast_add,Finset.mem_insert]
    by_cases e : z = x
    · subst z
      by_cases yx : y ∈ S x <;> simp [nx,yx] <;> ring
    by_cases yx : y ∈ S x <;> simp [e,yx]
    ring
  dsimp only
  simp_rw [eq]
  constructor
  · intro j
    have h := f₀ j
    have h' := f₁ j
    unfold c
    split_ifs <;> constructor <;> linarith
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,sub_nonpos]
  by_cases h : z = x
  · have : 1 ≤ c := by unfold c; split_ifs <;> first | contradiction | linarith
    calc
      _ ≤ ∑ _ : Fin k, c := Finset.sum_le_sum fun j _ => (f₁ j).trans this
      _ = _ := by simp
  by_cases yx : y ∈ S x
  · have a : ∑ j, f j ≤ ((S x ∩ S z).card : ℝ) := by
      unfold f
      rw [← Nat.cast_sum]
      exact_mod_cast match_cost (L := S z) ms dis y
    have d : ((S x).card : ℝ) ≤ 40 * (k : ℝ) := by exact_mod_cast sk
    have u := s.cross x hx z hz (Ne.symm h)
    have l := s.lo x hx
    simp only [c,if_pos yx,if_neg h,add_zero,price]
    norm_num [rho,theta,scale] at u l ⊢
    linarith [Nat.cast_nonneg (α := ℝ) U.card]
  · have e : ∀ j, f j = 0 := by
      intro j
      have a : nb (M j) y = ∅ := by
        exact Finset.eq_empty_iff_forall_notMem.mpr fun _ a =>
          yx (pair_mem.mp (ms j (nb_mem.mp a).2)).1
      simp [f,a]
    simp [e,c,yx,h]

private def outside (V U : Points n) (G : Graph n) :=
  ∑ x ∈ V \ U, deg G x

private theorem outside_star {V U : Points n} {G M : Graph n} {x : Fin n}
    (g : G ⊆ pairs V) (sx : nb G x ⊆ U) (hx : x ∈ V \ U) (mu : M ⊆ pairs U) :
    outside V U (G \ (hubEdges G x ∪ M)) + (nb G x).card = outside V U G := by
  let X := V \ U
  have sub : G \ (hubEdges G x ∪ M) ⊆ pairs V := Finset.sdiff_subset.trans g
  have e : ∀ z ∈ X, deg (G \ (hubEdges G x ∪ M)) z +
      (if z = x then (nb G x).card else 0) = deg G z := by
    intro z hz
    rw [← nb_deg sub, ← nb_deg g z,no_change g sx (Finset.mem_sdiff.mp hz).2 mu]
    by_cases h : z = x <;> simp [h]
  have a := Finset.sum_congr rfl e
  rw [Finset.sum_add_distrib] at a
  simpa [X,hx,outside] using a

/- Process the exterior stars. Live stores the exact remaining neighborhoods and an implication that restores all triangles removed so far. -/
private def RainbowAt (b : ℕ) : Prop :=
  ∀ {m : ℕ} (S : Points m) (A : Colors m) (E : Hue m → Graph m),
    b ≤ S.card → S.card = 2 * A.card →
    (∀ i ∈ A, E i ⊆ pairs S ∧ ∀ x ∈ S, 3 * S.card ≤ 5 * deg (E i) x) →
    ∃ k : ℕ, 0 < k ∧ S.card ≤ 40 * k ∧ ∃ T : Fin k → Hue m → Points m,
      (∀ j, ∀ i ∈ A, T j i ∈ E i) ∧
      (∀ j, ∀ x ∈ S, ∃! i, i ∈ A ∧ x ∈ T j i) ∧
      ∀ j l, j ≠ l → ∀ i ∈ A, ∀ h ∈ A, T j i ≠ T l h


private structure Live (H : SystemH n) (V U W : Points n) (G : Graph n)
    (A D J : Colors n) (S : Fin n → Points n) (R : Points n)
    (g : Graph n) (c : Colors n) : Prop where
  good : valid V g c
  ca : c ⊆ A
  jc : J ⊆ c
  count : 2 * (c \ D).card ≤ outside V U g
  spec : ∀ z ∈ V \ U, nb g z = if z ∈ R then S z else ∅
  miss : ∀ y ∈ U, (deg (pairs U \ g) y : ℝ) + col R S y ≤ theta^2 * U.card
  carry : target_pk011 H U W g c D J → target_pk011 H U W G A D J

set_option maxHeartbeats 1800000 in
private theorem live_end {H : SystemH n} {V U W : Points n} {G g : Graph n}
    {A D J c : Colors n} {S : Fin n → Points n}
    (l : Live H V U W G A D J S ∅ g c) : target_pk011 H U W G A D J := by
  have sub : g ⊆ pairs U := by
    intro e h
    obtain ⟨x,hx,y,hy,ne,rfl⟩ := unpack (l.good.1 h)
    have xu : x ∈ U := by
      by_contra q
      have m := nb_mem.mpr ⟨ne,h⟩
      rw [l.spec x (Finset.mem_sdiff.mpr ⟨hx,q⟩),if_neg (Finset.notMem_empty _)] at m
      exact Finset.notMem_empty _ m
    have yu : y ∈ U := by
      by_contra q
      have m := nb_symm.mp (nb_mem.mpr ⟨ne,h⟩)
      rw [l.spec y (Finset.mem_sdiff.mpr ⟨hy,q⟩),if_neg (Finset.notMem_empty _)] at m
      exact Finset.notMem_empty _ m
    exact pair_mem.mpr ⟨xu,yu,ne⟩
  have out : outside V U g = 0 :=
    Finset.sum_eq_zero fun _ hz => deg_out sub (Finset.mem_sdiff.mp hz).2
  have eq : (c \ D).card = 0 := by have := l.count; omega
  have cd : c ⊆ D := by
    intro i hi
    by_contra h
    have m := Finset.mem_sdiff.mpr ⟨hi,h⟩
    rw [Finset.card_eq_zero.mp eq] at m
    exact Finset.notMem_empty _ m
  refine l.carry ⟨g,Finset.Subset.refl _,c,cd,Finset.Subset.refl _,l.jc,
    ⟨sub,l.good.2⟩,fun y hy => ?_,rfl,by simp [tiles]⟩
  simpa [col] using l.miss y hy

set_option maxHeartbeats 1800000 in
private theorem extend_live {H : SystemH n} {V U W : Points n} {G g : Graph n}
    {A D J c : Colors n} {S : Fin n → Points n} (u : uniform H) (wu : W ⊆ U)
    {x : Fin n} {R : Points n} (nx : x ∉ R) (hx : x ∈ V \ U)
    (l : Live H V U W G A D J S (insert x R) g c)
    (sx : S x ⊆ U) {B : Colors n} (bc : B ⊆ c) (sb : (S x).card = 2 * B.card)
    (jc : J ⊆ c \ B) (cnt : ((c \ B) \ D).card = (c \ D).card - B.card)
    {M : Graph n} (mg : M ⊆ g) (ms : M ⊆ pairs (S x)) (mw : Disjoint M (pairs W))
    (md : ∀ y, (nb M y).card ≤ 1) (t : tiles H (hubEdges g x ∪ M) B) :
    Live H V U W G A D J S R (g \ (hubEdges g x ∪ M)) (c \ B) := by
  have e : nb g x = S x := by rw [l.spec x hx, if_pos (Finset.mem_insert_self _ _)]
  have xu := (Finset.mem_sdiff.mp hx).2
  have s : nb g x ⊆ U := by rw [e];exact sx
  have fg : hubEdges g x ∪ M ⊆ g := Finset.union_subset (Finset.filter_subset _ _) mg
  have dis : Disjoint (hubEdges g x ∪ M) (pairs W) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    rcases Finset.mem_union.mp hi with a|a
    · exact Finset.disjoint_left.mp (star_dis xu g) a (pairs.mono wu hi')
    · exact Finset.disjoint_left.mp mw a hi'
  refine ⟨remain u l.good fg bc t,Finset.sdiff_subset.trans l.ca,jc,?_,?_,?_,
    fun rest => l.carry (prepend fg bc t dis rest)⟩
  · have o := outside_star l.good.1 s hx (ms.trans (pairs.mono sx))
    rw [e] at o
    have := l.count
    omega
  · intro z hz
    rw [no_change l.good.1 s (Finset.mem_sdiff.mp hz).2 (ms.trans (pairs.mono sx)),
      l.spec z hz]
    by_cases a : z = x <;> simp [a,nx]
  intro y hy
  have d : (U ∩ nb M y).card ≤ if y ∈ S x then 1 else 0 := by
    split
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (md y)
    next h =>
      rw [show nb M y = ∅ from Finset.eq_empty_iff_forall_notMem.mpr
        (fun _ he => h (pair_mem.mp (ms (nb_mem.mp he).2)).1)]
      simp
  have loss := lost_step xu hy (Finset.Subset.refl _) mg (G := g)
  rw [misses hy,misses hy] at loss
  have nat : deg (pairs U \ (g \ (hubEdges g x ∪ M))) y + col R S y ≤
      deg (pairs U \ g) y + col (insert x R) S y := by rw [col_step nx]; omega
  exact le_trans (by exact_mod_cast nat) (l.miss y hy)

set_option maxHeartbeats 1400000 in
private theorem close_stars {H : SystemH n} {V U W : Points n} {G : Graph n}
    {A D J C : Colors n} {S : Fin n → Points n} {b : ℕ} (rain : RainbowAt b)
    (a : Ample V U b) (u : uniform H) (wu : W ⊆ U)
    (jd : J ⊆ D) (ja : J ⊆ A) (js : J.card ≤ quota (shrink U.card)) (ac : A ⊆ C)
    (v : valid V G A) (nr : near (rho^2) G U) (s : Suitable H V U W C S)
    (spec : ∀ x ∈ V \ U, nb G x = S x)
    (co : 2 * (A \ D).card ≤ outside V U G) : target_pk011 H U W G A D J := by
  let X := V \ U
  let T := X ×ˢ U
  have xv : (X.card : ℝ) ≤ V.card := by
    exact_mod_cast (Finset.card_le_card (show X ⊆ V from Finset.sdiff_subset))
  have uv : (U.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card a.uv
  have room : (T.card : ℝ) < Real.exp (tiny/32 * (tiny/2) * V.card) := by
    have vv : (1:ℝ) ≤ V.card := by
      have h := a.big
      have := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) V.card) tiny_one
      linarith
    rw [show T.card = X.card * U.card from Finset.card_product _ _,Nat.cast_mul]
    refine lt_of_le_of_lt ?_ a.room
    calc
      _ ≤ (V.card : ℝ) * V.card := mul_le_mul xv uv (by positivity) (by positivity)
      _ ≤ (V.card : ℝ)^6 := by rw [← sq]; exact pow_le_pow_right₀ vv (by decide)
  let P (R : Points n) (g : Graph n) := ∃ c, Live H V U W G A D J S R g c
  let F (R : Points n) (g : Graph n) (i : Fin n × Fin n) :=
    penalty S R g i - credit V U
  have p₀ : P X G := by
    refine ⟨A,v,Finset.Subset.refl _,ja,co,fun x hx => ?_,fun y hy => ?_,id⟩
    · rw [spec x hx,if_pos hx]
    · have d := nr y hy
      have m := s.few y hy
      have l := a.lo
      change (deg (pairs U \ G) y : ℝ) + col (V \ U) S y ≤ _
      norm_num [rho,theta,scale] at d m l ⊢
      linarith
  have f₀ : ∀ i ∈ T, F X G i ≤ 0 := by
    rintro ⟨z,y⟩ h
    obtain ⟨hz,hy⟩ := Finset.mem_product.mp h
    have d : ((S z \ nb G y).card : ℝ) ≤ deg (pairs U \ G) y + (1:ℝ) := by
      have e := Finset.card_le_card (lift_sub (s.sub z hz) (nb G y))
      rw [misses hy] at e
      exact_mod_cast e
    have t := mul_le_mul_of_nonneg_left (s.few y hy)
      (show 0 ≤ price by norm_num [price,rho,theta,scale])
    simp only [F,penalty,credit,if_pos hz]
    dsimp only [X]
    linarith [nr y hy]
  suffices ∃ g, P ∅ g ∧ ∀ i ∈ T, F ∅ g i ≤ tiny * V.card by
    obtain ⟨g,⟨c,l⟩,_⟩ := this
    exact live_end l
  refine walk tiny_pos tiny_one X T xv room P F G p₀ f₀ ?_
  rintro x R nx hX g ⟨c,l⟩ low w hw
  have hx := hX (Finset.mem_insert_self _ _)
  have e : nb g x = S x := by rw [l.spec x hx, if_pos (Finset.mem_insert_self _ _)]
  have nn : near (theta^2) g U := by
    intro y hy
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (l.miss y hy)
  have need' := need a js l.good nn
  have ev := l.good.2.1 x
  rw [← nb_deg l.good.1,e] at ev
  obtain ⟨k,hk⟩ := ev
  have kv : k + J.card ≤ c.card := by
    have := Finset.card_le_card ((s.sub x hx).trans a.uv)
    omega
  obtain ⟨B,bc,cb,jb,cnt⟩ := choose_block (D := D) jd l.jc kv
  have sb : (S x).card = 2 * B.card := by omega
  have bb : b ≤ (S x).card := by
    have r := s.lo x hx
    have d := a.rb
    suffices (b : ℝ) ≤ (S x).card by exact_mod_cast this
    linarith
  obtain ⟨k',kp,sk,T',ed,uq,sep⟩ := rain (S x) B (links H g W (S x) x) bb sb
    (fun i hi => link_ready a s hx
      (fun y hy => low (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)) (ac (l.ca (bc hi))))
  let M (j : Fin k') := B.image (T' j)
  have mt (j) (i) (hi : i ∈ B) := Finset.mem_filter.mp (ed j i hi)
  have ms : ∀ j, M j ⊆ pairs (S x) := by
    intro j p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (mt j i hi).1
  have mg : ∀ j, M j ⊆ g := by
    intro j p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (mt j i hi).2.2.1
  have mw : ∀ j, Disjoint (M j) (pairs W) := by
    intro j
    apply Finset.disjoint_left.mpr
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (mt j i hi).2.2.2
  have dis : ∀ j l, j ≠ l → Disjoint (M j) (M l) := by
    intro j p ne
    apply Finset.disjoint_left.mpr
    intro q h₁ h₂
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨i',hi',eq⟩ := Finset.mem_image.mp h₂
    exact sep j p ne i hi i' hi' eq.symm
  have tile (j) : tiles H (hubEdges g x ∪ M j) B ∧ ∀ y, (nb (M j) y).card ≤ 1 := by
    refine star_match l.good.1 (Finset.mem_sdiff.mp hx).2 (by rw [e];exact s.sub x hx)
      (T := T' j) ?_ ?_
    · intro i hi; rw [e];exact ⟨(mt j i hi).1,(mt j i hi).2.1⟩
    · rw [e]; exact uq j
  let g' j := g \ (hubEdges g x ∪ M j)
  let d j i := F R (g' j) i - F (insert x R) g i
  have ok : ∀ i ∈ T, (∀ j, -2 ≤ d j i ∧ d j i ≤ 2) ∧ ∑ j, d j i ≤ 0 := by
    rintro ⟨z,y⟩ h
    obtain ⟨hz,hy⟩ := Finset.mem_product.mp h
    have shift (u v k : ℝ) : (u - k) - (v - k) = u - v := by ring
    simp only [d,F,shift]
    exact penalty_step s hx nx sk mg ms (fun j => (tile j).2) dis hz hy
  obtain ⟨j,_,good⟩ := avg_choice Finset.univ T ⟨⟨0,kp⟩,Finset.mem_univ _⟩
    w hw d (fun i hi => (ok i hi).2)
  exact ⟨g' j,⟨_,extend_live u wu nx hx l (s.sub x hx) bc sb jb (by rw [cb]; exact cnt)
    (mg j) (ms j) (mw j) (tile j).2 (tile j).1⟩,fun i hi => (ok i hi).1 j,good⟩

/- Supply_pk011 describes reserved neighborhoods. Repair allows a small perturbation while edges with both ends outside U are still present. -/
private def bad_pk011 (V U : Points n) (G : Graph n) := G ∩ pairs (V \ U)

private structure Supply_pk011 (H : SystemH n) (V U W : Points n) (C : Colors n)
    (R : Fin n → Points n) : Prop where
  sub : ∀ x ∈ V \ U, R x ⊆ U
  lo : ∀ x ∈ V \ U, 0.99 * rho * U.card ≤ (R x).card
  hi : ∀ x ∈ V \ U, ((R x).card : ℝ) ≤ 1.01 * rho * U.card
  wt : ∀ x ∈ V \ U, ((R x ∩ W).card : ℝ) ≤ 0.005 * rho * U.card
  cross : ∀ x ∈ V \ U, ∀ z ∈ V \ U, x ≠ z →
    ((R x ∩ R z).card : ℝ) ≤ 2 * rho^2 * U.card
  joint : ∀ x ∈ V \ U, ∀ z ∈ V \ U, x ≠ z → ∀ i ∈ C,
    0.60 * rho^2 * U.card ≤ ((R x ∩ (R z ∩ hit (H i) U x z)).card : ℝ)
  rich : ∀ x ∈ V \ U, ∀ y ∈ U, ∀ i ∈ C,
    0.72 * rho * U.card ≤ ((R x ∩ hit (H i) U x y).card : ℝ)
  few : ∀ y ∈ U, (col (V \ U) R y : ℝ) ≤ 2 * rho * V.card

private structure Repair (V U : Points n) (G : Graph n) (A D : Colors n)
    (R : Fin n → Points n) : Prop where
  count : 2 * (A \ D).card + 4 * (bad_pk011 V U G).card ≤ outside V U G
  loss : ∀ x ∈ V \ U,
    ((R x \ nb G x).card : ℝ) + deg (bad_pk011 V U G) x ≤ 3 * tiny * V.card
  extra : ∀ x ∈ V \ U, ((nb G x \ R x).card : ℝ) ≤ 3 * tiny * V.card
  few : ∀ y ∈ U, (col (V \ U) (nb G) y : ℝ) ≤ 3 * rho * V.card

private theorem inter_bd {α : Type} [DecidableEq α] (A B C : Finset α) :
    (A ∩ C).card ≤ (B ∩ C).card + (A \ B).card := by
  have p : A ∩ C ⊆ (B ∩ C) ∪ (A \ B) := by
    intro i hi
    simp at hi ⊢
    tauto
  exact (Finset.card_le_card p).trans (Finset.card_union_le _ _)

private theorem inter_real {α : Type} [DecidableEq α] (A B C : Finset α) :
    ((A ∩ C).card : ℝ) ≤ ((B ∩ C).card : ℝ) + (A \ B).card := by
  exact_mod_cast inter_bd A B C

private theorem card_diff_real {α : Type} [DecidableEq α] (A B : Finset α) :
    (A.card : ℝ) ≤ B.card + ((A \ B).card : ℝ) := by
  have p : A ⊆ B ∪ (A \ B) := by intro x hx; simp [hx]
  exact_mod_cast (Finset.card_le_card p).trans (Finset.card_union_le _ _)

set_option maxHeartbeats 1800000 in
private theorem good_after {H : SystemH n} {V U W : Points n} {G : Graph n}
    {A D C : Colors n} {R : Fin n → Points n} {b : ℕ} (a : Ample V U b)
    (v : valid V G A) (s : Supply_pk011 H V U W C R) (r : Repair V U G A D R)
    (e : bad_pk011 V U G = ∅) : Suitable H V U W C (nb G) := by
  have l := a.lo
  have lost : ∀ x ∈ V \ U, ((R x \ nb G x).card : ℝ) ≤ 3 * tiny * V.card :=
    fun x hx => (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (r.loss x hx)
  refine ⟨?_,?_,?_,?_,?_,?_,r.few⟩
  · intro x hx y hy
    by_contra hn
    have h : ({x,y} : Points n) ∈ bad_pk011 V U G :=
      Finset.mem_inter.mpr ⟨(nb_mem.mp hy).2,pair_mem.mpr
        ⟨hx,Finset.mem_sdiff.mpr ⟨nb_sub v.1 x hy,hn⟩,(nb_mem.mp hy).1⟩⟩
    rw [e] at h
    exact Finset.notMem_empty _ h
  · intro x hx
    have h := s.lo x hx
    have d := lost x hx
    norm_num [tiny,rho,theta,scale] at l d h ⊢
    linarith [card_diff_real (R x) (nb G x)]
  · intro x hx
    have h := s.hi x hx
    have d := r.extra x hx
    norm_num [tiny,rho,theta,scale] at l d h ⊢
    linarith [card_diff_real (nb G x) (R x)]
  · intro x hx
    have h := s.wt x hx
    have d := r.extra x hx
    norm_num [tiny,rho,theta,scale] at l d h ⊢
    linarith [inter_real (nb G x) (R x) W]
  · intro x hx z hz ne
    have h := s.cross x hx z hz ne
    have d := r.extra x hx
    have c := r.extra z hz
    have p := inter_real (nb G z) (R z) (R x)
    rw [Finset.inter_comm (nb G z),Finset.inter_comm (R z)] at p
    norm_num [tiny,rho,theta,scale] at l d c h ⊢
    linarith [inter_real (nb G x) (R x) (nb G z)]
  intro x hx y hy i hi
  have h := s.rich x hx y hy i hi
  have d := lost x hx
  norm_num [tiny,rho,theta,scale] at l d h ⊢
  linarith [inter_real (R x) (nb G x) (hit (H i) U x y)]

set_option maxHeartbeats 1800000 in
private theorem use_joint {H : SystemH n} {V U W : Points n} {G : Graph n}
    {A D C : Colors n} {R : Fin n → Points n} {b : ℕ} (a : Ample V U b)
    (s : Supply_pk011 H V U W C R) (r : Repair V U G A D R)
    {x z : Fin n} (hx : x ∈ V \ U) (hz : z ∈ V \ U) (ne : x ≠ z)
    {i : Hue n} (hi : i ∈ C) :
    ∃ y ∈ U, y ∈ nb G x ∧ y ∈ nb G z ∧ (insert y {x,z} : Points n) ∈ H i := by
  let P := R x ∩ (R z ∩ hit (H i) U x z)
  let L := (R x \ nb G x) ∪ (R z \ nb G z)
  have nt : ¬ P ⊆ L := by
    intro h
    have one := r.loss x hx
    have two := r.loss z hz
    have t := s.joint x hx z hz ne i hi
    have e : (P.card : ℝ) ≤ (R x \ nb G x).card + ((R z \ nb G z).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)
    have l := a.lo
    have b' := a.big
    have g₁ := Nat.cast_nonneg (α := ℝ) (deg (bad_pk011 V U G) x)
    have g₂ := Nat.cast_nonneg (α := ℝ) (deg (bad_pk011 V U G) z)
    unfold P at e
    norm_num [tiny,rho,theta,scale] at one two t l b'
    linarith
  have ee : ∃ y ∈ P, y ∉ L := by
    by_contra! h
    exact nt (fun _ hy => h _ hy)
  obtain ⟨y,hy,hn⟩ := ee
  simp only [P,L,hit,Finset.mem_inter,Finset.mem_filter,Finset.mem_union,
    Finset.mem_sdiff] at hy hn
  exact ⟨y,by tauto⟩

private theorem singleton_tiles {H : SystemH n} {t : Points n} {i : Hue n}
    (ht : t ∈ H i) : tiles H (pairs t) {i} := by
  refine ⟨fun _ => t,?_,?_⟩
  · simpa using ht
  intro e ec
  refine ⟨fun _ _ s => Finset.mem_powersetCard.mpr ⟨s,ec⟩,fun he => ?_⟩
  exact ⟨i,⟨Finset.mem_singleton_self _,(Finset.mem_powersetCard.mp he).1⟩,
    fun _ h => Finset.mem_singleton.mp h.1⟩

private theorem triple_pairs {x z y : Fin n} (hx : x ≠ y) (hz : z ≠ y) (ne : x ≠ z) :
    pairs (insert y {x,z} : Points n) = {{x,z},{x,y},{z,y}} := by
  ext e
  constructor
  · intro h
    obtain ⟨sub,c⟩ := Finset.mem_powersetCard.mp h
    have fc : ({x,z} : Points n).card = 2 := by simp [ne]
    rcases (split_hub c fc).mp sub with rfl|⟨w,hw,_,rfl⟩
    · simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> rw [Finset.pair_comm y] <;> simp
  intro h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> simp [pair_mem,ne,hx,hz]

/- A triangle on an exterior edge and a point of U costs four exterior incidences. Each affected row pays for at most one lost reserved neighbor. -/
set_option maxHeartbeats 1800000 in
private theorem mend_step {V U : Points n} {G : Graph n} {A D : Colors n}
    {R : Fin n → Points n} (r : Repair V U G A D R)
    (ru : ∀ t ∈ V \ U, R t ⊆ U)
    {x z y : Fin n} (hx : x ∈ V \ U) (hz : z ∈ V \ U) (ne : x ≠ z)
    (hy : y ∈ U) (eg : ({x,z} : Points n) ∈ G)
    (yx : y ∈ nb G x) (yz : y ∈ nb G z) (i : Hue n) :
    let F := pairs (insert y {x,z} : Points n)
    F ⊆ G ∧ Disjoint F (pairs U) ∧
    (bad_pk011 V U (G \ F)).card < (bad_pk011 V U G).card ∧
      Repair V U (G \ F) (A \ {i}) D R := by
  let X := V \ U
  let E : Points n := {x,z}
  let F := pairs (insert y {x,z} : Points n)
  have xn := (Finset.mem_sdiff.mp hx).2
  have zn := (Finset.mem_sdiff.mp hz).2
  have yn : y ∉ X := fun h => (Finset.mem_sdiff.mp h).2 hy
  have xy := (nb_mem.mp yx).1
  have zy := (nb_mem.mp yz).1
  have form : F = {E,{x,y},{z,y}} := triple_pairs xy zy ne
  have fg : F ⊆ G := by
    rw [form]
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,E,eg,(nb_mem.mp yx).2,(nb_mem.mp yz).2]
  have dis : Disjoint F (pairs U) := by
    apply Finset.disjoint_left.mpr
    intro p hp
    rw [form] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> simp [E,pair_mem,xn,zn]
  have eB : ({E} : Graph n) ⊆ bad_pk011 V U G :=
    Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨eg,pair_mem.mpr ⟨hx,hz,ne⟩⟩)
  have bb : bad_pk011 V U (G \ F) = bad_pk011 V U G \ {E} := by
    ext p
    by_cases h : p ∈ pairs X
    · have ex : p ≠ ({x,y} : Points n) := fun e =>
        yn (pair_mem.mp (e ▸ h : ({x,y} : Points n) ∈ pairs X)).2.1
      have ez : p ≠ ({z,y} : Points n) := fun e =>
        yn (pair_mem.mp (e ▸ h : ({z,y} : Points n) ∈ pairs X)).2.1
      simp only [bad_pk011,form,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_insert,
        Finset.mem_singleton,ex,ez]
      tauto
    · simp [bad_pk011,show p ∉ pairs (V \ U) from h]
  have size : (bad_pk011 V U (G \ F)).card + 1 = (bad_pk011 V U G).card := by
    rw [bb]
    have le := Finset.card_le_card eB
    rw [Finset.card_sdiff_of_subset eB, Finset.card_singleton]
    rw [Finset.card_singleton] at le
    omega
  have rows : ∀ t ∈ X, deg F t ≤ (if t = x then 2 else 0) + (if t = z then 2 else 0) := by
    intro t ht
    have ty : t ≠ y := fun h => yn (h ▸ ht)
    by_cases tx : t = x
    · subst t
      have a := deg_pairs (V := (insert y {x,z} : Points n)) (x := x) (by simp)
      have b : (insert y {x,z} : Points n).card = 3 := by simp [xy.symm,zy.symm,ne]
      change deg F x + 1 = _ at a
      rw [b] at a
      simp only [if_true,if_neg ne]
      omega
    by_cases tz : t = z
    · subst t
      have a := deg_pairs (V := (insert y {x,z} : Points n)) (x := z) (by simp)
      have b : (insert y {x,z} : Points n).card = 3 := by simp [xy.symm,zy.symm,ne]
      change deg F z + 1 = _ at a
      rw [b] at a
      simp only [if_true,if_neg ne.symm]
      omega
    rw [deg_out (Finset.Subset.refl _) (show t ∉ (insert y {x,z} : Points n) by
      simp [ty,tx,tz])]
    exact Nat.zero_le _
  have cost : outside V U F ≤ 4 := by
    have e := Finset.sum_le_sum rows
    rw [Finset.sum_add_distrib] at e
    simpa [outside,X,hx,hz] using e
  have out : outside V U (G \ F) + outside V U F = outside V U G := by
    unfold outside
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => deg_sub fg t
  change F ⊆ G ∧ Disjoint F (pairs U) ∧ (bad_pk011 V U (G \ F)).card < (bad_pk011 V U G).card ∧
    Repair V U (G \ F) (A \ {i}) D R
  refine ⟨fg,dis,by omega,?_,?_,?_,?_⟩
  · have h : ((A \ {i}) \ D).card ≤ (A \ D).card :=
      Finset.card_le_card (lift_sub Finset.sdiff_subset D)
    have := r.count
    omega
  · intro t ht
    have loss : (R t ∩ nb F t).card ≤ deg {E} t := by
      by_cases a : t ∈ E
      · have sub : R t ∩ nb F t ⊆ {y} := by
          intro q h
          obtain ⟨rq,hq⟩ := Finset.mem_inter.mp h
          have qu := ru t ht rq
          have tx : t ≠ y := fun e => yn (e ▸ ht)
          have d : q ∈ (insert y {x,z} : Points n) := nb_sub (Finset.Subset.refl _) t hq
          simp only [Finset.mem_insert,Finset.mem_singleton] at d
          rcases d with rfl | rfl | rfl
          · simp
          · contradiction
          · contradiction
        have h : 1 ≤ deg {E} t := Finset.card_pos.mpr
          ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, a⟩⟩
        exact le_trans (by simpa only [Finset.card_singleton] using Finset.card_le_card sub) h
      have tt : t ∉ (insert y {x,z} : Points n) :=
        fun h => (Finset.mem_insert.mp h).elim (fun e => yn (e ▸ ht)) a
      have hh : nb F t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun _ h => tt (pair_mem.mp (nb_mem.mp h).2).1
      simp [hh]
    have prev := deg_sub eB t
    rw [← bb] at prev
    have setle : R t \ nb (G \ F) t ⊆ (R t \ nb G t) ∪ (R t ∩ nb F t) := by
      rw [nb_diff]
      intro q h
      simp at h ⊢
      tauto
    have nat := (Finset.card_le_card setle).trans (Finset.card_union_le _ _)
    have bd : (R t \ nb (G \ F) t).card + deg (bad_pk011 V U (G \ F)) t ≤
        (R t \ nb G t).card + deg (bad_pk011 V U G) t := by omega
    exact le_trans (by exact_mod_cast bd) (r.loss t ht)
  · intro t ht
    have h := Finset.card_le_card (lift_sub (nb_mono (G := G \ F) Finset.sdiff_subset t) (R t))
    exact le_trans (Nat.cast_le.mpr h) (r.extra t ht)
  intro q hq
  have le : col (V \ U) (nb (G \ F)) q ≤ col (V \ U) (nb G) q := by
    refine Finset.card_le_card ?_
    intro t ht
    obtain ⟨ht,h⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨ht,nb_mono Finset.sdiff_subset t h⟩
  exact le_trans (Nat.cast_le.mpr le) (r.few q hq)


set_option maxHeartbeats 1800000 in
private theorem repair_all {H : SystemH n} {V U W : Points n} {G : Graph n}
    {A D J C : Colors n} {R : Fin n → Points n} {b : ℕ} (rain : RainbowAt b)
    (a : Ample V U b) (u : uniform H) (wu : W ⊆ U)
    (jd : J ⊆ D) (js : J.card ≤ quota (shrink U.card))
    (s : Supply_pk011 H V U W C R)
    (ja : J ⊆ A) (ac : A ⊆ C) (v : valid V G A)
    (nr : near (rho^2) G U) (r : Repair V U G A D R) : target_pk011 H U W G A D J := by
  suffices ∀ k : ℕ, ∀ (g : Graph n) (c : Colors n), (bad_pk011 V U g).card ≤ k →
      J ⊆ c → c ⊆ C → valid V g c → near (rho^2) g U → Repair V U g c D R →
      target_pk011 H U W g c D J from this _ G A le_rfl ja ac v nr r
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g c size jc cc good ng rg
    by_cases e : bad_pk011 V U g = ∅
    · have co := rg.count
      rw [e,Finset.card_empty] at co
      exact close_stars rain a u wu jd jc js cc good ng (good_after a good s rg e)
        (fun _ _ => rfl) (by omega)
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr e
    obtain ⟨gp,pp⟩ := Finset.mem_inter.mp hp
    obtain ⟨x,hx,z,hz,ne,rfl⟩ := unpack pp
    have enough : (c \ J).Nonempty := by
      have small : near (theta^2) g U := fun t ht =>
        (ng t ht).trans (mul_le_mul_of_nonneg_right
          (by norm_num [theta,rho,scale]) (Nat.cast_nonneg _))
      have cap := need a js good small
      have big := Finset.card_pos.mpr (show V.Nonempty from ⟨x,(Finset.mem_sdiff.mp hx).1⟩)
      rw [← Finset.card_pos,Finset.card_sdiff_of_subset jc]
      omega
    obtain ⟨i,hi⟩ := enough
    obtain ⟨ic,ni⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨y,hy,yx,yz,hit'⟩ := use_joint a s rg hx hz ne (cc ic)
    let F := pairs (insert y {x,z} : Points n)
    obtain ⟨fg,dis,lt,repair⟩ := mend_step rg s.sub hx hz ne hy gp yx yz i
    have bc : ({i} : Colors n) ⊆ c := Finset.singleton_subset_iff.mpr ic
    have tile : tiles H F {i} := singleton_tiles hit'
    have safe : J ⊆ c \ {i} := by
      intro j hj
      exact Finset.mem_sdiff.mpr ⟨jc hj,fun h => ni ((Finset.mem_singleton.mp h) ▸ hj)⟩
    have next : near (rho^2) (g \ F) U := by
      unfold near
      rw [agree_step dis]
      exact ng
    exact prepend fg bc tile (dis.mono_right (pairs.mono wu))
      (ih _ (lt.trans_le size) _ _ le_rfl safe (Finset.sdiff_subset.trans cc)
        (remain u good fg bc tile) next repair)

/- Keep all available pairs on U and the chosen cross edges out of the first packing. -/
private def shield (G : Graph n) (U : Points n) (R : Fin n → Points n) :=
  G.filter (fun e => ∀ x y : Fin n, e = {x,y} → x ∉ U → y ∈ R x)

private theorem shield_inner {G : Graph n} (U : Points n) (R : Fin n → Points n) :
    pairs U \ shield G U R = pairs U \ G := by
  ext e
  have h : e ∈ pairs U → e ∈ G → e ∈ shield G U R := by
    intro p g
    refine Finset.mem_filter.mpr ⟨g,?_⟩
    rintro x y rfl u
    exact (u (pair_mem.mp p).1).elim
  have sub : e ∈ shield G U R → e ∈ G := fun h => (Finset.mem_filter.mp h).1
  simp only [Finset.mem_sdiff]
  tauto

private theorem shield_row {G : Graph n} {U : Points n} {R : Fin n → Points n}
    {x : Fin n} (xu : x ∉ U) (ru : R x ⊆ U) (rg : R x ⊆ nb G x) :
    nb (shield G U R) x = R x := by
  ext y
  constructor
  · intro h
    exact (Finset.mem_filter.mp (nb_mem.mp h).2).2 x y rfl xu
  intro h
  obtain ⟨ne,eg⟩ := nb_mem.mp (rg h)
  refine nb_mem.mpr ⟨ne,Finset.mem_filter.mpr ⟨eg,?_⟩⟩
  intro z t eq zu
  have ez : z ∈ ({x,y} : Points n) := by rw [eq];simp
  have ze : z = x := (Finset.mem_insert.mp ez).resolve_right
    (fun e => zu ((Finset.mem_singleton.mp e).symm ▸ ru h))
  subst z
  have ey : y ∈ ({x,t} : Points n) := by rw [← eq];simp
  have yt := Finset.mem_singleton.mp ((Finset.mem_insert.mp ey).resolve_left ne.symm)
  exact yt ▸ h

set_option maxHeartbeats 1800000 in
private theorem shield_bounds {H : SystemH n} {V U W : Points n} {G : Graph n}
    {C : Colors n} {R : Fin n → Points n} (g : G ⊆ pairs V)
    (s : Supply_pk011 H V U W C R) (rg : ∀ x ∈ V \ U, R x ⊆ nb G x)
    (y : Fin n) (hy : y ∈ V) :
    (deg (shield G U R) y : ℝ) ≤ U.card + 2 * rho * V.card := by
  have p : shield G U R ⊆ pairs V := (Finset.filter_subset _ _).trans g
  rw [← nb_deg p]
  by_cases a : y ∈ U
  · have sub : nb (shield G U R) y ⊆ U ∪ (V \ U).filter (fun x => y ∈ R x) := by
      intro x hx
      by_cases h : x ∈ U
      · exact Finset.mem_union_left _ h
      have xv := Finset.mem_sdiff.mpr ⟨nb_sub p y hx,h⟩
      have z := nb_symm.mp hx
      rw [shield_row h (s.sub x xv) (rg x xv)] at z
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xv,z⟩)
    have bound : ((nb (shield G U R) y).card : ℝ) ≤ U.card + (col (V \ U) R y : ℝ) := by
      exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    exact bound.trans (add_le_add_right (s.few y a) _)
  have hv := Finset.mem_sdiff.mpr ⟨hy,a⟩
  rw [shield_row a (s.sub y hv) (rg y hv)]
  have d : ((R y).card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card (s.sub y hv)
  have r := rho_pos
  exact d.trans (le_add_of_nonneg_right (by positivity))

set_option maxHeartbeats 1800000 in
private theorem outside_lower {H : SystemH n} {V U W : Points n} {G : Graph n}
    {C : Colors n} {R : Fin n → Points n} {b : ℕ} (a : Ample V U b)
    (g : G ⊆ pairs V) (s : Supply_pk011 H V U W C R)
    (rg : ∀ x ∈ V \ U, R x ⊆ nb G x) :
    rho * U.card * V.card / 2 ≤ (outside V U G : ℝ) := by
  have d : ∀ x ∈ V \ U, 0.99 * rho * U.card ≤ (deg G x : ℝ) := by
    intro x hx
    rw [← nb_deg g]
    exact (s.lo x hx).trans (Nat.cast_le.mpr (Finset.card_le_card (rg x hx)))
  have sum := Finset.sum_le_sum d
  rw [Finset.sum_const, nsmul_eq_mul,← Nat.cast_sum] at sum
  have xv : (0.9:ℝ) * V.card ≤ (V \ U).card := by
    have e := a.hi
    rw [Finset.card_sdiff_of_subset a.uv,Nat.cast_sub (Finset.card_le_card a.uv)]
    norm_num [theta,scale] at e
    linarith [Nat.cast_nonneg (α := ℝ) V.card]
  have r := rho_pos
  refine le_trans ?_ sum
  have z := mul_le_mul_of_nonneg_right xv
    (show 0 ≤ 0.99 * rho * U.card by positivity)
  ring_nf at z ⊢
  linarith [show 0 ≤ rho * U.card * V.card by positivity]

set_option maxHeartbeats 1800000 in
private theorem outside_split {V U : Points n} {G : Graph n} (g : G ⊆ pairs V) :
    (G \ pairs U).card ≤ outside V U G ∧ outside V U G ≤ 2 * (G \ pairs U).card := by
  let L := G \ pairs U
  have e : outside V U G = ∑ p ∈ L, (p ∩ (V \ U)).card := by
    rw [← incidence]
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [← nb_deg g,← nb_deg (Finset.sdiff_subset.trans g),nb_diff]
    have n : nb (pairs U) x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun _ h => (Finset.mem_sdiff.mp hx).2 (pair_mem.mp (nb_mem.mp h).2).1
    simp [n]
  have h : ∀ p ∈ L, 1 ≤ (p ∩ (V \ U)).card ∧ (p ∩ (V \ U)).card ≤ 2 := by
    intro p hp
    obtain ⟨pg,pu⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨sub,c⟩ := Finset.mem_powersetCard.mp (g pg)
    refine ⟨?_,(Finset.card_le_card Finset.inter_subset_left).trans c.le⟩
    apply Finset.card_pos.mpr
    by_contra hn
    apply pu
    refine Finset.mem_powersetCard.mpr ⟨?_,c⟩
    intro x hx
    by_contra f
    exact hn ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_sdiff.mpr ⟨sub hx,f⟩⟩⟩
  rw [e]
  constructor
  · simpa [L] using (Finset.sum_le_sum (s := L) fun p hp => (h p hp).1)
  · simpa [L,mul_comm] using (Finset.sum_le_sum (s := L) fun p hp => (h p hp).2)

private theorem split_eq {α : Type} [DecidableEq α] (A B : Finset α) :
    A.card + (B \ A).card = B.card + (A \ B).card := by
  have e : A ∪ (B \ A) = B ∪ (A \ B) := by ext; simp; tauto
  have h := congrArg Finset.card e
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_sdiff.mp b).2 a),Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp b).2 a)] at h
  exact h

private theorem enough_held {H : SystemH n} {V U W : Points n} {G : Graph n}
    {C : Colors n} {R : Fin n → Points n} {b : ℕ} (a : Ample V U b)
    (g : G ⊆ pairs V) (s : Supply_pk011 H V U W C R)
    (rg : ∀ x ∈ V \ U, R x ⊆ nb G x) (nr : near (rho^2) G U) :
    (pairs U).card ≤ G.card := by
  have l := outside_lower a g s rg
  have ub : (outside V U G : ℝ) ≤ 2 * ((G \ pairs U).card : ℝ) := by
    exact_mod_cast (outside_split (U := U) g).2
  have miss := few_edges (G := pairs U \ G) Finset.sdiff_subset nr
  have z := mul_le_mul_of_nonneg_left (a.hi) (Nat.cast_nonneg (α := ℝ) U.card)
  have h : ((pairs U \ G).card : ℝ) ≤ (G \ pairs U).card := by
    norm_num [rho,theta,scale] at l miss z
    ring_nf at l miss z
    linarith [show 0 ≤ (U.card : ℝ) * V.card by positivity]
  have h' : (pairs U \ G).card ≤ (G \ pairs U).card := by exact_mod_cast h
  have := split_eq G (pairs U)
  omega

/- The exterior incidence count pays for both the colors outside D and the remaining repairs. The initial packing only takes colors outside D. -/
set_option maxHeartbeats 1800000 in
private theorem start_count {H : SystemH n} {V U W : Points n} {g : Graph n}
    {A D C : Colors n} {R : Fin n → Points n} {b : ℕ} (a : Ample V U b)
    (v : valid V g A) (s : Supply_pk011 H V U W C R)
    (rg : ∀ x ∈ V \ U, R x ⊆ nb g x)
    (da : D ⊆ A) (ds : D.card = quota U.card)
    (sm : ∀ x ∈ V, (deg (bad_pk011 V U g) x : ℝ) ≤ 3 * tiny * V.card) :
    2 * (A \ D).card + 4 * (bad_pk011 V U g).card ≤ outside V U g := by
  have h : 3 * (A \ D).card ≤ outside V U g + 2 := by
    have m := (outside_split (U := U) v.1).1
    have e := split_eq g (pairs U)
    have z := pair_quota U
    have c := v.2.2
    rw [Finset.card_sdiff_of_subset da,ds]
    omega
  have z := outside_lower a v.1 s rg
  have f := few_edges (G := bad_pk011 V U g) (Finset.inter_subset_left.trans v.1) sm
  have l := mul_le_mul_of_nonneg_right a.lo (Nat.cast_nonneg (α := ℝ) V.card)
  have big := a.big
  have vv : (1:ℝ) ≤ V.card :=
    big.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) tiny_one)
  have q := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) V.card)
  have e : (4:ℝ) + 12 * (bad_pk011 V U g).card ≤ (outside V U g : ℝ) := by
    norm_num [tiny,rho,theta,scale] at z f l big q
    ring_nf at z f l q
    linarith
  have e' : 4 + 12 * (bad_pk011 V U g).card ≤ outside V U g := by exact_mod_cast e
  omega

set_option maxHeartbeats 1800000 in
private theorem post_pack {H : SystemH n} {V U W : Points n} {G g : Graph n}
    {A D C : Colors n} {R : Fin n → Points n} {b : ℕ} (a : Ample V U b)
    (v : valid V g A) (s : Supply_pk011 H V U W C R)
    (rg : ∀ x ∈ V \ U, R x ⊆ nb G x)
    (da : D ⊆ A) (ds : D.card = quota U.card)
    (p : shield G U R ⊆ g)
    (sm : ∀ x ∈ V, (deg (g \ shield G U R) x : ℝ) ≤ 3 * tiny * V.card) :
    Repair V U g A D R := by
  let P := shield G U R
  have row : ∀ x ∈ V \ U, nb P x = R x := fun x hx =>
    shield_row (Finset.mem_sdiff.mp hx).2 (s.sub x hx) (rg x hx)
  have sub : ∀ x ∈ V \ U, R x ⊆ nb g x := fun x hx =>
    (row x hx) ▸ nb_mono p x
  have bd : bad_pk011 V U g ⊆ g \ P := by
    intro e he
    obtain ⟨eg,ex⟩ := Finset.mem_inter.mp he
    obtain ⟨x,hx,y,hy,ne,rfl⟩ := unpack ex
    refine Finset.mem_sdiff.mpr ⟨eg,fun h => ?_⟩
    have m := nb_mem.mpr ⟨ne,h⟩
    rw [row x hx] at m
    exact (Finset.mem_sdiff.mp hy).2 (s.sub x hx m)
  have bs : ∀ x ∈ V, (deg (bad_pk011 V U g) x : ℝ) ≤ 3 * tiny * V.card :=
    fun x hx => (Nat.cast_le.mpr (deg_mono bd x)).trans (sm x hx)
  have d : g \ P ⊆ pairs V := Finset.sdiff_subset.trans v.1
  refine ⟨start_count a v s sub da ds bs,?_,?_,?_⟩
  · intro x hx
    have empty : R x \ nb g x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun _ h => (Finset.mem_sdiff.mp h).2 (sub x hx (Finset.mem_sdiff.mp h).1)
    rw [empty]
    simpa using bs x (Finset.mem_sdiff.mp hx).1
  · intro x hx
    have h := sm x (Finset.mem_sdiff.mp hx).1
    change (deg (g \ P) x : ℝ) ≤ _ at h
    rwa [← nb_deg d,nb_diff,row x hx] at h
  intro y hy
  have incl : (V \ U).filter (fun x => y ∈ nb g x) ⊆
      (V \ U).filter (fun x => y ∈ R x) ∪ nb (g \ P) y := by
    intro x hx
    obtain ⟨hx,ny⟩ := Finset.mem_filter.mp hx
    by_cases h : y ∈ R x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
    apply Finset.mem_union_right
    rw [nb_symm,nb_diff,row x hx]
    exact Finset.mem_sdiff.mpr ⟨ny,h⟩
  have h : (col (V \ U) (nb g) y : ℝ) ≤ (col (V \ U) R y : ℝ) +
      (deg (g \ P) y : ℝ) := by
    rw [← nb_deg d]
    exact_mod_cast (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have sy := sm y (a.uv hy)
  have ry := s.few y hy
  dsimp [P] at h
  norm_num [tiny,rho,theta,scale] at sy ry ⊢
  linarith [Nat.cast_nonneg (α := ℝ) V.card]

private def NibbleAt (b : ℕ) : Prop :=
  ∀ {m : ℕ} (H : SystemH m) (V : Points m)
    (G : Graph m) (A : Colors m), b ≤ V.card → uniform H → dense G V →
    G.card = 3 * A.card → (∀ i ∈ A, weighted (H i) V G) →
    ∃ L ⊆ G, ∃ I ⊆ A, tiles H (G \ L) (A \ I) ∧
      ∀ x ∈ V, (deg L x : ℝ) ≤ tiny * V.card

set_option maxHeartbeats 1800000 in
private theorem pack_core {H : SystemH n} {V U W : Points n} {G : Graph n}
    {A D : Colors n} {R : Fin n → Points n} {b d : ℕ} (a : Ample V U b)
    (frac : Fractional) (pack : NibbleAt d) (big : d ≤ V.card)
    (u : uniform H) (v : valid V G A) (nr : near (theta^2) G V) (inr : near (rho^2) G U)
    (da : D ⊆ A) (ds : D.card = quota U.card) (richV : rich H A V V)
    (s : Supply_pk011 H V U W A R) (rg : ∀ x ∈ V \ U, R x ⊆ nb G x) :
    ∃ F ⊆ G, ∃ B ⊆ A, tiles H F B ∧ Disjoint F (pairs U) ∧ D ⊆ A \ B ∧
      shield G U R ⊆ G \ F ∧
      ∀ x ∈ V, (deg ((G \ F) \ shield G U R) x : ℝ) ≤ 3 * tiny * V.card := by
  let P := shield G U R
  have pg : P ⊆ G := Finset.filter_subset _ _
  have pr : near (rho^2) P U := by
    unfold near P
    rw [shield_inner]
    exact inr
  have cover : ∀ x ∈ V \ U, R x ⊆ nb P x := by
    intro x hx
    rw [show nb P x = R x from shield_row (Finset.mem_sdiff.mp hx).2 (s.sub x hx) (rg x hx)]
  have pc := enough_held a (pg.trans v.1) s cover pr
  let L := G \ P
  have k : L.card % 3 ≤ L.card := Nat.mod_le _ _
  obtain ⟨Z,zl,zc⟩ := take_set L k
  let E := L \ Z
  have ez : E.card = 3 * (L.card / 3) := by
    unfold E
    rw [Finset.card_sdiff_of_subset zl,zc]
    omega
  have eg : E ⊆ G := Finset.sdiff_subset.trans Finset.sdiff_subset
  have dn : dense E V := by
    refine ⟨eg.trans v.1,fun x hx => ?_⟩
    have sub : pairs V \ E ⊆ (pairs V \ G) ∪ P ∪ Z := by
      intro e h
      simp only [E,L,Finset.mem_sdiff,Finset.mem_union] at h ⊢
      tauto
    have nh : deg (pairs V \ E) x ≤ deg (pairs V \ G) x + deg P x + Z.card :=
      (deg_mono sub x).trans ((deg_union _ _ x).trans
        (Nat.add_le_add (deg_union _ _ x) (deg_card _ _)))
    have bound : (deg (pairs V \ E) x : ℝ) ≤
        deg (pairs V \ G) x + (deg P x : ℝ) + 2 := by
      have h : deg (pairs V \ E) x ≤ deg (pairs V \ G) x + deg P x + 2 := by omega
      exact_mod_cast h
    have h := shield_bounds v.1 s rg x hx
    have m := nr x hx
    have l := a.hi
    have y := a.big
    unfold P at bound
    norm_num [tiny,beta,rho,theta,scale] at h m l y ⊢
    linarith
  have ac : L.card / 3 ≤ (A \ D).card := by
    unfold L
    rw [Finset.card_sdiff_of_subset pg, Finset.card_sdiff_of_subset da,ds,v.2.2,
      ← pair_quota U]
    omega
  obtain ⟨I,ia,ic⟩ := take_set _ ac
  have ia' := ia.trans (show A \ D ⊆ A from Finset.sdiff_subset)
  obtain ⟨L',le',J',ji',tile,sm⟩ := pack H V E I big u dn (by rw [ic,ez])
    (fun i hi => frac V E (H i) dn (u i) (richV i (ia' hi)))
  have f : E \ L' ⊆ G := Finset.sdiff_subset.trans eg
  have dis : Disjoint (E \ L') (pairs U) := by
    apply Finset.disjoint_left.mpr
    intro e he eu
    have np : e ∉ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1).2
    have a : e ∈ pairs U \ shield G U R := Finset.mem_sdiff.mpr ⟨eu,np⟩
    rw [shield_inner] at a
    exact (Finset.mem_sdiff.mp a).2 (f he)
  refine ⟨_,f,_,Finset.sdiff_subset.trans ia',tile,dis,?_,?_,?_⟩
  · intro i hi
    exact Finset.mem_sdiff.mpr ⟨da hi,fun h =>
      (Finset.mem_sdiff.mp (ia (Finset.mem_sdiff.mp h).1)).2 hi⟩
  · intro p hp
    exact Finset.mem_sdiff.mpr ⟨pg hp,fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2 hp⟩
  intro x hx
  have sub : (G \ (E \ L')) \ P ⊆ L' ∪ Z := by
    intro e h
    simp only [E,L,Finset.mem_sdiff,Finset.mem_union] at h ⊢
    tauto
  have h := (deg_mono sub x).trans ((deg_union _ _ _).trans
    (Nat.add_le_add le_rfl (deg_card Z x)))
  have c : deg ((G \ (E \ L')) \ P) x ≤ deg L' x + 2 := by omega
  have d : (deg ((G \ (E \ L')) \ P) x : ℝ) ≤ deg L' x + (2:ℝ) := by exact_mod_cast c
  change (deg ((G \ (E \ L')) \ P) x : ℝ) ≤ _
  linarith [a.big,sm x hx]

/- Test common available neighbors together with color completions before restricting a sampled row to the available edges. -/
private def testSet (G : Graph n) (U : Points n) (h : Set (Points n)) (x z : Fin n) :=
  nb G x ∩ (nb G z ∩ hit h U x z)

set_option maxHeartbeats 1800000 in
private theorem test_size {H : SystemH n} {V U : Points n} {G : Graph n} {A : Colors n}
    (nr : near (theta^2) G V) (uv : U ⊆ V)
    (r : rich H A V U) {x z : Fin n} (hx : x ∈ V) (hz : z ∈ V) (ne : x ≠ z)
    {i : Hue n} (hi : i ∈ A) :
    density * U.card - 2 * (theta^2 * V.card + 1) ≤
      ((testSet G U (H i) x z).card : ℝ) := by
  let S := hit (H i) U x z
  have m : S ⊆ V := (Finset.filter_subset _ _).trans uv
  have s : S ⊆ testSet G U (H i) x z ∪ (V \ nb G x) ∪ (V \ nb G z) := by
    intro y hy
    have h := m hy
    change y ∈ S at hy
    simp only [testSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    dsimp [S] at hy
    tauto
  have f := (Finset.card_le_card s).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
  rw [misses hx,misses hz] at f
  have e : (S.card : ℝ) ≤ ((testSet G U (H i) x z).card : ℝ) +
      (deg (pairs V \ G) x + (1:ℝ)) + (deg (pairs V \ G) z + (1:ℝ)) := by
    exact_mod_cast f
  have c : density * U.card ≤ (S.card : ℝ) := r i hi x hx z hz ne
  linarith [nr x hx,nr z hz]

set_option maxHeartbeats 1800000 in
private theorem tests_room {V U : Points n} {G : Graph n} {A : Colors n}
    {b : ℕ} (a : Ample V U b) (v : valid V G A)
    {T : Finset (Points n)} (ht : T.card ≤ V.card + A.card * (V.card * V.card) + 2) :
    2 * (((V \ U).card : ℝ) + 1) * T.card * parts <
       Real.exp (tiny/32 * (tiny/2) * V.card) := by
  have vv : 8 ≤ V.card := by
    have p : 1 ≤ parts := by norm_num [parts,scale]
    have h := a.four
    omega
  have ac : A.card ≤ V.card * V.card := by
    have := Finset.card_le_card v.1
    have c := v.2.2
    have d := card_pairs V
    omega
  have tt : T.card ≤ 2 * V.card^4 := by
    have l : V.card + 2 ≤ V.card^4 := by
      have q : V.card^2 ≤ V.card^4 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    have p := Nat.mul_le_mul_right (V.card * V.card) ac
    nlinarith
  have xx : (V \ U).card + 1 ≤ 2 * V.card := by
    have d : (V \ U).card ≤ V.card := Finset.card_le_card Finset.sdiff_subset
    omega
  refine lt_of_le_of_lt ?_ a.room
  have bound : 2 * ((V \ U).card + 1) * T.card * parts ≤ V.card ^ 6 := by
    calc
      _ ≤ 2 * (2 * V.card) * (2 * V.card^4) * parts := by gcongr
      _ = V.card^5 * (8 * parts) := by ring
      _ ≤ V.card^5 * V.card := Nat.mul_le_mul_left _ a.four
      _ = _ := by ring
  exact_mod_cast bound

set_option maxHeartbeats 2000000 in
private theorem supply {H : SystemH n} {V U W : Points n} {G : Graph n}
    {A : Colors n} {b : ℕ} (a : Ample V U b) (wu : W ⊆ U)
    (ws : W.card ≤ shrink U.card) (v : valid V G A)
    (nr : near (theta^2) G V) (r : rich H A V U) :
    ∃ R, Supply_pk011 H V U W A R ∧ ∀ x ∈ V \ U, R x ⊆ nb G x := by
  let X := V \ U
  let test (i : Hue n × Fin n × Fin n) := testSet G U (H i.1) i.2.1 i.2.2
  let B := (A ×ˢ (V ×ˢ V)).image test
  let Q := V.image (fun x => U ∩ nb G x)
  let T := insert U (insert W (Q ∪ B))
  have sub : ∀ S ∈ T, S ⊆ U := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl|h
    · exact Finset.Subset.refl _
    rcases Finset.mem_insert.mp h with rfl|h
    · exact wu
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.inter_subset_left
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.inter_subset_right.trans
      (Finset.inter_subset_right.trans (Finset.filter_subset _ _))
  have ht : T.card ≤ V.card + A.card * (V.card * V.card) + 2 := by
    have e : B.card ≤ A.card * (V.card * V.card) := by
      have h : B.card ≤ (A ×ˢ (V ×ˢ V)).card := Finset.card_image_le
      simpa only [Finset.card_product] using h
    have q : Q.card ≤ V.card := Finset.card_image_le
    have h := Finset.card_union_le Q B
    have x := Finset.card_insert_le W (Q ∪ B)
    have y := Finset.card_insert_le U (insert W (Q ∪ B))
    dsimp only [T]
    omega
  have uv : (U.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card a.uv
  have xv : (X.card : ℝ) ≤ V.card := by
    exact_mod_cast (Finset.card_le_card (show X ⊆ V from Finset.sdiff_subset))
  have room : (V.card : ℝ) < Real.exp (tiny/32 * (tiny/2) * V.card) := by
    have vv : (1:ℝ) ≤ V.card :=
      a.big.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) tiny_one)
    exact lt_of_le_of_lt (by simpa using pow_le_pow_right₀ vv (show 1 ≤ 6 by decide)) a.room
  obtain ⟨t,ok,cols⟩ := sample_rows U X T sub _ uv xv room (tests_room a v ht)
  let R (x : Fin n) := t x ∩ nb G x
  have tu (x) (hx : x ∈ X) := (ok.1 x hx).1
  have su (x) (hx : x ∈ X) : R x ⊆ U := Finset.inter_subset_left.trans (tu x hx)
  have ut : U ∈ T := Finset.mem_insert_self _ _
  have wt : W ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have tt (i) (hi : i ∈ A) (x) (hx : x ∈ V) (z) (hz : z ∈ V) :
      testSet G U (H i) x z ∈ T := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i,x,z),Finset.mem_product.mpr
        ⟨hi,Finset.mem_product.mpr ⟨hx,hz⟩⟩,rfl⟩)))
  have l := a.lo
  have big := a.big
  refine ⟨R,⟨su,?_,?_,?_,?_,?_,?_,?_⟩,fun _ _ => Finset.inter_subset_right⟩
  · intro x hx
    have vx := (Finset.mem_sdiff.mp hx).1
    have q : U ∩ nb G x ∈ T :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun x => U ∩ nb G x) vx)))
    have h := (abs_le.mp ((ok.1 x hx).2 _ q)).1
    rw [← Finset.inter_assoc,Finset.inter_eq_left.mpr (tu x hx)] at h
    have e : U.card ≤ (U ∩ nb G x).card + (deg (pairs V \ G) x + 1) := by
      rw [← misses vx]
      have z : U ⊆ (U ∩ nb G x) ∪ (V \ nb G x) := by
        intro y hy
        have vy := a.uv hy
        simp [hy,vy]; exact em _
      exact (Finset.card_le_card z).trans (Finset.card_union_le _ _)
    have e' : (U.card : ℝ) ≤ (U ∩ nb G x).card + (deg (pairs V \ G) x + (1:ℝ)) := by
      exact_mod_cast e
    have m := nr x vx
    unfold R
    norm_num [tiny,rho,theta,scale] at h l big m ⊢
    linarith
  · intro x hx
    have h := (abs_le.mp ((ok.1 x hx).2 _ ut)).2
    rw [Finset.inter_eq_left.mpr (tu x hx)] at h
    have c : ((R x).card : ℝ) ≤ (t x).card :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    norm_num [tiny,rho,theta,scale] at h l big ⊢
    linarith
  · intro x hx
    have h := (abs_le.mp ((ok.1 x hx).2 _ wt)).2
    have c : ((R x ∩ W).card : ℝ) ≤ (t x ∩ W).card := by
      exact_mod_cast (Finset.card_le_card (show R x ∩ W ⊆ t x ∩ W by
        intro y hy; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1,(Finset.mem_inter.mp hy).2⟩))
    have w : (W.card : ℝ) * scale ≤ U.card := by
      exact_mod_cast (Nat.le_div_iff_mul_le (show 0 < scale by norm_num [scale])).mp ws
    norm_num [tiny,rho,theta,scale] at h l big w ⊢
    linarith
  · intro x hx z hz ne
    have h := (abs_le.mp (ok.2 x hx z hz ne _ ut)).2
    rw [Finset.inter_eq_left.mpr (tu z hz)] at h
    have c : ((R x ∩ R z).card : ℝ) ≤ (t x ∩ t z).card := by
      exact_mod_cast (Finset.card_le_card (show R x ∩ R z ⊆ t x ∩ t z by
        intro y hy; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1,(Finset.mem_inter.mp (Finset.mem_inter.mp hy).2).1⟩))
    norm_num [tiny,rho,theta,scale] at h l big ⊢
    linarith
  · intro x hx z hz ne i hi
    have vx := (Finset.mem_sdiff.mp hx).1
    have vz := (Finset.mem_sdiff.mp hz).1
    have h := (abs_le.mp (ok.2 x hx z hz ne _ (tt i hi x vx z vz))).1
    have e : t x ∩ (t z ∩ testSet G U (H i) x z) = R x ∩ (R z ∩ hit (H i) U x z) := by
      ext y; simp only [R,testSet,Finset.mem_inter,and_assoc,and_left_comm,and_comm]
    rw [e] at h
    have m := test_size nr a.uv r vx vz ne hi
    norm_num [density,tiny,rho,theta,scale] at h m l big ⊢
    linarith
  · intro x hx y hy i hi
    have vx := (Finset.mem_sdiff.mp hx).1
    have ne : x ≠ y := by rintro rfl;exact (Finset.mem_sdiff.mp hx).2 hy
    have h := (abs_le.mp ((ok.1 x hx).2 _ (tt i hi x vx y (a.uv hy)))).1
    have d : t x ∩ testSet G U (H i) x y ⊆ R x ∩ hit (H i) U x y := by
      intro z hz; simp only [R,testSet,Finset.mem_inter] at hz ⊢; exact ⟨⟨hz.1,hz.2.1⟩,hz.2.2.2⟩
    have c := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card d)
    have m := test_size nr a.uv r vx (a.uv hy) ne hi
    norm_num [density,tiny,rho,theta,scale] at h m l big ⊢
    linarith
  intro y hy
  have h := cols y hy
  have c : (col X R y : ℝ) ≤ (col X t y : ℝ) := by
    apply Nat.cast_le.mpr
    refine Finset.card_le_card ?_
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h₁,(Finset.mem_inter.mp h₂).1⟩
  change (col X t y : ℝ) - rho * X.card ≤ _ at h
  change (col X R y : ℝ) ≤ _
  norm_num [tiny,rho,theta,scale] at h big ⊢
  linarith

/- Choose one threshold for all ambient orders, then compose the three packing stages. -/
set_option maxHeartbeats 1800000 in
private theorem large_ample (b : ℕ) :
    ∃ m : ℕ, ∀ {k : ℕ} (V U : Points k), m ≤ V.card → U ⊆ V →
      U.card = shrink V.card → Ample V U b := by
  obtain ⟨d,hd⟩ := pow_room (show 0 < tiny/32 * (tiny/2) from
    mul_pos (div_pos tiny_pos (by norm_num)) (div_pos tiny_pos (by norm_num)))
  obtain ⟨c,hc⟩ := exists_nat_gt (2/tiny + 4*((b:ℝ)+1)/(theta*rho))
  refine ⟨max (8*parts) (max d c),?_⟩
  intro k V U big uv us
  have vs := le_of_max_le_right big
  have cut : (c:ℝ) ≤ V.card := Nat.cast_le.mpr (le_of_max_le_right vs)
  have top := hc.trans_le cut
  have hi : (U.card : ℝ) * scale ≤ V.card := by
    rw [us]
    exact_mod_cast (Nat.div_mul_le_self V.card scale)
  have lo : (V.card : ℝ) < (U.card + (1:ℝ)) * scale := by
    rw [us]
    have e : V.card < (shrink V.card + 1) * scale := by
      norm_num [shrink,scale]
      omega
    exact_mod_cast e
  refine ⟨uv,?_,?_,?_,?_,hd _ (Nat.cast_le.mpr (le_of_max_le_left vs)),
    le_of_max_le_left big⟩
  all_goals
    have bn := Nat.cast_nonneg (α := ℝ) b
    norm_num [tiny,theta,rho,scale] at top hi lo ⊢
    linarith

theorem cover_down (frac : Fractional) (pack : Nibble) (matchings : Rainbow) :
    ∃ b, ReduceAt b := by
  obtain ⟨b,rain⟩ := matchings
  obtain ⟨d,p⟩ := pack tiny tiny_pos
  obtain ⟨m,h⟩ := large_ample b
  refine ⟨max d m,?_⟩
  intro k H V U W G A D J u big uv us wu ws v nr inner da ds jd js rv ru
  have a := h V U (le_of_max_le_right big) uv us
  obtain ⟨R,s,rg⟩ := supply a wu ws v nr ru
  obtain ⟨F,fg,B,ba,t,dis,db,pg,sm⟩ :=
    pack_core a frac p (le_of_max_le_left big) u v nr inner da ds rv s rg
  have val' := remain u v fg ba t
  have near' : near (rho^2) (G \ F) U := by
    unfold near
    rw [agree_step dis]
    exact inner
  have r := post_pack a val' s rg db ds pg sm
  have goal := repair_all rain a u wu jd js s (jd.trans db) Finset.sdiff_subset val' near' r
  obtain ⟨L,l,I,id',_,ji,ok,dense',same,tile⟩ :=
    prepend fg ba t (dis.mono_right (pairs.mono wu)) goal
  exact ⟨L,l,I,id',ji,ok,dense',same,tile⟩

private abbrev Bag (n : ℕ) := Multiset (Points n)
private abbrev Ink (n : ℕ) := Multiset (Hue n)

private def ed (x y : Fin n) : Points n := {x,y}
private def oneE (x y : Fin n) : Bag n := {ed x y}
private def triE (x y z : Fin n) : Bag n :=
  oneE x y + oneE x z + oneE y z

private theorem ed_swap (x y : Fin n) : ed x y = ed y x := by
  simp [ed, Finset.pair_comm]

private theorem oe_swap (x y : Fin n) : oneE x y = oneE y x := by
  unfold oneE
  rw [ed_swap]

private inductive Packed (H : SystemH n) : Bag n → Ink n → Prop
  | nil : Packed H 0 0
  | tri {x y z : Fin n} {i : Hue n} :
    x ≠ y → z ≠ x → z ≠ y → (insert z (ed x y)) ∈ H i →
    Packed H (triE x y z) {i}
  | add {F G : Bag n} {J K : Ink n} :
    Packed H F J → Packed H G K → Packed H (F + G) (J + K)

private theorem singleTile {H : SystemH n} {x y z : Fin n} {i : Hue n}
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (t : insert z (ed x y) ∈ H i) :
    tiles H (triE x y z).toFinset ({i} : Colors n) := by
  have eq : (triE x y z).toFinset = pairs (insert z (ed x y)) := by
    ext e
    simp only [triE, oneE, Multiset.mem_toFinset, Multiset.mem_add,
      Multiset.mem_singleton, pairs, Finset.mem_powersetCard]
    constructor
    · rintro ((rfl | rfl) | rfl) <;>
        simp [ed, Finset.insert_subset_iff, xy, zx.symm, zy.symm]
    rintro ⟨sub, he⟩
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp he
    simp only [ed, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_insert, Finset.mem_singleton] at sub
    rcases sub with ⟨h|h|h,k|k|k⟩ <;> subst a <;> subst b <;>
      first | exact (ne rfl).elim | simp [ed, Finset.pair_comm]
  rw [eq]
  refine ⟨fun _ => insert z (ed x y), by simpa using t, ?_⟩
  intro e he
  constructor
  · intro j _ h
    exact Finset.mem_powersetCard.mpr ⟨h,he⟩
  intro h
  refine ⟨i,⟨Finset.mem_singleton_self _,(Finset.mem_powersetCard.mp h).1⟩,?_⟩
  exact fun j hj => Finset.mem_singleton.mp hj.1

private theorem packTiles {H : SystemH n} {F : Bag n} {J : Ink n}
    (p : Packed H F J) (nf : F.Nodup) (nj : J.Nodup) :
    tiles H F.toFinset J.toFinset := by
  induction p with
  | nil => simp [tiles]
  | tri a b c d => simpa using singleTile a b c d
  | add p q ih ik =>
    obtain ⟨a,b,c⟩ := Multiset.nodup_add.mp nf
    obtain ⟨d,e,f⟩ := Multiset.nodup_add.mp nj
    rw [Multiset.toFinset_add, Multiset.toFinset_add]
    exact (ih a d).join (ik b e)
      (Finset.disjoint_left.mpr fun _ h k => Multiset.disjoint_left.mp c
        (Multiset.mem_toFinset.mp h) (Multiset.mem_toFinset.mp k))
      (Finset.disjoint_left.mpr fun _ h k => Multiset.disjoint_left.mp f
        (Multiset.mem_toFinset.mp h) (Multiset.mem_toFinset.mp k))

private def hits (F : Bag n) (x : Fin n) := (F.filter (x ∈ ·)).card

private theorem hits_add (F G : Bag n) (x : Fin n) :
    hits (F+G) x = hits F x + hits G x := by simp [hits]

private theorem hits_one (a b x : Fin n) :
    hits (oneE a b) x = if x = a ∨ x = b then 1 else 0 := by
  have step (s : Bag n) : hits (oneE a b + s) x =
      (if x = a ∨ x = b then 1 else 0) + hits s x := by
    unfold oneE
    rw [Multiset.singleton_add]
    by_cases h : x = a
    · simp [hits, ed, h, Nat.add_comm]
    by_cases k : x = b
    · simp [hits, ed, k, Nat.add_comm]
    simp [hits, ed, h, k]
  have e := step 0
  simpa [hits] using e

private theorem packValid {H : SystemH n} {F : Bag n} {J : Ink n}
    (p : Packed H F J) : (∀ e ∈ F, (e : Points n).card = 2) ∧
    (∀ x, Even (hits F x)) ∧ F.card = 3 * J.card := by
  induction p with
  | nil => simp [hits]
  | @tri x y z i a b c d =>
    refine ⟨?_, ?_, by simp [triE, oneE]⟩
    · simp only [triE, oneE, Multiset.mem_add, Multiset.mem_singleton]
      rintro e ((rfl|rfl)|rfl) <;> simp [ed,a,b.symm,c.symm]
    · intro w
      by_cases u : w = x
      · subst w
        norm_num [triE, hits_add, hits_one, a, b.symm]
      by_cases v : w = y
      · subst w
        norm_num [triE, hits_add, hits_one, a.symm, c.symm]
      by_cases t : w = z
      · subst w
        norm_num [triE, hits_add, hits_one, b, c]
      simp [triE, hits_add, hits_one, u,v,t]
  | add _ _ p q =>
    refine ⟨fun e he => (Multiset.mem_add.mp he).elim (p.1 e) (q.1 e), ?_, ?_⟩
    · intro x
      simpa only [hits, Multiset.filter_add, Multiset.card_add] using
        (p.2.1 x).add (q.2.1 x)
    · simp only [Multiset.card_add, p.2.2, q.2.2, mul_add]

private structure Clear (U V : Points n) (F : Bag n) : Prop where
  grows : U ⊆ V
  nodup : F.Nodup
  good : ∀ e ∈ F, e ⊆ V ∧ ¬ e ⊆ U

private theorem clear0 (U : Points n) : Clear U U 0 :=
  ⟨Finset.Subset.refl _, by simp, by simp⟩

private theorem Clear.plus {U V W : Points n} {F G : Bag n}
    (f : Clear U V F) (g : Clear V W G) : Clear U W (F + G) := by
  refine ⟨f.grows.trans g.grows, Multiset.nodup_add.mpr ⟨f.nodup, g.nodup,
    Multiset.disjoint_left.mpr fun {_} h k => (g.good _ k).2 (f.good _ h).1⟩, ?_⟩
  intro e he
  rcases Multiset.mem_add.mp he with h | h
  · exact ⟨(f.good e h).1.trans g.grows, (f.good e h).2⟩
  · exact ⟨(g.good e h).1, fun sub => (g.good e h).2 (sub.trans f.grows)⟩

private def fan (y : Fin n) (xs : List (Fin n)) : Bag n :=
  (xs : Multiset (Fin n)).map (ed y)

private theorem clearFan {U : Points n} {y : Fin n} {xs : List (Fin n)}
    (hy : y ∉ U) (nx : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ U) :
    Clear U (insert y U) (fan y xs) := by
  have inj : Function.Injective (ed y) := by
    intro a b h
    have ha : a ∈ ed y b := h ▸ (show a ∈ ed y a by simp [ed])
    have hb : b ∈ ed y a := h.symm ▸ (show b ∈ ed y b by simp [ed])
    simp [ed] at ha hb
    grind
  refine ⟨Finset.subset_insert _ _, Multiset.Nodup.map inj (by simpa using nx), ?_⟩
  intro e he
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp he
  have hu := sub x (by simpa using hx)
  simp [ed, Finset.insert_subset_iff, hu, hy]

private def Supply (H : SystemH n) (N : ℕ) : Prop :=
  ∀ (V : Points n), V.card < N → ∀ (ts : List (Hue n × Fin n × Fin n)),
    ts.length ≤ 4 → (∀ t ∈ ts, t.2.1 ≠ t.2.2) →
    ∃ z ∉ V, ∀ t ∈ ts, z ≠ t.2.1 ∧ z ≠ t.2.2 ∧ insert z (ed t.2.1 t.2.2) ∈ H t.1

private def bad (H : SystemH n) (t : Hue n × Fin n × Fin n) : Points n :=
  Finset.univ \ Finset.univ.filter (fun z =>
    z ≠ t.2.1 ∧ z ≠ t.2.2 ∧ insert z (ed t.2.1 t.2.2) ∈ H t.1)

private theorem supply_of_high {H : SystemH n} {N : ℕ}
    (hn : 4 * N ≤ n) (hh : high H N) : Supply H N := by
  have bound (t : Hue n × Fin n × Fin n) (ht : t.2.1 ≠ t.2.2) :
      4 * (bad H t).card + 4 * N ≤ n := by
    have h := hh t.1 t.2.1 t.2.2 ht
    let X : Points n := Finset.univ.filter (fun z =>
      z ≠ t.2.1 ∧ z ≠ t.2.2 ∧ insert z (ed t.2.1 t.2.2) ∈ H t.1)
    have same : ({z : Fin n | z ≠ t.2.1 ∧ z ≠ t.2.2 ∧
        insert z (ed t.2.1 t.2.2) ∈ H t.1} : Set (Fin n)) = ↑X := by
      ext z
      simp [X]
    change (3 : ℝ) * n / 4 + N ≤
      (({z : Fin n | z ≠ t.2.1 ∧ z ≠ t.2.2 ∧
        insert z (ed t.2.1 t.2.2) ∈ H t.1} : Set (Fin n)).ncard : ℝ) at h
    rw [same,Set.ncard_coe_finset] at h
    have hx : (3 : ℝ) * n / 4 + N ≤ (X.card : ℝ) := h
    have hc : 3*n + 4*N ≤ 4*X.card := by
      exact_mod_cast (show (3:ℝ)*n + 4*N ≤ 4*X.card by linarith)
    have hu : (Finset.univ : Points n).card = n := by simp
    change 4 * (Finset.univ \ X).card + 4 * N ≤ n
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hu]
    omega
  intro V hv ts len ok
  have unionBound (l : List (Hue n × Fin n × Fin n)) (h : ∀ t ∈ l, t.2.1 ≠ t.2.2) :
      4 * (l.toFinset.biUnion (bad H)).card ≤ l.length * (n - 4*N) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have a := bound t (h t (by simp))
      have b := ih (fun u hu => h u (by simp [hu]))
      rw [List.toFinset_cons, Finset.biUnion_insert, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      have w := Finset.card_union_le (bad H t) (l.toFinset.biUnion (bad H))
      omega
  have ub := (unionBound ts ok).trans (Nat.mul_le_mul_right (n - 4*N) len)
  have sm : (V ∪ ts.toFinset.biUnion (bad H)).card < (Finset.univ : Points n).card := by
    have w := Finset.card_union_le V (ts.toFinset.biUnion (bad H))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card sm
  refine ⟨z, fun h => hz (Finset.mem_union_left _ h), ?_⟩
  intro t ht
  have h : z ∉ bad H t := fun h => hz (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, h⟩))
  simpa [bad] using h

private theorem takeOne {α : Type} {J : Multiset α} (h : 0 < J.card) :
    ∃ (i : α) (K : Multiset α), J = K + {i} := by
  obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp h
  classical
  exact ⟨i,J.erase i, by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hi]⟩

private theorem plusCard {α : Type} {J K : Multiset α} {x : α}
    (eq : J = K + {x}) : J.card = K.card + 1 := by simp [eq]

private theorem joinInk {H : SystemH n} {G : Bag n} {J : Ink n}
    {x y z : Fin n} {i : Hue n} (ab : x ≠ y)
    (h : z ≠ x ∧ z ≠ y ∧ insert z (ed x y) ∈ H i)
    (p : Packed H G J) : Packed H (G + triE x y z) (J + {i}) :=
  p.add (.tri ab h.1 h.2.1 h.2.2)

private theorem fan_cons (x y : Fin n) (ys : List (Fin n)) :
    fan x (y :: ys) = oneE x y + fan x ys := by
  simp [fan,oneE]
private theorem fan_nil (x : Fin n) : fan x [] = 0 := by simp [fan]


set_option maxHeartbeats 500000 in
private theorem movePair {H : SystemH n} {N : ℕ} (sup : Supply H N)
    {U : Points n} (space : U.card + 2 ≤ N)
    {r s x y : Fin n} (hr : r ∈ U) (hs : s ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (rs : r ≠ s) (rx : r ≠ x) (sx : s ≠ x) (ry : r ≠ y) (sy : s ≠ y)
    (J : Ink n) (size : J.card = 3) :
    ∃ (V : Points n) (F : Bag n), V.card = U.card + 2 ∧ Clear U V F ∧
      Packed H (F + (oneE r x + oneE r y)) J ∧
      Packed H (F + (oneE s x + oneE s y)) J := by
  obtain ⟨i1, J1, eq1⟩ := takeOne (J := J) (by omega)
  have size1 := plusCard eq1
  obtain ⟨i2, J2, eq2⟩ := takeOne (J := J1) (by omega)
  have size2 := plusCard eq2
  obtain ⟨i3, J3, eq3⟩ := takeOne (J := J2) (by omega)
  have size3 := plusCard eq3
  have last : J3 = 0 := Multiset.card_eq_zero.mp (by omega)
  have colors := eq1
  rw [eq2, eq3, last] at colors
  obtain ⟨p, freshp, allp⟩ := sup (U) (by
    omega) [(i1,r,x), (i1,s,x)] (by simp) (by simp [rx,sx])
  have tp := And.intro (allp (i1,r,x) (by simp)) ((allp (i1,s,x) (by simp)))
  have rp : r ≠ p := fun e => freshp (e ▸ hr)
  have sp : s ≠ p := fun e => freshp (e ▸ hs)
  obtain ⟨q, freshq, allq⟩ := sup (insert p U) (by
    rw [Finset.card_insert_of_notMem freshp]
    omega) [(i2,s,p), (i2,r,p), (i3,r,y), (i3,s,y)] (by simp) (by simp [sp,rp,ry,sy])
  have tq := And.intro (allq (i2,s,p) (by simp)) (And.intro (allq (i2,r,p) (by simp)) (And.intro (allq (i3,r,y) (by simp)) ((allq (i3,s,y) (by simp)))))
  have fp : Clear U (insert p U) (fan p [r,s,x]) :=
    clearFan freshp (by simp [rs,rx,sx]) (by simp [hr,hs,hx])
  have fq : Clear (insert p U) (insert q (insert p U)) (fan q [r,s,y,p]) :=
    clearFan freshq (by simp [rs,ry,sy,rp,sp,show y ≠ p from fun e => freshp (e ▸ hy)])
      (by simp [hr,hs,hy])
  refine ⟨insert q (insert p U),fan p [r,s,x] + fan q [r,s,y,p], by simp [Finset.card_insert_of_notMem,freshq,freshp, Nat.add_assoc], fp.plus fq, ?_, ?_⟩
  · rw [colors]
    have h := (Packed.nil (H := H))
      |> joinInk ry tq.2.2.1
      |> joinInk sp tq.1
      |> joinInk rx tp.1
    simp only [triE, fan_cons, fan_nil, zero_add, add_zero, oe_swap p r, oe_swap p s,
      oe_swap p x, oe_swap q r, oe_swap q s, oe_swap q y, oe_swap q p] at h ⊢
    simpa only [add_assoc, add_left_comm, add_comm] using h
  · rw [colors]
    have h := (Packed.nil (H := H))
      |> joinInk sy tq.2.2.2
      |> joinInk rp tq.2.1
      |> joinInk sx tp.2
    simp only [triE, fan_cons, fan_nil, zero_add, add_zero, oe_swap p r, oe_swap p s,
      oe_swap p x, oe_swap q r, oe_swap q s, oe_swap q y, oe_swap q p] at h ⊢
    simpa only [add_assoc, add_left_comm, add_comm] using h

private theorem splitInk (J : Ink n) (k : ℕ) (hk : k ≤ J.card) :
    ∃ A B : Ink n, J = A + B ∧ A.card = k ∧ B.card = J.card - k := by
  induction k generalizing J with
  | zero => exact ⟨0,J,by simp⟩
  | succ k ih =>
    obtain ⟨i,K,e⟩ := takeOne (J := J) (by omega)
    have hc := plusCard e
    obtain ⟨A,B,h,ha,hb⟩ := ih K (by omega)
    refine ⟨A + {i},B, ?_, by simp [ha], by omega⟩
    rw [e, h]
    ac_rfl

private abbrev Ends (n : ℕ) := Multiset (Fin n × Fin n)

private def oldE (T : Ends n) : Bag n := T.map fun t => ed t.1 t.2
private def newE (h : Fin n) (T : Ends n) : Bag n := T.map fun t => ed h t.2

private theorem old_add (A B : Ends n) : oldE (A+B) = oldE A + oldE B :=
  Multiset.map_add _ _ _
private theorem new_add (h : Fin n) (A B : Ends n) : newE h (A+B) = newE h A + newE h B :=
  Multiset.map_add _ _ _
private theorem old_one (x y : Fin n) :
    oldE ({(x,y)} : Ends n) = oneE x y := by simp [oldE,oneE]
private theorem new_one (h x y : Fin n) :
    newE h ({(x,y)} : Ends n) = oneE h y := by simp [newE,oneE]

private def Ports (U : Points n) (h : Fin n) (T : Ends n) : Prop :=
  ∀ t ∈ T, t.1 ∈ U ∧ t.2 ∈ U ∧ t.1 ≠ h ∧ t.1 ≠ t.2 ∧ h ≠ t.2

private def loadAt (T : Ends n) (x : Fin n) := (T.map Prod.fst).count x

private theorem load_add (S T : Ends n) (x : Fin n) :
    loadAt (S + T) x = loadAt S x + loadAt T x := by simp [loadAt]

private theorem load_edge (a b u v x : Fin n) (ab : a ≠ b) :
    loadAt ({(a,u)} + {(b,v)} : Ends n) x = hits (oneE a b) x := by
  by_cases h : x = a
  · subst x; simp [loadAt,hits_one,ab,ab.symm]
  by_cases k : x = b
  · subst x; simp [loadAt,hits_one,ab,ab.symm]
  simp [loadAt,hits_one,h,k,Ne.symm h,Ne.symm k]

private theorem Ports.more {U V : Points n} {h : Fin n} {T : Ends n}
    (p : Ports U h T) (s : U ⊆ V) : Ports V h T := by
  intro t ht
  obtain ⟨a,b,c⟩ := p t ht
  exact ⟨s a, s b,c⟩

private theorem away {U : Points n} {x y : Fin n} (a : x ∈ U) (b : y ∉ U) : x ≠ y :=
  fun e => b (e ▸ a)

private def groupBag (a b c d e g x y z u v w l k j : Fin n) (M : Bag n) : Bag n :=
    (oneE a x + oneE b x + oneE c y + oneE d y + oneE e z + oneE g z) +
    (oneE x u + oneE x v + oneE y w + oneE y l + oneE z k + oneE z j) +
    (oneE u v + oneE v w + oneE w l + oneE l k + oneE k j + oneE u j) +
    (oneE u w + oneE u k) + M

private def groupTips (a b c d e g u v w l k j : Fin n) : Ends n :=
  ({(a,u)} + {(b,v)}) + ({(c,w)} + {(d,l)}) + ({(e,k)} + {(g,j)})

set_option maxHeartbeats 800000 in
private theorem algebra_clear (h a b c d e g x y z u v w l k j : Fin n) (M : Bag n) :
    fan x [a,b] +
      fan y [c,d] +
      fan z [e,g] +
      fan u [a,x,h] +
      fan v [b,x,u,h] +
      fan w [c,y,u,v,h] +
      fan l [d,y,w,h] +
      fan k [e,z,l,u,h] +
      fan j [g,z,k,u,h] + M =
      groupBag a b c d e g x y z u v w l k j M + oldE (groupTips a b c d e g u v w l k j) + newE h (groupTips a b c d e g u v w l k j) := by
    simp only [groupBag, groupTips, old_add, old_one, new_add, new_one, fan_cons, fan_nil, add_zero,
      oe_swap x a, oe_swap x b, oe_swap y c, oe_swap y d,
      oe_swap z e, oe_swap z g, oe_swap u a, oe_swap u x,
      oe_swap u h, oe_swap v b, oe_swap v x, oe_swap v u,
      oe_swap v h, oe_swap w c, oe_swap w y, oe_swap w u,
      oe_swap w v, oe_swap w h, oe_swap l d, oe_swap l y,
      oe_swap l w, oe_swap l h, oe_swap k e, oe_swap k z,
      oe_swap k l, oe_swap k u, oe_swap k h, oe_swap j g,
      oe_swap j z, oe_swap j k, oe_swap j u, oe_swap j h]
    ac_rfl

set_option maxHeartbeats 800000 in
private theorem algebra_small (a b c d e g x y z u v w l k j : Fin n) (M : Bag n) :
    triE u k j +
      triE u v w +
      triE g z j +
      triE e z k +
      triE d y l +
      triE c y w +
      triE b x v +
      triE a x u +
      (M + (oneE l w + oneE l k)) =
      groupBag a b c d e g x y z u v w l k j M + oldE (groupTips a b c d e g u v w l k j) := by
    simp only [groupBag,groupTips,old_add,old_one,new_add,new_one,triE,oe_swap l w]
    ac_rfl

set_option maxHeartbeats 800000 in
private theorem algebra_large (h a b c d e g x y z u v w l k j : Fin n) (M : Bag n) :
    triE h l k +
      triE h v w +
      triE z k j +
      triE y w l +
      triE x u v +
      triE e g z +
      triE c d y +
      triE a b x +
      triE h u j +
      (M + (oneE u w + oneE u k)) =
      groupBag a b c d e g x y z u v w l k j M + newE h (groupTips a b c d e g u v w l k j) + (oneE a b + oneE c d + oneE e g) := by
    simp only [groupBag,groupTips,old_add,old_one,new_add,new_one,triE,oe_swap l w]
    ac_rfl

set_option maxHeartbeats 2400000 in
private theorem groupThree {H : SystemH n} {N : ℕ} (sup : Supply H N)
    {U : Points n} (space : U.card + 11 ≤ N)
    {h a b c d e g : Fin n} (hh : h ∈ U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (he : e ∈ U) (hg : g ∈ U)
    (ah : a ≠ h) (bh : b ≠ h) (ch : c ≠ h) (dh : d ≠ h) (eh : e ≠ h) (gh : g ≠ h)
    (ab : a ≠ b) (cd : c ≠ d) (eg : e ≠ g) (J : Ink n) (size : J.card = 11) (i : Hue n) :
    ∃ (V : Points n) (F : Bag n) (T : Ends n), V.card = U.card + 11 ∧
      Clear U V (F + oldE T + newE h T) ∧ T.card = 6 ∧ Ports V h T ∧
      (∀ t, loadAt T t = hits (oneE a b + oneE c d + oneE e g) t) ∧
      Packed H (F + oldE T) J ∧
      Packed H (F + newE h T + (oneE a b + oneE c d + oneE e g)) (J + {i}) := by
  obtain ⟨A,B,split,sa,sb⟩ := splitInk J 8 (by omega)
  have three : B.card = 3 := by omega
  have room (idx : ℕ) (hidx : idx < 11) : U.card + idx < N := by omega
  obtain ⟨i1, J1, eq1⟩ := takeOne (J := A) (by omega)
  have size1 := plusCard eq1
  obtain ⟨i2, J2, eq2⟩ := takeOne (J := J1) (by omega)
  have size2 := plusCard eq2
  obtain ⟨i3, J3, eq3⟩ := takeOne (J := J2) (by omega)
  have size3 := plusCard eq3
  obtain ⟨i4, J4, eq4⟩ := takeOne (J := J3) (by omega)
  have size4 := plusCard eq4
  obtain ⟨i5, J5, eq5⟩ := takeOne (J := J4) (by omega)
  have size5 := plusCard eq5
  obtain ⟨i6, J6, eq6⟩ := takeOne (J := J5) (by omega)
  have size6 := plusCard eq6
  obtain ⟨i7, J7, eq7⟩ := takeOne (J := J6) (by omega)
  have size7 := plusCard eq7
  obtain ⟨i8, J8, eq8⟩ := takeOne (J := J7) (by omega)
  have size8 := plusCard eq8
  have last : J8 = 0 := Multiset.card_eq_zero.mp (by omega)
  have colors := eq1
  rw [eq2, eq3, eq4, eq5, eq6, eq7, eq8, last] at colors
  obtain ⟨x, freshx, allx⟩ := sup (U) (by
    exact room 0 (by decide)) [(i1,a,b)] (by simp) (by simp [ab])
  have tx := (allx (i1,a,b) (by simp))
  have ax : a ≠ x := away (by simp [ha]) freshx
  have bx : b ≠ x := away (by simp [hb]) freshx
  have hx : h ≠ x := away (by simp [hh]) freshx
  have fx : Clear (U) (insert x (U)) (fan x [a,b]) :=
    clearFan freshx (by simp [ab]) (by simp [ha,hb])
  obtain ⟨y, freshy, ally⟩ := sup (insert x (U)) (by
    rw [Finset.card_insert_of_notMem freshx]
    exact room 1 (by decide)) [(i2,c,d)] (by simp) (by simp [cd])
  have ty := (ally (i2,c,d) (by simp))
  have cy : c ≠ y := away (by simp [hc]) freshy
  have dy : d ≠ y := away (by simp [hd]) freshy
  have hy : h ≠ y := away (by simp [hh]) freshy
  have fy : Clear (insert x (U)) (insert y (insert x (U))) (fan y [c,d]) :=
    clearFan freshy (by simp [cd]) (by simp [hc,hd])
  obtain ⟨z, freshz, allz⟩ := sup (insert y (insert x (U))) (by
    rw [Finset.card_insert_of_notMem freshy, Finset.card_insert_of_notMem freshx]
    exact room 2 (by decide)) [(i3,e,g)] (by simp) (by simp [eg])
  have tz := (allz (i3,e,g) (by simp))
  have ez : e ≠ z := away (by simp [he]) freshz
  have gz : g ≠ z := away (by simp [hg]) freshz
  have hz : h ≠ z := away (by simp [hh]) freshz
  have fz : Clear (insert y (insert x (U))) (insert z (insert y (insert x (U)))) (fan z [e,g]) :=
    clearFan freshz (by simp [eg]) (by simp [he,hg])
  obtain ⟨u, freshu, allu⟩ := sup (insert z (insert y (insert x (U)))) (by
    rw [Finset.card_insert_of_notMem freshz, Finset.card_insert_of_notMem freshy, Finset.card_insert_of_notMem freshx]
    exact room 3 (by decide)) [(i1,a,x)] (by simp) (by simp [ax])
  have tu := (allu (i1,a,x) (by simp))
  have au : a ≠ u := away (by simp [ha]) freshu
  have bu : b ≠ u := away (by simp [hb]) freshu
  have cu : c ≠ u := away (by simp [hc]) freshu
  have eu : e ≠ u := away (by simp [he]) freshu
  have gu : g ≠ u := away (by simp [hg]) freshu
  have hu : h ≠ u := away (by simp [hh]) freshu
  have xu : x ≠ u := away (by simp) freshu
  have yu : y ≠ u := away (by simp) freshu
  have zu : z ≠ u := away (by simp) freshu
  have fu : Clear (insert z (insert y (insert x (U)))) (insert u (insert z (insert y (insert x (U))))) (fan u [a,x,h]) :=
    clearFan freshu (by simp [ax,ah,hx.symm]) (by simp [ha,hh])
  obtain ⟨v, freshv, allv⟩ := sup (insert u (insert z (insert y (insert x (U))))) (by
    rw [Finset.card_insert_of_notMem freshu, Finset.card_insert_of_notMem freshz, Finset.card_insert_of_notMem freshy, Finset.card_insert_of_notMem freshx]
    exact room 4 (by decide)) [(i2,b,x), (i4,x,u)] (by simp) (by simp [bx,xu])
  have tv := And.intro (allv (i2,b,x) (by simp)) ((allv (i4,x,u) (by simp)))
  have bv : b ≠ v := away (by simp [hb]) freshv
  have cv : c ≠ v := away (by simp [hc]) freshv
  have hv : h ≠ v := away (by simp [hh]) freshv
  have uv : u ≠ v := away (by simp) freshv
  have yv : y ≠ v := away (by simp) freshv
  have fv : Clear (insert u (insert z (insert y (insert x (U))))) (insert v (insert u (insert z (insert y (insert x (U)))))) (fan v [b,x,u,h]) :=
    clearFan freshv (by simp [bx,bu,bh,xu,hx.symm,hu.symm]) (by simp [hb,hh])
  obtain ⟨w, freshw, allw⟩ := sup (insert v (insert u (insert z (insert y (insert x (U)))))) (by
    rw [Finset.card_insert_of_notMem freshv, Finset.card_insert_of_notMem freshu, Finset.card_insert_of_notMem freshz, Finset.card_insert_of_notMem freshy, Finset.card_insert_of_notMem freshx]
    exact room 5 (by decide)) [(i3,c,y), (i7,u,v), (i7,h,v)] (by simp) (by simp [cy,uv,hv])
  have tw := And.intro (allw (i3,c,y) (by simp)) (And.intro (allw (i7,u,v) (by simp)) ((allw (i7,h,v) (by simp))))
  have cw : c ≠ w := away (by simp [hc]) freshw
  have dw : d ≠ w := away (by simp [hd]) freshw
  have hw : h ≠ w := away (by simp [hh]) freshw
  have uw : u ≠ w := away (by simp) freshw
  have yw : y ≠ w := away (by simp) freshw
  have fw : Clear (insert v (insert u (insert z (insert y (insert x (U)))))) (insert w (insert v (insert u (insert z (insert y (insert x (U))))))) (fan w [c,y,u,v,h]) :=
    clearFan freshw (by simp [cy,cu,cv,ch,yu,yv,hy.symm,uv,hu.symm,hv.symm]) (by simp [hc,hh])
  obtain ⟨l, freshl, alll⟩ := sup (insert w (insert v (insert u (insert z (insert y (insert x (U))))))) (by
    rw [Finset.card_insert_of_notMem freshw, Finset.card_insert_of_notMem freshv, Finset.card_insert_of_notMem freshu, Finset.card_insert_of_notMem freshz, Finset.card_insert_of_notMem freshy, Finset.card_insert_of_notMem freshx]
    exact room 6 (by decide)) [(i4,d,y), (i5,y,w)] (by simp) (by simp [dy,yw])
  have tl := And.intro (alll (i4,d,y) (by simp)) ((alll (i5,y,w) (by simp)))
  have dl : d ≠ l := away (by simp [hd]) freshl
  have el : e ≠ l := away (by simp [he]) freshl
  have hl : h ≠ l := away (by simp [hh]) freshl
  have ul : u ≠ l := away (by simp) freshl
  have wl : w ≠ l := away (by simp) freshl
  have zl : z ≠ l := away (by simp) freshl
  have fl : Clear (insert w (insert v (insert u (insert z (insert y (insert x (U))))))) (insert l (insert w (insert v (insert u (insert z (insert y (insert x (U)))))))) (fan l [d,y,w,h]) :=
    clearFan freshl (by simp [dy,dw,dh,yw,hy.symm,hw.symm]) (by simp [hd,hh])
  obtain ⟨k, freshk, allk⟩ := sup (insert l (insert w (insert v (insert u (insert z (insert y (insert x (U)))))))) (by
    rw [Finset.card_insert_of_notMem freshl, Finset.card_insert_of_notMem freshw, Finset.card_insert_of_notMem freshv, Finset.card_insert_of_notMem freshu, Finset.card_insert_of_notMem freshz, Finset.card_insert_of_notMem freshy, Finset.card_insert_of_notMem freshx]
    exact room 7 (by decide)) [(i5,e,z), (i8,h,l)] (by simp) (by simp [ez,hl])
  have tk := And.intro (allk (i5,e,z) (by simp)) ((allk (i8,h,l) (by simp)))
  have ek : e ≠ k := away (by simp [he]) freshk
  have gk : g ≠ k := away (by simp [hg]) freshk
  have hk : h ≠ k := away (by simp [hh]) freshk
  have lk : l ≠ k := away (by simp) freshk
  have uk : u ≠ k := away (by simp) freshk
  have wk : w ≠ k := away (by simp) freshk
  have zk : z ≠ k := away (by simp) freshk
  have fk : Clear (insert l (insert w (insert v (insert u (insert z (insert y (insert x (U)))))))) (insert k (insert l (insert w (insert v (insert u (insert z (insert y (insert x (U))))))))) (fan k [e,z,l,u,h]) :=
    clearFan freshk (by simp [ez,el,eu,eh,zl,zu,hz.symm,ul.symm,hl.symm,hu.symm]) (by simp [he,hh])
  obtain ⟨j, freshj, allj⟩ := sup (insert k (insert l (insert w (insert v (insert u (insert z (insert y (insert x (U))))))))) (by
    rw [Finset.card_insert_of_notMem freshk, Finset.card_insert_of_notMem freshl, Finset.card_insert_of_notMem freshw, Finset.card_insert_of_notMem freshv, Finset.card_insert_of_notMem freshu, Finset.card_insert_of_notMem freshz, Finset.card_insert_of_notMem freshy, Finset.card_insert_of_notMem freshx]
    exact room 8 (by decide)) [(i6,g,z), (i8,u,k), (i6,z,k), (i,h,u)] (by simp) (by simp [gz,uk,zk,hu])
  have tj := And.intro (allj (i6,g,z) (by simp)) (And.intro (allj (i8,u,k) (by simp)) (And.intro (allj (i6,z,k) (by simp)) ((allj (i,h,u) (by simp)))))
  have gj : g ≠ j := away (by simp [hg]) freshj
  have hj : h ≠ j := away (by simp [hh]) freshj
  have fj : Clear (insert k (insert l (insert w (insert v (insert u (insert z (insert y (insert x (U))))))))) (insert j (insert k (insert l (insert w (insert v (insert u (insert z (insert y (insert x (U)))))))))) (fan j [g,z,k,u,h]) :=
    clearFan freshj (by simp [gz,gk,gu,gh,zk,zu,hz.symm,uk.symm,hk.symm,hu.symm]) (by simp [hg,hh])
  have clean := ((((((((fx.plus fy).plus fz).plus fu).plus fv).plus fw).plus fl).plus fk).plus fj)
  have cardW : (insert j (insert k (insert l (insert w (insert v (insert u (insert z (insert y (insert x (U)))))))))).card = U.card + 9 := by
    rw [Finset.card_insert_of_notMem freshj, Finset.card_insert_of_notMem freshk, Finset.card_insert_of_notMem freshl, Finset.card_insert_of_notMem freshw, Finset.card_insert_of_notMem freshv, Finset.card_insert_of_notMem freshu, Finset.card_insert_of_notMem freshz, Finset.card_insert_of_notMem freshy, Finset.card_insert_of_notMem freshx] <;> rfl
  obtain ⟨V,M,vm,cm,ml,mu⟩ := movePair sup (U := insert j (insert k (insert l (insert w (insert v (insert u (insert z (insert y (insert x (U)))))))))) (by rw [cardW]; exact space)
    (r := l) (s := u) (x := w) (y := k) (by simp) (by simp) (by simp) (by simp)
    ul.symm wl.symm uw lk uk B three
  let T := groupTips a b c d e g u v w l k j
  let F := groupBag a b c d e g x y z u v w l k j M
  refine ⟨V,F,T,by rw [vm,cardW] <;> rfl, ?_, by simp [T,groupTips], ?_, ?_, ?_, ?_⟩
  · have cc := clean.plus cm
    rw [algebra_clear] at cc
    exact cc
  · refine Ports.more ?_ cm.grows
    intro t ht
    simp only [T, groupTips, Multiset.mem_add,Multiset.mem_singleton] at ht
    rcases ht with (((rfl|rfl)|(rfl|rfl))|(rfl|rfl)) <;>
      simp [ha,hb,hc,hd,he,hg,ah,bh,ch,dh,eh,gh,au,bv,cw,dl,ek,gj,hu,hv,hw,hl,hk,hj]
  · intro t
    unfold T groupTips
    rw [load_add,load_add,load_edge _ _ _ _ _ ab,load_edge _ _ _ _ _ cd,
      load_edge _ _ _ _ _ eg,hits_add,hits_add]
  · rw [split, colors]
    have p := (Packed.nil (H := H))
      |> joinInk uk tj.2.1
      |> joinInk uv tw.2.1
      |> joinInk gz tj.1
      |> joinInk ez tk.1
      |> joinInk dy tl.1
      |> joinInk cy tw.1
      |> joinInk bx tv.1
      |> joinInk ax tu
    have q := p.add ml
    simp only [zero_add] at q ⊢
    rw [algebra_small] at q
    exact q
  · rw [split, colors]
    have p := (Packed.nil (H := H))
      |> joinInk hl tk.2
      |> joinInk hv tw.2.2
      |> joinInk zk tj.2.2.1
      |> joinInk yw tl.2
      |> joinInk xu tv.2
      |> joinInk eg tz
      |> joinInk cd ty
      |> joinInk ab tx
      |> joinInk hu tj.2.2.2
    have q := p.add mu
    simp only [zero_add] at q ⊢
    rw [algebra_large] at q
    simpa only [add_assoc, add_left_comm, add_comm] using q

private def rooted (U : Points n) (h : Fin n) (L : Bag n) : Prop :=
  ∀ e ∈ L, e ∈ pairs U ∧ h ∉ e

private theorem popEdge {U : Points n} {h : Fin n} {L : Bag n}
    (ok : rooted U h L) (pos : 0 < L.card) :
    ∃ (a b : Fin n) (M : Bag n), L = M + oneE a b ∧ L.card = M.card + 1 ∧
      a ∈ U ∧ b ∈ U ∧ a ≠ h ∧ b ≠ h ∧ a ≠ b ∧ rooted U h M := by
  obtain ⟨e,M,rfl⟩ := takeOne pos
  obtain ⟨he,hh⟩ := ok e (by simp)
  obtain ⟨sub,hc⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp hc
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff] at sub
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hh
  exact ⟨a,b,M,rfl,by simp,sub.1,sub.2,Ne.symm hh.1,Ne.symm hh.2,ne,
    fun f hf => ok f (Multiset.mem_add.mpr (.inl hf))⟩

set_option maxHeartbeats 1200000 in
private theorem groups {H : SystemH n} {N : ℕ} (sup : Supply H N)
    {U : Points n} {h : Fin n} (hh : h ∈ U) (L : Bag n) (I J : Ink n) (k : ℕ)
    (space : U.card + 11*k ≤ N) (ok : rooted U h L)
    (el : L.card = 3*k) (ci : I.card = k) (cj : J.card = 11*k) :
    ∃ (V : Points n) (F : Bag n) (T : Ends n), V.card = U.card + 11*k ∧
      Clear U V (F + oldE T + newE h T) ∧ T.card = 6*k ∧ Ports V h T ∧
      (∀ t, loadAt T t = hits L t) ∧
      Packed H (F + oldE T) J ∧ Packed H (F + newE h T + L) (J + I) := by
  induction k generalizing L I J with
  | zero =>
    have l : L = 0 := Multiset.card_eq_zero.mp (by omega)
    have i : I = 0 := Multiset.card_eq_zero.mp ci
    have j : J = 0 := Multiset.card_eq_zero.mp (by omega)
    refine ⟨U,0,0,?_⟩
    simp [oldE,newE,l,i,j,clear0,Ports,loadAt,hits,Packed.nil]
  | succ k ih =>
    obtain ⟨a,b,L₁,eq₁,c₁,ha,hb,ah,bh,ab,ok₁⟩ := popEdge ok (by omega)
    obtain ⟨c,d,L₂,eq₂,c₂,hc,hd,ch,dh,cd,ok₂⟩ := popEdge ok₁ (by omega)
    obtain ⟨e,g,L₃,eq₃,c₃,he,hg,eh,gh,eg,ok₃⟩ := popEdge ok₂ (by omega)
    obtain ⟨i,K,eqi⟩ := takeOne (J := I) (by omega)
    have cK := plusCard eqi
    obtain ⟨A,B,eqj,sa,sb⟩ := splitInk J 11 (by omega)
    obtain ⟨W,F,T,w,cf,ct,pt,lt,p,q⟩ :=
      ih L₃ K B (by omega) ok₃ (by omega) (by omega) (by omega)
    have s := cf.grows
    obtain ⟨V,G,S,v,cg,cs,ps,ls,r,t⟩ :=
      groupThree sup (by omega : W.card + 11 ≤ N) (s hh) (s ha) (s hb) (s hc)
        (s hd) (s he) (s hg) ah bh ch dh eh gh ab cd eg A sa i
    refine ⟨V,F+G,T+S,by omega,?_, by rw [Multiset.card_add]; omega,?_,?_,?_,?_⟩
    · rw [old_add,new_add]
      convert cf.plus cg using 1 <;> ac_rfl
    · exact fun z hz => (Multiset.mem_add.mp hz).elim (pt.more cg.grows z) (ps z)
    · intro x
      rw [load_add,lt,ls,eq₁,eq₂,eq₃]
      simp only [hits_add]
      ac_rfl
    · rw [old_add,eqj]
      convert p.add r using 1 <;> ac_rfl
    · rw [new_add,eqj,eqi,eq₁,eq₂,eq₃]
      convert q.add t using 1 <;> ac_rfl

private theorem load_pos {T : Ends n} {x : Fin n} (pos : 0 < loadAt T x) :
    ∃ (y : Fin n) (S : Ends n), T = S + {(x,y)} := by
  have mem : x ∈ T.map Prod.fst := Multiset.count_pos.mp pos
  obtain ⟨⟨a,y⟩,ht,eq⟩ := Multiset.mem_map.mp mem
  change a = x at eq
  subst a
  exact ⟨y,T.erase (x,y),by rw [add_comm,Multiset.singleton_add,Multiset.cons_erase ht]⟩

private theorem load_tip (x y z : Fin n) :
    loadAt ({(x,y)} : Ends n) z = if x = z then 1 else 0 := by
  by_cases h : x = z
  · simp [loadAt,h]
  simp [loadAt,h,Ne.symm h]

private theorem popEnds {U : Points n} {h : Fin n} {T : Ends n}
    (ports : Ports U h T) (ev : ∀ x, Even (loadAt T x)) (pos : 0 < T.card) :
    ∃ (S : Ends n) (x y z : Fin n), T = S + ({(x,y)} + {(x,z)}) ∧
      x ∈ U ∧ y ∈ U ∧ z ∈ U ∧ x ≠ h ∧ x ≠ y ∧ h ≠ y ∧ x ≠ z ∧ h ≠ z ∧
      Ports U h S ∧ (∀ a, Even (loadAt S a)) := by
  obtain ⟨⟨x,y⟩,T₁,e₁⟩ := takeOne pos
  have ht := ev x
  rw [e₁, load_add,load_tip,if_pos rfl] at ht
  obtain ⟨l,hl⟩ := ht
  obtain ⟨z,S,e₂⟩ := load_pos (T := T₁) (x := x) (by omega)
  have eq : T = S + ({(x,y)} + {(x,z)}) := by rw [e₁,e₂]; ac_rfl
  obtain ⟨a,b,c,d,e⟩ := ports (x,y) (by simp [eq])
  obtain ⟨_,f,_,g,j⟩ := ports (x,z) (by simp [eq])
  refine ⟨S,x,y,z,eq,a,b,f,c,d,e,g,j,fun t k => ports t (by simp [eq,k]),?_⟩
  intro w
  obtain ⟨m,hm⟩ := ev w
  rw [eq,load_add,load_add,load_tip,load_tip] at hm
  split at hm
  · exact ⟨m-1,by omega⟩
  · exact ⟨m,by omega⟩

private theorem closeEnds {H : SystemH n} {N : ℕ} (sup : Supply H N)
    {U : Points n} {h : Fin n} (hh : h ∈ U) (T : Ends n) (J : Ink n) (k : ℕ)
    (space : U.card + 2*k ≤ N) (ports : Ports U h T) (ev : ∀ x, Even (loadAt T x))
    (ct : T.card = 2*k) (cj : J.card = 3*k) :
    ∃ (V : Points n) (F : Bag n), V.card = U.card + 2*k ∧ Clear U V F ∧
      Packed H (F + newE h T) J ∧ Packed H (F + oldE T) J := by
  induction k generalizing T J with
  | zero =>
    have t : T = 0 := Multiset.card_eq_zero.mp (by omega)
    have j : J = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨U,0,by simp [t,j,clear0,oldE,newE,Packed.nil]⟩
  | succ k ih =>
    obtain ⟨S,x,y,z,eq,a,b,c,d,e,f,g,j,ps,es⟩ := popEnds ports ev (by omega)
    rw [eq] at ct
    simp only [Multiset.card_add,Multiset.card_singleton] at ct
    obtain ⟨A,B,r,sa,sb⟩ := splitInk J 3 (by omega)
    obtain ⟨W,F,w,cf,p,q⟩ := ih S B (by omega) ps es (by omega) (by omega)
    have s := cf.grows
    obtain ⟨V,G,v,cg,l,m⟩ := movePair sup (by omega : W.card + 2 ≤ N)
      (s a) (s hh) (s b) (s c) d e f g j A sa
    refine ⟨V,F+G,by omega,cf.plus cg,?_,?_⟩
    · rw [r,eq,new_add,new_add,new_one,new_one]
      convert p.add m using 1 <;> ac_rfl
    · rw [r,eq,old_add,old_add,old_one,old_one]
      convert q.add l using 1 <;> ac_rfl

private theorem singleReserve {H : SystemH n} {N : ℕ} (sup : Supply H N)
    {R U : Points n} (ru : R ⊆ U) {L : Graph n} {I : Colors n}
    (ok : valid R L I) (J : Ink n) (size : J.card = 20*I.card)
    (space : U.card + (1+17*I.card) ≤ N) :
    ∃ (V : Points n) (F : Bag n), V.card = U.card + (1+17*I.card) ∧ Clear U V F ∧
      Packed H F J ∧ Packed H (F + L.val) (J + I.val) := by
  obtain ⟨h,nh,_⟩ := sup U (by omega) [] (by simp) (by simp)
  let W := insert h U
  have cw : W.card = U.card + 1 := Finset.card_insert_of_notMem nh
  have uw : U ⊆ W := Finset.subset_insert _ _
  have hw : h ∈ W := Finset.mem_insert_self _ _
  have root : rooted W h L.val := by
    intro e he
    have ee : e ∈ pairs U := pairs.mono ru (ok.1 he)
    exact ⟨pairs.mono uw ee,fun m => nh ((Finset.mem_powersetCard.mp ee).1 m)⟩
  obtain ⟨A,B,eq,ca,cb⟩ := splitInk J (11*I.card) (by omega)
  obtain ⟨X,F,T,cx,f,ct,pt,lt,p,q⟩ :=
    groups sup hw L.val I.val A I.card (by omega) root ok.2.2 rfl ca
  have ev (x : Fin n) : Even (loadAt T x) := by
    rw [lt]
    exact ok.2.1 x
  obtain ⟨V,G,cv,g,r,t⟩ := closeEnds sup (f.grows hw) T B (3*I.card)
    (by omega) pt ev (by omega) (by omega)
  have c := f.plus g
  refine ⟨V,F + oldE T + newE h T + G,by omega,
    ⟨uw.trans c.grows,c.nodup,fun e he =>
      ⟨(c.good e he).1,fun sub => (c.good e he).2 (sub.trans uw)⟩⟩,?_,?_⟩
  · rw [eq]
    convert p.add r using 1 <;> ac_rfl
  · rw [eq]
    convert q.add t using 1 <;> ac_rfl

private def cost (k : ℕ) := 1 + 20*k

set_option maxHeartbeats 1200000 in
private theorem collect {H : SystemH n} {N : ℕ} (sup : Supply H N)
    {R U : Points n} (ru : R ⊆ U) {K D : Colors n} (kd : K ⊆ D)
    (S : Finset (Graph n × Colors n)) (ok : ∀ t ∈ S, valid R t.1 t.2 ∧ t.2 ⊆ K)
    (space : U.card + S.card * cost K.card ≤ N)
    (color : D.card + S.card * cost K.card ≤ quota n) :
    ∃ (V : Points n) (F : Bag n) (J : Colors n),
      V.card ≤ U.card + S.card * cost K.card ∧ Clear U V F ∧
      J.card ≤ S.card * cost K.card ∧ Disjoint J D ∧ Packed H F J.val ∧
      ∀ t ∈ S, Packed H (F + t.1.val) (J.val + t.2.val) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨U,0,∅,?_,clear0 U,?_,?_,?_,?_⟩ <;> simp [Packed.nil]
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.add_mul,Nat.one_mul] at space color ⊢
    obtain ⟨V,F,J,v,f,j,jd,p,q⟩ :=
      ih (fun t ht => ok t (Finset.mem_insert_of_mem ht)) (by omega) (by omega)
    obtain ⟨oa,ak⟩ := ok a (Finset.mem_insert_self _ _)
    have w : 1 + 20*a.2.card ≤ cost K.card := by
      have := Finset.card_le_card ak
      unfold cost
      omega
    have enough : 20*a.2.card ≤ ((Finset.univ : Colors n) \ (J ∪ D)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
      have hu : Fintype.card (Hue n) = quota n := Fintype.card_fin _
      have s := Finset.card_union_le J D
      omega
    have pos : 0 < (((Finset.univ : Colors n) \ (J ∪ D)).powersetCard (20*a.2.card)).card := by
      rw [Finset.card_powersetCard]
      exact Nat.choose_pos enough
    obtain ⟨B,hB⟩ := Finset.card_pos.mp pos
    obtain ⟨b,cb⟩ := Finset.mem_powersetCard.mp hB
    have jb : Disjoint J B := Finset.disjoint_left.mpr fun _ h k =>
      (Finset.mem_sdiff.mp (b k)).2 (Finset.mem_union_left _ h)
    have bd : Disjoint B D := Finset.disjoint_left.mpr fun _ h k =>
      (Finset.mem_sdiff.mp (b h)).2 (Finset.mem_union_right _ k)
    obtain ⟨W,G,y,g,r,t⟩ := singleReserve sup (ru.trans f.grows) oa B.val cb (by omega)
    have uv : (J ∪ B).val = J.val + B.val := by
      have u : J ∪ B = J.disjUnion B jb := by ext; simp
      exact congrArg Finset.val u
    refine ⟨W,F+G,J ∪ B,by omega,f.plus g,?_,?_,?_,?_⟩
    · rw [Finset.card_union_of_disjoint jb]
      omega
    · exact Finset.disjoint_union_left.mpr ⟨jd,bd⟩
    · rw [uv]
      exact p.add r
    · intro u hu
      rw [uv]
      rcases Finset.mem_insert.mp hu with rfl | hu
      · convert p.add t using 1 <;> ac_rfl
      · convert (q u hu).add r using 1 <;> ac_rfl

private theorem allDeg (x : Fin n) :
    deg (pairs Finset.univ) x = n-1 := by
  have h : ((pairs (Finset.univ : Points n)).filter (x ∈ ·)) =
      ((Finset.univ : Points n).erase x).image (ed x) := by
    ext e
    simp only [Finset.mem_filter,pairs,Finset.mem_powersetCard,Finset.subset_univ,
      true_and,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro ⟨hc,hx⟩
      obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp hc
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact ⟨b,ab.symm,rfl⟩
      · exact ⟨a,ab,ed_swap _ _⟩
    · rintro ⟨a,ha,rfl⟩
      simp [ed,ha.symm]
  unfold deg
  rw [h, Finset.card_image_of_injOn,Finset.card_erase_of_mem (Finset.mem_univ _)]
  · simp
  intro a ha b _ eq
  have aa := (Finset.mem_erase.mp ha).1
  have : a ∈ ed x b := eq ▸ (show a ∈ ed x a by simp [ed])
  simpa [ed,aa] using this

private theorem completeValid (adm : n%6 = 1 ∨ n%6 = 3) :
    valid (Finset.univ : Points n) (pairs Finset.univ) Finset.univ := by
  refine ⟨Finset.Subset.refl _,?_,?_⟩
  · intro x
    rw [allDeg]
    exact ⟨(n-1)/2,by omega⟩
  have cc : (Finset.univ : Colors n).card = quota n := by
    rw [Finset.card_univ]
    exact Fintype.card_fin _
  rw [cc,pairs,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,Nat.choose_two_right]
  unfold quota
  have mul : 6 ∣ n * (n-1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_mod]
    rcases adm with a|a
    · rw [show (n-1)%6 = 0 by omega]
      simp
    · rw [a, show (n-1)%6 = 2 by omega]
  omega

private theorem remValid {V : Points n} {G F : Graph n} {A J : Colors n}
    (g : valid V G A) (f : valid V F J) (fg : F ⊆ G) (ja : J ⊆ A) :
    valid V (G \ F) (A \ J) := by
  refine ⟨Finset.sdiff_subset.trans g.1,?_,?_⟩
  · intro x
    have eq : deg (G \ F) x = deg G x - deg F x := by
      unfold deg
      have filter : ((G \ F).filter (x ∈ ·)) =
          G.filter (x ∈ ·) \ F.filter (x ∈ ·) := by
        ext e
        simp only [Finset.mem_filter,Finset.mem_sdiff]
        tauto
      rw [filter,Finset.card_sdiff_of_subset (show F.filter (x ∈ ·) ⊆ G.filter (x ∈ ·) from fun {_} he => Finset.mem_filter.mpr ⟨fg (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩)]
    rw [eq]
    obtain ⟨a,ha⟩ := g.2.1 x
    obtain ⟨b,hb⟩ := f.2.1 x
    exact ⟨a-b,by omega⟩
  rw [Finset.card_sdiff_of_subset fg,Finset.card_sdiff_of_subset ja,g.2.2,f.2.2,
    Nat.mul_sub]

private theorem nearClear {U W V : Points n} {F : Bag n} {a : ℕ}
    (f : Clear U W F) (bound : (F.card : ℝ) ≤ rho^2 * (a : ℝ))
    (small : V ⊆ U ∨ a < V.card) :
    near (rho^2) (pairs Finset.univ \ F.toFinset) V := by
  intro x _
  have sub := pairs.mono (Finset.subset_univ V)
  have inF : pairs V \ (pairs Finset.univ \ F.toFinset) ⊆ F.toFinset := by
    intro e he
    obtain ⟨h,k⟩ := Finset.mem_sdiff.mp he
    exact Classical.byContradiction fun l => k (Finset.mem_sdiff.mpr ⟨sub h,l⟩)
  rcases small with m|m
  · have emp : pairs V \ (pairs Finset.univ \ F.toFinset) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact (f.good e (Multiset.mem_toFinset.mp (inF he))).2
        ((Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).1.trans m)
    rw [emp]
    simp only [deg,Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
    positivity
  · have b := Finset.card_le_card ((Finset.filter_subset (x ∈ ·) _).trans inF)
    rw [Multiset.toFinset_card_of_nodup f.nodup] at b
    exact (Nat.cast_le.mpr b).trans (bound.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr m.le) (sq_nonneg _)))

private theorem enoughInk {m t : ℕ} (h : 6*t+12 ≤ m) :
    quota (shrink m) + t ≤ quota m := by
  have hs : shrink m + 1 ≤ m := by
    unfold shrink scale
    omega
  have hm := Nat.mul_le_mul (show shrink m ≤ m-1 by omega)
    (show shrink m - 1 ≤ m-1 by omega)
  have eq : (m-1)*(m-1) + (m-1) = m*(m-1) := by
    rw [← Nat.succ_mul, show (m-1).succ = m by omega]
  unfold quota
  omega

private theorem choicesBound {R : Points n} {K : Colors n} {B : ℕ}
    (rb : R.card ≤ B) (kb : K.card ≤ quota B) :
    (((pairs R).powerset ×ˢ K.powerset).filter
      (fun t => valid R t.1 t.2)).card * cost K.card ≤
      (2^(B.choose 2) * 2^(quota B)) * cost (quota B) := by
  apply Nat.mul_le_mul
  · apply le_trans (Finset.card_filter_le _ _)
    rw [Finset.card_product,Finset.card_powerset,Finset.card_powerset,pairs,
      Finset.card_powersetCard]
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by rw [Nat.choose_two_right,Nat.choose_two_right]; exact Nat.div_le_div_right (Nat.mul_le_mul rb (Nat.sub_le_sub_right rb _))))
      (Nat.pow_le_pow_right (by decide) kb)
  · unfold cost
    omega

private theorem finishReserve {R Z : Points n} {K D : Colors n} {N a t : ℕ}
    {H : SystemH n} (sup : Supply H N) (adm : n%6 = 1 ∨ n%6 = 3)
    (rz : R ⊆ Z) (kd : K ⊆ D)
    (count : (((pairs R).powerset ×ˢ K.powerset).filter
      (fun z => valid R z.1 z.2)).card * cost K.card ≤ t)
    (room : Z.card + t ≤ N) (color : D.card + t ≤ quota n)
    (bound : (3:ℝ)*t ≤ rho^2 * (a:ℝ)) :
    ∃ F ⊆ pairs (Finset.univ : Points n), ∃ J : Colors n, Disjoint J D ∧
      valid Finset.univ (pairs Finset.univ \ F) (Finset.univ \ J) ∧
      (∀ V : Points n, V ⊆ Z ∨ a < V.card → near (rho^2) (pairs Finset.univ \ F) V) ∧
      ∀ (L : Graph n) (I : Colors n), valid R L I → I ⊆ K → tiles H (F ∪ L) (J ∪ I) := by
  let S := ((pairs R).powerset ×ˢ K.powerset).filter (fun z => valid R z.1 z.2)
  change S.card * cost K.card ≤ t at count
  have ok : ∀ z ∈ S, valid R z.1 z.2 ∧ z.2 ⊆ K := by
    intro z hz
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hz
    exact ⟨k,Finset.mem_powerset.mp (Finset.mem_product.mp h).2⟩
  obtain ⟨V,F,J,_,f,j,jd,p,q⟩ := collect sup rz kd S ok (by omega) (by omega)
  have pf := packValid p
  have sub : F.toFinset ⊆ pairs Finset.univ := by
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,pf.1 e (Multiset.mem_toFinset.mp he)⟩
  have val : F.toFinset.val = F := by
    have same : F.toFinset = (⟨F,f.nodup⟩ : Graph n) := by
      ext e
      exact Multiset.mem_toFinset
    exact congrArg Finset.val same
  have card : F.card = 3 * J.card := pf.2.2
  have fv : valid Finset.univ F.toFinset J := by
    refine ⟨sub,?_,?_⟩
    · intro x
      change Even (hits F.toFinset.val x)
      rw [val]
      exact pf.2.1 x
    · change F.toFinset.val.card = _
      rw [val,card]
  refine ⟨F.toFinset,sub,J,jd,remValid (completeValid adm) fv sub
    (Finset.subset_univ _),?_,?_⟩
  · intro U hu
    exact nearClear f (le_trans (by exact_mod_cast (show F.card ≤ 3*t by omega)) bound) hu
  intro L I l ik
  have mem : (L,I) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr l.1,Finset.mem_powerset.mpr ik⟩,l⟩
  have df : Disjoint F L.val := by
    apply Multiset.disjoint_left.mpr
    intro e he el
    exact (f.good e he).2 ((Finset.mem_powersetCard.mp (l.1 el)).1.trans rz)
  have dj : Disjoint J.val I.val := Multiset.disjoint_left.mpr fun {_} h k =>
    Finset.disjoint_left.mp jd h (kd (ik k))
  have packed : Packed H (F + L.val) (J.val + I.val) := q _ mem
  have z := packTiles packed (Multiset.nodup_add.mpr ⟨f.nodup,L.nodup,df⟩)
    (Multiset.nodup_add.mpr ⟨J.nodup,I.nodup,dj⟩)
  have coe {α : Type} [DecidableEq α] (s : Finset α) : s.val.toFinset = s := by
    ext a
    exact Multiset.mem_toFinset
  simpa only [Multiset.toFinset_add,coe] using z

theorem reservation : Reserve := by
  intro B
  let t := (2^(B.choose 2) * 2^(quota B)) * cost (quota B)
  have hr : 0 < rho^2 := by unfold rho theta scale; positivity
  obtain ⟨s,hs⟩ := exists_nat_gt ((3:ℝ)*t / rho^2)
  let a := max B s
  let N := a + t
  have bound : (3:ℝ)*t ≤ rho^2 * (a:ℝ) := by
    rw [mul_comm (rho^2),← div_le_iff₀ hr]
    exact hs.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨a,le_max_left _ _,N,Nat.cast_nonneg _,max (4*N) (6*t+12),?_⟩
  intro m H R Z D K hm adm _ hh rz za rb kd kb ds
  have sup : Supply H N := supply_of_high (le_of_max_le_left hm) hh
  exact finishReserve sup adm rz kd (choicesBound rb kb) (by unfold N; omega)
    (by have := enoughInk (le_of_max_le_right hm); omega) bound

namespace SamplingProof

private theorem power_diff (x y : ℝ) (p : ℕ) :
    |x^(p+1) - y^(p+1)| ≤ ((p : ℝ) + 1) * |x-y| * (max |x| |y|)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    let z := max |x| |y|
    have hz : 0 ≤ z := le_trans (abs_nonneg _) (le_max_left _ _)
    have hx : |x| ≤ z := le_max_left _ _
    have hy : |y| ≤ z := le_max_right _ _
    calc
      _ = |x * (x^(p+1) - y^(p+1)) + (x-y) * y^(p+1)| := by
        congr 1
        ring
      _ ≤ |x * (x^(p+1) - y^(p+1))| + |(x-y) * y^(p+1)| := abs_add_le _ _
      _ = |x| * |x^(p+1) - y^(p+1)| + |x-y| * |y|^(p+1) := by
        rw [abs_mul, abs_mul, abs_pow]
      _ ≤ z * (((p : ℝ) + 1) * |x-y| * z^p) + |x-y| * z^(p+1) :=
        add_le_add (mul_le_mul hx ih (abs_nonneg _) hz)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _) (abs_nonneg _))
      _ = _ := by dsimp [z]; push_cast; ring

private theorem two_powers (x y : ℝ) (k : ℕ) (hd : |x-y| ≤ 2) :
    x^(2*k+1) * (x-y) + y^(2*k+1) * (y-x) ≤
      4 * (2*(k : ℝ)+1) * (x^(2*k) + y^(2*k)) := by
  have even_abs (t : ℝ) : |t|^(2*k) = t^(2*k) := by rw [pow_mul, sq_abs, ← pow_mul]
  have hn (t : ℝ) : 0 ≤ t^(2*k) := by rw [← even_abs]; positivity
  have hmax : (max |x| |y|)^(2*k) ≤ x^(2*k) + y^(2*k) := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h, even_abs]
      exact le_add_of_nonneg_left (hn _)
    · rw [max_eq_left h, even_abs]
      exact le_add_of_nonneg_right (hn _)
  have hb := power_diff x y (2*k)
  push_cast at hb
  calc
    _ = (x^(2*k+1) - y^(2*k+1)) * (x-y) := by ring
    _ ≤ |(x^(2*k+1) - y^(2*k+1)) * (x-y)| := le_abs_self _
    _ = |x^(2*k+1) - y^(2*k+1)| * |x-y| := abs_mul _ _
    _ ≤ ((2*(k : ℝ)+1) * |x-y| * (max |x| |y|)^(2*k)) * |x-y| :=
      mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ ≤ ((2*(k : ℝ)+1) * 2 * (x^(2*k) + y^(2*k))) * 2 := by
      have h0 := hn x
      have h1 := hn y
      gcongr
    _ = _ := by ring

section
variable {α : Type} [Fintype α] [DecidableEq α]

private def errorSum (f : α → α → ℝ) (σ : Equiv.Perm α) : ℝ :=
  (∑ i, f i (σ i)) - (∑ i, ∑ j, f i j) / (Fintype.card α : ℝ)

private theorem swap_diff (f : α → α → ℝ) (σ : Equiv.Perm α) (i j : α) :
    errorSum f σ - errorSum f (σ * Equiv.swap i j) =
      f i (σ i) + f j (σ j) - f i (σ j) - f j (σ i) := by
  have h (r : α) :
      f r ((σ * Equiv.swap i j) r) =
        f r (σ r) + (if r = i then f i (σ j) - f i (σ i) else 0) +
          (if r = j then f j (σ i) - f j (σ j) else 0) := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases hi : r = i
    · subst r
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij]
    by_cases hj : r = j
    · subst r
      simp [hi]
    simp [hi, hj]
  unfold errorSum
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem drift (f : α → α → ℝ) (σ : Equiv.Perm α)
    (hv : 0 < (Fintype.card α : ℝ)) :
    (∑ i, ∑ j, (errorSum f σ - errorSum f (σ * Equiv.swap i j))) =
      2 * (Fintype.card α : ℝ) * errorSum f σ := by
  have h : (∑ i, ∑ j, f i (σ j)) = ∑ i, ∑ j, f i j :=
    Finset.sum_congr rfl (fun i _ => Equiv.sum_comp σ (f i))
  have h' : (∑ i, ∑ j, f j (σ i)) = ∑ i, ∑ j, f i j :=
    Finset.sum_comm.trans h
  simp only [swap_diff, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h, h']
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  unfold errorSum
  field_simp
  ring

private theorem paired (g : Equiv.Perm α → ℝ) (k : ℕ) (i j : α)
    (h : ∀ σ, |g σ - g (σ * Equiv.swap i j)| ≤ 2) :
    (∑ σ, g σ^(2*k+1) * (g σ - g (σ * Equiv.swap i j))) ≤
      4 * (2*(k : ℝ)+1) * ∑ σ, g σ^(2*k) := by
  let t : Equiv.Perm α := Equiv.swap i j
  have inv (σ : Equiv.Perm α) : σ * t * t = σ := by
    ext r
    simp [t]
  have eq (a : Equiv.Perm α → ℝ) : (∑ σ, a (σ * t)) = ∑ σ, a σ :=
    Equiv.sum_comp (Equiv.mulRight t) a
  have h1 := eq (fun σ => g σ^(2*k+1) * (g σ - g (σ * t)))
  have h2 := eq (fun σ => g σ^(2*k))
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun σ _ => two_powers (g σ) (g (σ * t)) k (h σ))
  simp only [inv] at h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2] at hh
  change (∑ σ, g σ^(2*k+1) * (g σ - g (σ * t))) ≤ _
  linarith only [hh]

private theorem next_moment (f : α → α → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    (hv : 0 < (Fintype.card α : ℝ)) (k : ℕ) (hk : k < 10) :
    (∑ σ, errorSum f σ^(2*(k+1))) ≤
      40 * (Fintype.card α : ℝ) * ∑ σ, errorSum f σ^(2*k) := by
  let v := (Fintype.card α : ℝ)
  let g := errorSum f
  have hswap (i j : α) (σ : Equiv.Perm α) : |g σ - g (σ * Equiv.swap i j)| ≤ 2 := by
    dsimp [g]
    rw [swap_diff, abs_le]
    constructor <;> linarith [hf i (σ i), hf j (σ j), hf i (σ j), hf j (σ i)]
  have hg (σ : Equiv.Perm α) :
      2 * v * g σ^(2*(k+1)) =
        ∑ i, ∑ j, g σ^(2*k+1) * (g σ - g (σ * Equiv.swap i j)) := by
    simp only [← Finset.mul_sum]
    rw [drift f σ hv]
    dsimp [g, v]
    ring
  have hm : 0 ≤ ∑ σ, g σ^(2*k) := by
    apply Finset.sum_nonneg
    intro σ _
    rw [pow_mul]
    positivity
  have hk' : (k : ℝ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
  have hcoef : 4 * (2*(k : ℝ)+1) ≤ 80 := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*v by dsimp [v]; positivity)
  calc
    _ = ∑ σ, ∑ i, ∑ j, g σ^(2*k+1) * (g σ - g (σ * Equiv.swap i j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun σ _ => hg σ)
    _ = ∑ i, ∑ j, ∑ σ, g σ^(2*k+1) * (g σ - g (σ * Equiv.swap i j)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ ≤ ∑ _i : α, ∑ _j : α, 80 * ∑ σ, g σ^(2*k) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      exact (paired g k i j (hswap i j)).trans (mul_le_mul_of_nonneg_right hcoef hm)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [g, v]
      ring

private theorem moment (f : α → α → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    (hv : 0 < (Fintype.card α : ℝ)) (k : ℕ) (hk : k ≤ 10) :
    (∑ σ, errorSum f σ^(2*k)) ≤
      (40 * (Fintype.card α : ℝ))^k * (Fintype.card (Equiv.Perm α) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (40 * _)]
    rw [mul_assoc]
    exact (next_moment f hf hv k hk).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))

private theorem simultaneous {ι : Type} (T : Finset ι) (f : ι → α → α → ℝ)
    (hf : ∀ t i j, 0 ≤ f t i j ∧ f t i j ≤ 1)
    (ht : T.card ≤ Fintype.card α ^ 4) (hv : (40 : ℝ)^10 < (Fintype.card α : ℝ))
    (r : ℝ) (hr : 0 < r) (he : r^4 * (Fintype.card α : ℝ) = 1) :
    ∃ σ : Equiv.Perm α, ∀ t ∈ T, |errorSum (f t) σ| ≤ r * Fintype.card α := by
  let v := (Fintype.card α : ℝ)
  let w := (Fintype.card (Equiv.Perm α) : ℝ)
  have vp : 0 < v := lt_trans (by norm_num) hv
  have wp : 0 < w := by
    dsimp [w]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm α))
  have ht' : (T.card : ℝ) ≤ v^4 := by dsimp [v]; exact_mod_cast ht
  have hu : (r*v)^20 = v^15 := by
    calc
      _ = (r^4 * v)^5 * v^15 := by ring
      _ = _ := by rw [show r^4 * v = 1 from he]; ring
  let F (σ : Equiv.Perm α) (t : ι) := errorSum (f t) σ ^ 20
  have small : (∑ σ, ∑ t ∈ T, F σ t) < ∑ _σ : Equiv.Perm α, (r*v)^20 := by
    calc
      _ = ∑ t ∈ T, ∑ σ, F σ t := Finset.sum_comm
      _ ≤ ∑ _t ∈ T, (40*v)^10 * w :=
        Finset.sum_le_sum (fun t _ => moment (f t) (hf t) vp 10 le_rfl)
      _ = T.card * ((40*v)^10 * w) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ v^4 * ((40*v)^10 * w) := mul_le_mul_of_nonneg_right ht' (by positivity)
      _ = 40^10 * (v^14 * w) := by ring
      _ < v * (v^14 * w) := mul_lt_mul_of_pos_right hv (by positivity)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hu]
        dsimp [w]
        ring
  obtain ⟨σ, _, hs⟩ := Finset.exists_lt_of_sum_lt small
  refine ⟨σ, fun t ht0 => ?_⟩
  have nonneg (a : ι) (_ : a ∈ T) : 0 ≤ F σ a := by dsimp [F]; positivity
  have h1 : F σ t ≤ ∑ a ∈ T, F σ a := Finset.single_le_sum nonneg ht0
  by_contra! hbad
  have h2 : (r*v)^20 < |errorSum (f t) σ|^20 :=
    pow_lt_pow_left₀ hbad (by positivity) (by decide)
  rw [show |errorSum (f t) σ|^20 = errorSum (f t) σ^20 from
    (show Even 20 by decide).pow_abs _] at h2
  exact (not_lt_of_ge h1) (hs.trans h2)

end

private theorem subsize {α : Type} (V : Finset α) {u : ℕ} (h : u ≤ V.card) :
    ∃ U ⊆ V, U.card = u := by
  have hp : 0 < (V.powersetCard u).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos h
  obtain ⟨U, hU⟩ := Finset.card_pos.mp hp
  exact ⟨U, Finset.mem_powersetCard.mp hU⟩

private theorem sample_set {α ι : Type} [DecidableEq α]
    (V : Finset α) (T : Finset ι) (p : ι → α → Prop)
    [∀ t, DecidablePred (p t)] (u : ℕ) (hu : u ≤ V.card)
    (ht : T.card ≤ V.card ^ 4) (hv : (40 : ℝ)^10 < (V.card : ℝ))
    (r : ℝ) (hr : 0 < r) (he : r^4 * (V.card : ℝ) = 1) :
    ∃ U ⊆ V, U.card = u ∧ ∀ t ∈ T,
      (u : ℝ) * (V.filter (p t)).card / V.card - r * V.card ≤
        ((U.filter (p t)).card : ℝ) := by
  have hc : Fintype.card ↥V = V.card := Fintype.card_coe V
  obtain ⟨S, -, hs⟩ := subsize (Finset.univ : Finset ↥V)
    (show u ≤ _ by rw [Finset.card_univ, hc]; exact hu)
  let a (t : ι) (x : α) : ℝ := if p t x then 1 else 0
  let f (t : ι) (i j : ↥V) := if i ∈ S then a t j.val else 0
  have hf (t : ι) (i j : ↥V) : 0 ≤ f t i j ∧ f t i j ≤ 1 := by
    dsimp [f, a]
    split_ifs <;> norm_num
  obtain ⟨σ, hσ⟩ := simultaneous T f hf (by rw [hc]; exact ht) (by rw [hc]; exact hv)
    r hr (by rw [hc]; exact he)
  let e : ↥V → α := fun i => (σ i).val
  have ei : Function.Injective e := fun _ _ h => σ.injective (Subtype.ext h)
  let U := S.image e
  have uv : U ⊆ V := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (σ i).property
  have uc : U.card = u := (Finset.card_image_of_injective _ ei).trans hs
  refine ⟨U, uv, uc, fun t ht0 => ?_⟩
  have count (B : Finset α) : (∑ z ∈ B, a t z) = ((B.filter (p t)).card : ℝ) := by
    dsimp [a]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have all : (∑ j : ↥V, a t j.val) = ((V.filter (p t)).card : ℝ) := by
    rw [← count]
    exact Finset.sum_attach V (a t)
  have fil : (Finset.univ.filter (fun i => i ∈ S)) = S := by ext; simp
  have total : (∑ i, ∑ j, f t i j) = (u : ℝ) * (V.filter (p t)).card := by
    have row (i : ↥V) : (∑ j, f t i j) =
        if i ∈ S then ((V.filter (p t)).card : ℝ) else 0 := by
      by_cases h : i ∈ S
      · simpa only [f, if_pos h] using all
      · simp [f, h]
    simp only [row]
    rw [← Finset.sum_filter, fil,
      Finset.sum_const, nsmul_eq_mul, hs]
  have chosen : (∑ i, f t i (σ i)) = ((U.filter (p t)).card : ℝ) := by
    rw [← count]
    change (∑ i : ↥V, if i ∈ S then a t (e i) else 0) = ∑ z ∈ S.image e, a t z
    rw [← Finset.sum_filter, fil, Finset.sum_image ei.injOn]
  have err := (abs_le.mp (hσ t ht0)).1
  unfold errorSum at err
  rw [chosen, total, hc] at err
  linarith only [err]

private def target (r : ℝ) := 3 / 4 - 2 * (scale : ℝ) * r

private def Good (H : SystemH n) (C : Colors n) (V U : Points n) (r : ℝ) : Prop :=
  ∀ i ∈ C, ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
    target r * U.card ≤ (completions (H i) U x y : ℝ)

private theorem root_exists {v : ℕ} (hv : 0 < v) :
    ∃ r : ℝ, 0 < r ∧ r^4 * (v : ℝ) = 1 := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  refine ⟨1 / Real.sqrt (Real.sqrt v), by positivity, ?_⟩
  have h4 : (Real.sqrt (Real.sqrt v))^4 = (v : ℝ) := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hv'.le]
  rw [div_pow, h4, one_pow, div_mul_cancel₀ _ hv'.ne']

private theorem good_rich {H : SystemH n} {C : Colors n} {V U : Points n} {r : ℝ}
    (hu : (2000000 * scale)^4 ≤ U.card) (he : r^4 * (U.card : ℝ) = 1)
    (h : Good H C V U r) : rich H C V U := by
  have hu' : (2000000 * (scale : ℝ))^4 ≤ (U.card : ℝ) := by exact_mod_cast hu
  have small : 2000000 * (scale : ℝ) * r ≤ 1 := by
    by_contra! bad
    have lt := pow_lt_pow_left₀ bad (by norm_num) (show (4 : ℕ) ≠ 0 by decide)
    rw [one_pow, mul_pow, mul_comm _ (r^4)] at lt
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hu' (show 0 ≤ r^4 by positivity)).trans
      he.le)) lt
  have hd : density ≤ target r := by
    unfold density target
    linarith only [small]
  intro i hi x hx y hy ne
  exact (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans (h i hi x hx y hy ne)

private theorem root_grows {v u : ℕ} (hu : 0 < u) (h : 16*u ≤ v)
    {r t : ℝ} (ht : 0 < t) (er : r^4 * (v : ℝ) = 1) (et : t^4 * (u : ℝ) = 1) :
    2*r ≤ t := by
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have h' : 16 * (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast h
  by_contra! bad
  have lt := mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ bad ht.le (show (4 : ℕ) ≠ 0 by decide)) hu'
  have le : (2*r)^4 * (u : ℝ) ≤ 1 := by
    calc
      _ = r^4 * (16 * (u : ℝ)) := by ring
      _ ≤ r^4 * (v : ℝ) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = 1 := er
  exact (not_lt_of_ge le) (et.symm.trans_lt lt)

private theorem transfer {v u N L : ℕ} {r t : ℝ} (hv : 0 < v)
    (h : v ≤ 2 * scale * u) (hr : 0 < r) (ht : 2*r ≤ t)
    (hN : target r * (v : ℝ) ≤ (N : ℝ))
    (hL : (u : ℝ) * N / v - r * v ≤ (L : ℝ)) :
    target t * (u : ℝ) ≤ (L : ℝ) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have h' : (v : ℝ) ≤ 2 * (scale : ℝ) * u := by exact_mod_cast h
  have loss := mul_le_mul_of_nonneg_left h' hr.le
  have gain := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 2 * (scale : ℝ) * u by positivity)
  have hmean : target r * (u : ℝ) ≤ (u : ℝ) * N / v := by
    rw [le_div_iff₀ hv']
    calc
      _ = (u : ℝ) * (target r * v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)
  unfold target at hmean ⊢
  linarith only [hmean, loss, gain, hL]

private theorem quota_mono {u v : ℕ} (h : u ≤ v) : quota u ≤ quota v :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

private theorem step_sizes {M v : ℕ} (hM : 0 < M) (hv : M * scale < v) :
    M ≤ shrink v ∧ 16 * shrink v ≤ v ∧ v ≤ 2 * scale * shrink v ∧ shrink v < v := by
  have hs : 0 < scale := by norm_num [scale]
  have h16 : 16 ≤ scale := by norm_num [scale]
  have hu : M ≤ shrink v := (Nat.le_div_iff_mul_le hs).mpr hv.le
  have hp : 0 < shrink v := lt_of_lt_of_le hM hu
  have hlo : 16 * shrink v ≤ v := by
    calc
      _ ≤ scale * shrink v := Nat.mul_le_mul_right _ h16
      _ = v / scale * scale := Nat.mul_comm _ _
      _ ≤ _ := Nat.div_mul_le_self _ _
  have hhi : v < (shrink v + 1) * scale := (Nat.div_lt_iff_lt_mul hs).mp
    (Nat.lt_succ_self (v / scale))
  refine ⟨hu, hlo, ?_, by omega⟩
  calc
    _ ≤ (shrink v + 1) * scale := hhi.le
    _ ≤ (2 * shrink v) * scale := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem sample_layer (H : SystemH n) (C : Colors n) (V : Points n)
    (hc : C.card = quota V.card) (hv : 40^10 < V.card)
    {r : ℝ} (hr : 0 < r) (er : r^4 * (V.card : ℝ) = 1)
    (hgood : Good H C V V r) (u : ℕ) (hu : u ≤ V.card)
    (hh : V.card ≤ 2 * scale * u) {t : ℝ} (ht : 2*r ≤ t) :
    ∃ U ⊆ V, U.card = u ∧ Good H C V U t := by
  let T := C.product (V.product V)
  have hq : C.card ≤ V.card * V.card := by
    rw [hc]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have size : T.card ≤ V.card ^ 4 := by
    dsimp [T]
    rw [Finset.card_product, Finset.card_product]
    exact (Nat.mul_le_mul_right _ hq).trans (le_of_eq (by ring))
  let p (a : Hue n × Fin n × Fin n) (z : Fin n) : Prop :=
    z ≠ a.2.1 ∧ z ≠ a.2.2 ∧ (insert z {a.2.1, a.2.2} : Points n) ∈ H a.1
  let : ∀ a, DecidablePred (p a) := fun a z => by dsimp [p]; infer_instance
  obtain ⟨U, uv, us, good⟩ := sample_set V T p u hu size (by exact_mod_cast hv) r hr er
  refine ⟨U, uv, us, ?_⟩
  intro i hi x hx y hy ne
  have ha : (i, x, y) ∈ T := Finset.mem_product.mpr ⟨hi, Finset.mem_product.mpr ⟨hx, hy⟩⟩
  rw [us]
  exact transfer (lt_trans (by norm_num) hv) hh hr ht (hgood i hi x hx y hy ne)
    (good (i, x, y) ha)

private theorem initial (H : SystemH n) (hh : high H 0) {r : ℝ} (hr : 0 < r) :
    Good H Finset.univ Finset.univ Finset.univ r := by
  intro i _ x _ y _ ne
  let S := {z : Fin n | z ≠ x ∧ z ≠ y ∧ (insert z {x, y} : Points n) ∈ H i}
  have he : S.ncard = completions (H i) Finset.univ x y := by
    rw [Set.ncard_eq_toFinset_card]
    unfold completions
    congr 1
    ext z
    simp [S]
  have hm : (3 : ℝ) * n / 4 + 0 ≤ (S.ncard : ℝ) := hh i x y ne
  rw [he] at hm
  rw [Finset.card_univ, Fintype.card_fin]
  have hpos : 0 ≤ 2 * (scale : ℝ) * r * n := by positivity
  unfold target
  linarith only [hm, hpos]

private theorem build (H : SystemH n) {b M a : ℕ}
    (hb : b ≤ M) (h40 : 40^10 < M) (hscale : (2000000 * scale)^4 ≤ M)
    (ha : M * scale ≤ a) (s : ℕ) :
    ∀ (V : Points n) (C : Colors n) (r : ℝ), V.card ≤ s → M ≤ V.card →
      C.card = quota V.card → 0 < r → r^4 * (V.card : ℝ) = 1 → Good H C V V r →
    ∃ (Z R U : Points n) (D K : Colors n),
      Z ⊆ V ∧ R ⊆ Z ∧ Z.card ≤ a ∧ R.card ≤ M * scale ∧
      K ⊆ C ∧ K.card ≤ quota (M * scale) ∧ (M * scale < V.card → K ⊆ D) ∧
      ∀ Y : Points n, Z ⊆ Y → (V ⊆ Y ∨ a < V.card) ∧ Tower H b a Y V C U D R K := by
  have hM : 0 < M := lt_trans (by norm_num) h40
  induction s with
  | zero =>
    intro V C r hs hv
    omega
  | succ s ih =>
    intro V C r hs hv hc hr er good
    by_cases last : V.card ≤ M * scale
    · refine ⟨V, V, ∅, ∅, C, Finset.Subset.refl _, Finset.Subset.refl _, last.trans ha,
        last, Finset.Subset.refl _, hc.le.trans (quota_mono last), ?_, ?_⟩
      · intro h
        exact (not_lt_of_ge last h).elim
      · exact fun Y zy => ⟨Or.inl zy, Tower.stop⟩
    have big := lt_of_not_ge last
    obtain ⟨hmu, hlo, hhi, lt⟩ := step_sizes hM big
    have hp := lt_of_lt_of_le hM hmu
    obtain ⟨t, ht, et⟩ := root_exists hp
    obtain ⟨U, uv, us, gu⟩ := sample_layer H C V hc (h40.trans_le hv) hr er good
      (shrink V.card) lt.le hhi (root_grows hp hlo ht er et)
    have um : M ≤ U.card := hmu.trans us.ge
    have lt' : U.card < V.card := us.trans_lt lt
    have et' : t^4 * (U.card : ℝ) = 1 := by rw [us]; exact et
    obtain ⟨D, dc, ds⟩ := subsize C ((quota_mono lt'.le).trans hc.ge)
    have gd : Good H D U U t :=
      fun i hi x hx y hy => gu i (dc hi) x (uv hx) y (uv hy)
    obtain ⟨Z, R, W, J, K, zu, rz, za, rb, kd, kb, -, tail⟩ :=
      ih U D t (by omega) um ds ht et' gd
    have extend (Y : Points n) (zy : Z ⊆ Y) (cut : V ⊆ Y ∨ a < V.card) :
        (V ⊆ Y ∨ a < V.card) ∧ Tower H b a Y V C U D R K := by
      obtain ⟨uy, tw⟩ := tail Y zy
      exact ⟨cut, Tower.step (hb.trans hv) cut uv us uy dc ds
        (good_rich (hscale.trans hv) er good) (good_rich (hscale.trans um) et' gu) tw⟩
    by_cases small : V.card ≤ a
    · have zv := zu.trans uv
      exact ⟨V, R, U, D, K, Finset.Subset.refl _, rz.trans zv, small, rb, kd.trans dc,
        kb, fun _ => kd, fun Y vy => extend Y (zv.trans vy) (Or.inl vy)⟩
    · exact ⟨Z, R, U, D, K, zu.trans uv, rz, za, rb, kd.trans dc, kb, fun _ => kd,
        fun Y zy => extend Y zy (Or.inr (lt_of_not_ge small))⟩

end SamplingProof

theorem sampling : Sampling := by
  intro b
  let M := max (max b (40^10 + 1)) ((2000000 * scale)^4)
  have hb : b ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h40 : 40^10 < M := (Nat.lt_succ_self _).trans_le
    ((le_max_right _ _).trans (le_max_left _ _))
  have hscale : (2000000 * scale)^4 ≤ M := le_max_right _ _
  refine ⟨M * scale, ?_⟩
  intro a ha
  refine ⟨a+1, ?_⟩
  intro m H hm hh
  have ham : a < m := hm
  have bm : M * scale < m := ha.trans_lt ham
  have mm : M ≤ m := (Nat.le_mul_of_pos_right M (show 0 < scale by norm_num [scale])).trans bm.le
  obtain ⟨r, hr, er⟩ := SamplingProof.root_exists (Nat.zero_lt_of_lt ham)
  let V : Points m := Finset.univ
  let C : Colors m := Finset.univ
  have vs : V.card = m := by simp [V]
  have cs : C.card = quota V.card := by simp [C, Hue, vs]
  obtain ⟨Z, R, U, D, K, -, rz, za, rb, -, kb, kd, tw⟩ :=
    SamplingProof.build H hb h40 hscale ha m V C r vs.le (mm.trans vs.ge) cs hr
      (by rw [vs]; exact er) (SamplingProof.initial H hh hr)
  have t := (tw Z (Finset.Subset.refl _)).2
  have ds := t.front.2.2.2
  rw [vs] at ds
  exact ⟨Z, R, U, D, K, rz, za, rb, kd (bm.trans_le vs.ge), kb, ds, ham, t⟩

theorem main_proof : type_of% @OMA.S_arxiv_2310_15909.main :=
  assemble (cover_down fractional nibble rainbow) reservation sampling

end
end OMA.S_arxiv_2310_15909
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15909.main := OMA.S_arxiv_2310_15909.main_proof
