import OMAStatements.S_oeis_a324918

-- Reduction oeis-a324918.R1 of A324918
-- Credit: @para1lel
/-
Defant, Counting 3-Stack-Sortable Permutations, arXiv:1903.09138,
Conjectures 9.2–9.4. We work directly from the fold in the statement.

Cut an ordered forest of input words at the word containing the maximum.
Its left and right subwords give two extra slots on the left. After the
second pass the output has the form X ++ Y ++ [maximum]. If X is nonempty,
all its letters except its last must be below every letter of Y. The rank
of the last letter can be inserted at exactly the direct-sum cuts of Y.
The bijection in put_inj and put_surj gives the weighted recurrence Census.

Pairing consecutive split positions proves even_input for all positive even
sizes. At size 2m+1 the remaining parity is the exclusive or of two bits.
One comes from three slots and the other from a convolution. Both are given
by integer arithmetic on a table of polynomials evaluated in a sufficiently
large base. No permutation enumeration is needed in the two open estimates.
The exact block identity and the estimates imply exponent 1 and the uniform
comparison. The initial comparison through 40 is checked by the kernel.
-/
namespace OMA.R_oeis_a324918_R1
open Finset OMA.S_oeis_a324918
open scoped Classical

private abbrev Forest := List (List ℕ)

private def Valid (n k : ℕ) (F : Forest) := F.length = k ∧ F.flatten.Perm (List.range n)

private def post (F : Forest) := (F.map stackSort).flatten
private def out (F : Forest) := stackSort (post F)
private def Clean (w : List ℕ) := (stackSort w).Pairwise (· < ·)
private def Cut (w : List ℕ) (i : ℕ) := ∀ x ∈ w.take i, ∀ y ∈ w.drop i, x < y
private noncomputable def cuts (w : List ℕ) := (range (w.length+1)).filter (Cut w)
private noncomputable def width (w : List ℕ) := (cuts w).card - 1
private def OK (n k : ℕ) (F : Forest) := Valid n k F ∧ Clean (out F)

private def splice (m : ℕ) (F G : Forest) : Forest :=
  F.dropLast.dropLast ++ [(F.dropLast.getLast?.getD []) ++ m :: (F.getLast?.getD [])] ++ G

private def bump (i a y : ℕ) := if i+y < a then i+y else i+y+1
private def stretch (i a x : ℕ) := if x < i then x else a + (x-i)
private def relabel (f : ℕ → ℕ) (F : Forest) := F.map (List.map f)

private def crosses (X Y : List ℕ) (a : ℕ) :=
  (∀ x ∈ X, ∀ y ∈ Y, x < y) ∧ ∀ y ∈ Y, ∀ z ∈ Y, y < a → a < z →
    ∀ B C D : List ℕ, Y ≠ B ++ z :: (C ++ y :: D)

private def passStep (state : List ℕ × List ℕ) (x : ℕ) : List ℕ × List ℕ :=
  let smaller := fun v : ℕ => decide (v < x)
  (x :: state.1.dropWhile smaller, state.2 ++ state.1.takeWhile smaller)

private def passRun (w s o : List ℕ) : List ℕ :=
  let state := w.foldl passStep (s, o)
  state.2 ++ state.1

private theorem pass_cons (x : ℕ) (w s o : List ℕ) :
    passRun (x :: w) s o = passRun w (x :: s.dropWhile (fun v => decide (v < x)))
      (o ++ s.takeWhile (fun v => decide (v < x))) := rfl

private theorem pass_perm (w s o : List ℕ) : (passRun w s o).Perm (w ++ o ++ s) := by
  induction w generalizing s o with
  | nil => simp [passRun]
  | cons x w ih =>
    rw [pass_cons]
    let p := fun v : ℕ => decide (v < x)
    have hm : ((w ++ (o ++ s.takeWhile p)) ++ x :: s.dropWhile p).Perm
        (x :: ((w ++ (o ++ s.takeWhile p)) ++ s.dropWhile p)) := by
      apply List.perm_middle
    simpa only [List.append_assoc, List.cons_append, List.takeWhile_append_dropWhile] using
      (ih (x :: s.dropWhile p) (o ++ s.takeWhile p)).trans hm

private theorem ss_perm (L : List ℕ) : (stackSort L).Perm L := by
  change (passRun L [] []).Perm L
  simpa using pass_perm L [] []

-- An untouched bottom of the stack and a prefix of output commute with relabeling.
private theorem pass_transport {f : ℕ → ℕ} (hf : StrictMono f) (w s o b u : List ℕ)
    (hu : ∀ x ∈ w, ∀ y ∈ u, ¬ y < f x) :
    passRun (w.map f) (s.map f ++ u) (b ++ o.map f) = b ++ (passRun w s o).map f ++ u := by
  induction w generalizing s o with
  | nil => simp [passRun]
  | cons x w ih =>
    let p := fun v : ℕ => decide (v < x)
    let q := fun v : ℕ => decide (v < f x)
    have hq (a : ℕ) : q (f a) = p a := by simp [q, p, hf.lt_iff_lt]
    have parts (t : List ℕ) :
        (t.map f ++ u).takeWhile q = (t.takeWhile p).map f ∧
        (t.map f ++ u).dropWhile q = (t.dropWhile p).map f ++ u := by
      induction t with
      | nil =>
        cases u with
        | nil => simp
        | cons y u =>
          have hy := hu x (by simp) y (by simp)
          simp [List.takeWhile, List.dropWhile, q, hy]
      | cons a t ht =>
        cases ha : p a <;> simp [List.takeWhile, List.dropWhile, hq, ha, ht.1, ht.2]
    rw [List.map_cons, pass_cons, pass_cons, (parts s).1, (parts s).2]
    simpa only [List.map_cons, List.cons_append, List.map_append, List.append_assoc] using
      ih (x :: s.dropWhile p) (o ++ s.takeWhile p) (fun z hz => hu z (by simp [hz]))

private theorem ss_max (L R : List ℕ) (m : ℕ) (hl : ∀ x ∈ L, x < m) (hr : ∀ x ∈ R, x < m) : stackSort (L ++ m :: R) = stackSort L ++ stackSort R ++ [m] := by
  have hp : (passRun L [] []).Perm L := ss_perm L
  change passRun (L ++ m :: R) [] [] = passRun L [] [] ++ passRun R [] [] ++ [m]
  unfold passRun at hp ⊢
  rw [List.foldl_append]
  generalize L.foldl passStep ([], []) = st at hp ⊢
  obtain ⟨s, o⟩ := st
  let p := fun v : ℕ => decide (v < m)
  have full (t : List ℕ) (ht : ∀ x ∈ t, x < m) : t.dropWhile p = [] ∧ t.takeWhile p = t := by
    induction t with
    | nil => simp
    | cons a t ih =>
      have ha : p a = true := decide_eq_true (ht a (by simp))
      have h := ih (fun z hz => ht z (by simp [hz]))
      simp [List.dropWhile, List.takeWhile, ha, h.1, h.2]
  have h := full s (fun x hx => hl x (hp.subset (List.mem_append_right o hx)))
  change passRun R (m :: s.dropWhile p) (o ++ s.takeWhile p) = (o ++ s) ++ passRun R [] [] ++ [m]
  rw [h.1, h.2]
  have hu : ∀ x ∈ R, ∀ y ∈ [m], ¬ y < id x := by
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact not_lt_of_ge (hr x hx).le
  simpa using pass_transport strictMono_id R [] [] (o ++ s) [m] hu

private theorem ss_map {f : ℕ → ℕ} (hf : StrictMono f) (w : List ℕ) : stackSort (w.map f) = (stackSort w).map f := by
  change passRun (w.map f) [] [] = (passRun w [] []).map f
  simpa using pass_transport hf w [] [] [] [] (by simp)

private theorem pass_singleton {n : ℕ} {w : List ℕ} (h : w.Perm (List.range n)) :
    OK n 1 [w] ↔ stackSort (stackSort (stackSort w)) = List.range n := by
  have hp : (stackSort (stackSort (stackSort w))).Perm (List.range n) :=
    (ss_perm _).trans ((ss_perm _).trans ((ss_perm _).trans h))
  simp only [OK, Valid, Clean, out, post, List.length_cons, List.length_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, List.map_nil,
    h, and_self, true_and]
  constructor
  · intro ha
    exact hp.eq_of_pairwise (fun _ _ _ _ hab hba => (lt_asymm hab hba).elim) ha
      List.pairwise_lt_range
  · intro he
    rw [he]
    exact List.pairwise_lt_range

-- The permutationWord bijection is adapted from @MBimrose's arxiv-1809.04421.R1.H1,
-- H1Work.fertility_eq_westFertility.
private theorem ss_word (n : ℕ) (S : Finset Forest) (hs : ∀ F, F ∈ S ↔ OK n 1 F) : threeStackCount n = S.card := by
  unfold threeStackCount
  refine Finset.card_bij (fun p _ => [permutationWord p]) ?_ ?_ ?_
  · intro p hp
    have hw : (permutationWord p).Perm (List.range n) := by
      have hn : (permutationWord p).Nodup := by
        rw [permutationWord, List.nodup_ofFn]
        exact Fin.val_injective.comp p.injective
      rw [List.perm_ext_iff_of_nodup hn List.nodup_range]
      intro x
      rw [permutationWord, List.mem_ofFn, List.mem_range]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (p i).isLt, fun hx => ⟨p.symm ⟨x, hx⟩, by simp⟩⟩
    exact (hs _).mpr ((pass_singleton hw).mpr (Finset.mem_filter.mp hp).2)
  · intro p _ q _ he
    have hw : (fun i => (p i).val) = (fun i => (q i).val) :=
      List.ofFn_injective (List.cons.inj he).1
    exact Equiv.ext (fun i => Fin.ext (congrFun hw i))
  · intro F hF
    have h := (hs F).mp hF
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp h.1.1
    have hw : w.Perm (List.range n) := by simpa using h.1.2
    have hl : w.length = n := hw.length_eq.trans List.length_range
    have hd := hw.nodup_iff.mpr List.nodup_range
    let f : Fin n → Fin n := fun i =>
      ⟨w.get (Fin.cast hl.symm i), List.mem_range.mp (hw.subset (List.get_mem w _))⟩
    have hi : Function.Injective f := by
      intro i j hij
      have he : w.get (Fin.cast hl.symm i) = w.get (Fin.cast hl.symm j) := congrArg Fin.val hij
      exact Fin.cast_injective hl.symm (hd.get_inj_iff.mp he)
    let p : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    have he : permutationWord p = w := by
      change List.ofFn (fun i => w.get (Fin.cast hl.symm i)) = w
      exact (List.ofFn_congr hl w.get).symm.trans (List.ofFn_get w)
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg (fun v => [v]) he⟩
    rw [he]
    exact (pass_singleton hw).mp h

private theorem sp_last_two {F : Forest} (fl : 2 ≤ F.length) :
    ∃ A : Forest, ∃ L R : List ℕ, F = A ++ [L] ++ [R] := by
  cases e : F.reverse with
  | nil => simp [← List.length_reverse (as := F), e] at fl
  | cons R rest =>
    cases rest with
    | nil => simp [← List.length_reverse (as := F), e] at fl
    | cons L T =>
      refine ⟨T.reverse, L, R, ?_⟩
      simpa using congrArg List.reverse e

private theorem sp_unfold (m : ℕ) (A G : Forest) (L R : List ℕ) :
    splice m (A ++ [L] ++ [R]) G = A ++ (L ++ m :: R) :: G := by
  simp [splice, List.dropLast_append_of_ne_nil]

private theorem sp_first {α : Type} (P : α → Prop) {A B A' B' : List α} {x x' : α}
    (hx : P x) (hx' : P x') (ha : ∀ a ∈ A, ¬ P a) (ha' : ∀ a ∈ A', ¬ P a)
    (eq : A ++ x :: B = A' ++ x' :: B') : A = A' ∧ x = x' ∧ B = B' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil => exact ⟨rfl, List.cons.inj eq⟩
    | cons a A' =>
      have h : x = a := (List.cons.inj eq).1
      exact (ha' a (by simp) (h ▸ hx)).elim
  | cons a A ih =>
    cases A' with
    | nil =>
      have h : a = x' := (List.cons.inj eq).1
      exact (ha a (by simp) (h.symm ▸ hx')).elim
    | cons b A' =>
      obtain ⟨hab, htail⟩ := List.cons.inj eq
      obtain ⟨hA, hrest⟩ := ih (A' := A') (fun c hc => ha c (by simp [hc]))
        (fun c hc => ha' c (by simp [hc])) htail
      exact ⟨by rw [hab, hA], hrest⟩

private theorem sp_unique {m : ℕ} {F G F' G' : Forest} (fl : 2 ≤ F.length) (fl' : 2 ≤ F'.length) (hf : m ∉ F.flatten) (hf' : m ∉ F'.flatten) (eq : splice m F G = splice m F' G') : F = F' ∧ G = G' := by
  obtain ⟨A, L, R, rfl⟩ := sp_last_two fl
  obtain ⟨A', L', R', rfl⟩ := sp_last_two fl'
  rw [sp_unfold, sp_unfold] at eq
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_append, not_or] at hf hf'
  obtain ⟨rfl, he, rfl⟩ := sp_first (fun w : List ℕ => m ∈ w) (by simp) (by simp)
    (fun w hw hm => hf.1.1 (List.mem_flatten.mpr ⟨w, hw, hm⟩))
    (fun w hw hm => hf'.1.1 (List.mem_flatten.mpr ⟨w, hw, hm⟩)) eq
  obtain ⟨rfl, _, rfl⟩ := sp_first (· = m) rfl rfl (fun _ h e => hf.1.2 (e ▸ h))
    (fun _ h e => hf'.1.2 (e ▸ h)) he
  exact ⟨rfl, rfl⟩

private theorem sp_len {F : Forest} (m : ℕ) (G : Forest) (fl : 2 ≤ F.length) : (splice m F G).length + 1 = F.length + G.length := by
  obtain ⟨A, L, R, rfl⟩ := sp_last_two fl
  rw [sp_unfold]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem sp_flat {F : Forest} (m : ℕ) (G : Forest) (fl : 2 ≤ F.length) : (splice m F G).flatten.Perm (m :: (F.flatten ++ G.flatten)) := by
  obtain ⟨A, L, R, rfl⟩ := sp_last_two fl
  rw [sp_unfold]
  have hp : ((A.flatten ++ L) ++ m :: (R ++ G.flatten)).Perm
      (m :: ((A.flatten ++ L) ++ (R ++ G.flatten))) := List.perm_middle
  simpa [List.append_assoc] using hp

private theorem sp_exists {H : Forest} {m : ℕ} (hm : m ∈ H.flatten) : ∃ F G : Forest, 2 ≤ F.length ∧ H = splice m F G := by
  obtain ⟨w, hw, hmw⟩ := List.mem_flatten.mp hm
  obtain ⟨A, G, rfl⟩ := List.append_of_mem hw
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hmw
  exact ⟨A ++ [L] ++ [R], G, by simp, (sp_unfold m A G L R).symm⟩

private theorem sp_out {F : Forest} (m : ℕ) (G : Forest) (fl : 2 ≤ F.length) (hl : ∀ x ∈ F.flatten, x < m) (hr : ∀ x ∈ G.flatten, x < m) : out (splice m F G) = out F ++ out G ++ [m] := by
  have post_lt {T : Forest} (h : ∀ x ∈ T.flatten, x < m) : ∀ x ∈ post T, x < m := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := List.mem_flatten.mp hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    exact h x (List.mem_flatten.mpr ⟨u, hu, (ss_perm u).mem_iff.mp hxw⟩)
  have he : post (splice m F G) = post F ++ m :: post G := by
    obtain ⟨A, L, R, rfl⟩ := sp_last_two fl
    have hL : ∀ x ∈ L, x < m := fun x hx => hl x (by simp [hx])
    have hR : ∀ x ∈ R, x < m := fun x hx => hl x (by simp [hx])
    rw [sp_unfold]
    simp [post, ss_max L R m hL hR, List.append_assoc]
  unfold out
  rw [he]
  exact ss_max _ _ m (post_lt hl) (post_lt hr)
private theorem sb_max (L R : List ℕ) (m : ℕ) (hl : ∀ x ∈ L, x < m)
    (hr : ∀ x ∈ R, x < m) :
    Clean (L ++ m :: R) ↔ Clean L ∧ Clean R ∧ ∀ x ∈ L, ∀ y ∈ R, x < y := by
  unfold Clean
  rw [ss_max L R m hl hr, List.pairwise_append]
  have hlast : ∀ x ∈ stackSort L ++ stackSort R, ∀ y ∈ [m], x < y := by
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    simp only [List.mem_append, (ss_perm L).mem_iff, (ss_perm R).mem_iff] at hx
    exact hx.elim (hl x) (hr x)
  rw [and_iff_left ⟨List.pairwise_singleton _ _, hlast⟩, List.pairwise_append]
  simp only [(ss_perm L).mem_iff, (ss_perm R).mem_iff]

private theorem sb_append (w : List ℕ) (m : ℕ) (h : ∀ x ∈ w, x < m) : Clean (w ++ [m]) ↔ Clean w := by
  have he : Clean [] := List.Pairwise.nil
  simpa [he] using sb_max w [] m h (by simp)

private theorem sb_pairs (Y : List ℕ) (a : ℕ) :
    Y.Pairwise (fun z y => y < a → a < z → False) ↔
    ∀ y ∈ Y, ∀ z ∈ Y, y < a → a < z →
      ∀ B C D : List ℕ, Y ≠ B ++ z :: (C ++ y :: D) := by
  constructor
  · rintro hp y _ z _ hy hz B C D rfl
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 y (by simp) hy hz
  · intro h
    induction Y with
    | nil => exact List.Pairwise.nil
    | cons b Y ih =>
      refine List.pairwise_cons.mpr ⟨?_, ih ?_⟩
      · intro y hy hya hab
        obtain ⟨C, D, hY⟩ := List.append_of_mem hy
        exact h y (by simp [hy]) b (by simp) hya hab [] C D (by simp [hY])
      · intro y hy z hz hya haz B C D hY
        exact h y (by simp [hy]) z (by simp [hz]) hya haz (b :: B) C D (by simp [hY])

private theorem sb_cross_max (X L R : List ℕ) (a m : ℕ) (h : ∀ x ∈ X, x < a)
    (ham : a < m) (har : a ∉ R) :
    crosses X (L ++ m :: R) a ↔ crosses X L a ∧ ∀ y ∈ R, a < y := by
  unfold crosses
  rw [← sb_pairs, ← sb_pairs, List.pairwise_append]
  constructor
  · rintro ⟨hxy, hL, hR, _⟩
    refine ⟨⟨fun x hx y hy => hxy x hx y (List.mem_append_left _ hy), hL⟩, ?_⟩
    intro y hy
    exact lt_of_le_of_ne (le_of_not_gt fun hya => (List.pairwise_cons.mp hR).1 y hy hya ham)
      (by rintro rfl; exact har hy)
  · rintro ⟨⟨hxy, hL⟩, ha⟩
    have hmr : ∀ y ∈ m :: R, a < y := List.forall_mem_cons.mpr ⟨ham, ha⟩
    refine ⟨?_, hL, ?_, ?_⟩
    · intro x hx y hy
      exact (List.mem_append.mp hy).elim (hxy x hx y) fun h' => (h x hx).trans (hmr y h')
    · apply (sb_pairs _ a).mpr
      intro y hy z hz hya
      exact ((hmr y hy).asymm hya).elim
    · intro z _ y hy hya
      exact ((hmr y hy).asymm hya).elim

private theorem sb_split (Y : List ℕ) (a : ℕ) (ha : a ∉ Y) (hd : Y.Nodup)
    (hn : ¬ ∀ y ∈ Y, y < a) :
    ∃ L R : List ℕ, ∃ m : ℕ, Y = L ++ m :: R ∧ a < m ∧
      (∀ x ∈ L, x < m) ∧ ∀ x ∈ R, x < m := by
  push Not at hn
  obtain ⟨y, hy, hay⟩ := hn
  have hs : Y.toFinset.Nonempty := ⟨y, List.mem_toFinset.mpr hy⟩
  let m := Y.toFinset.max' hs
  have hm : m ∈ Y := List.mem_toFinset.mp (Finset.max'_mem _ hs)
  have hm' : ∀ x ∈ Y, x ≤ m := fun x hx => Finset.le_max' _ _ (List.mem_toFinset.mpr hx)
  have ham : a < m := lt_of_le_of_ne (hay.trans (hm' y hy)) (fun e => ha (e.symm ▸ hm))
  obtain ⟨L, R, hY⟩ := List.append_of_mem hm
  rw [hY] at hd
  have hmL : m ∉ L := fun h => (List.nodup_append.mp hd).2.2 m h m (by simp) rfl
  have hmR : m ∉ R := (List.nodup_cons.mp (List.nodup_append.mp hd).2.1).1
  refine ⟨L, R, m, hY, ham, ?_, ?_⟩
  · intro x hx
    exact lt_of_le_of_ne (hm' x (by rw [hY]; simp [hx])) (fun e => hmL (e ▸ hx))
  · intro x hx
    exact lt_of_le_of_ne (hm' x (by rw [hY]; simp [hx])) (fun e => hmR (e ▸ hx))

private theorem sb_join (X Y : List ℕ) (a : ℕ) (h : ∀ x ∈ X, x < a) (hd : (X ++ a :: Y).Nodup) : Clean (X ++ a :: Y) ↔ Clean (X ++ [a]) ∧ Clean Y ∧ crosses X Y a := by
  by_cases hy : ∀ y ∈ Y, y < a
  · rw [sb_max X Y a h hy, sb_append X a h]
    have hp : ∀ y ∈ Y, ∀ z ∈ Y, y < a → a < z →
        ∀ B C D : List ℕ, Y ≠ B ++ z :: (C ++ y :: D) :=
      fun _ _ z hz _ haz => ((hy z hz).asymm haz).elim
    rw [crosses, and_iff_left hp]
  · obtain ⟨ha, hdY⟩ := List.nodup_cons.mp (List.nodup_append.mp hd).2.1
    obtain ⟨L, R, m, hY, ham, hlm, hrm⟩ := sb_split Y a ha hdY hy
    have hlen : L.length < Y.length := by rw [hY, List.length_append, List.length_cons]; omega
    rw [hY] at hd ha ⊢
    have hxm : ∀ x ∈ X ++ a :: L, x < m := by
      rw [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨fun x hx => (h x hx).trans ham, ham, hlm⟩
    have har : a ∉ R := fun hr => ha (by simp [hr])
    have he : X ++ a :: (L ++ m :: R) = (X ++ a :: L) ++ m :: R := by simp
    rw [he] at hd ⊢
    rw [sb_max _ _ m hxm hrm, sb_join X L a h (List.nodup_append.mp hd).1,
      sb_max L R m hlm hrm, sb_cross_max X L R a m h ham har]
    rw [List.forall_mem_append, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨hx, hl, c⟩, hr, _, haR, hlR⟩
      exact ⟨hx, ⟨hl, hr, hlR⟩, c, haR⟩
    · rintro ⟨hx, ⟨hl, hr, hlR⟩, c, haR⟩
      exact ⟨⟨hx, hl, c⟩, hr, fun x hx y hy => (h x hx).trans (haR y hy), haR, hlR⟩
termination_by Y.length
decreasing_by exact hlen
private theorem st_strict (i t : ℕ) : StrictMono (stretch i (i+t)) := by
  intro x y hxy
  unfold stretch
  split_ifs <;> omega

private theorem bp_strict (i t : ℕ) : StrictMono (bump i (i+t)) := by
  intro x y hxy
  unfold bump
  split_ifs <;> omega

private theorem shs_stretch_range (i t : ℕ) :
    (List.range (i+1)).map (stretch i (i+t)) = List.range i ++ [i+t] := by
  have h : (List.range i).map (stretch i (i+t)) = List.range i := by
    refine (List.map_congr_left ?_).trans (List.map_id _)
    intro x hx
    exact if_pos (List.mem_range.mp hx)
  rw [List.range_succ, List.map_append, h]
  simp [stretch]

private theorem shs_ranges {i j t : ℕ} (ht : t ≤ j) :
    ((List.range (i+1)).map (stretch i (i+t)) ++ (List.range j).map (bump i (i+t))).Perm
      (List.range (i+1+j)) := by
  symm
  refine (List.subperm_of_subset List.nodup_range ?_).perm_of_length_le (by simp)
  rw [shs_stretch_range, List.append_assoc, List.singleton_append]
  intro x hx
  have hxn := List.mem_range.mp hx
  simp only [List.mem_append, List.mem_range, List.mem_cons, List.mem_map]
  by_cases hlo : x < i
  · exact .inl hlo
  right
  rcases lt_trichotomy x (i+t) with h | h | h
  · refine .inr ⟨x-i, by omega, ?_⟩
    unfold bump
    split <;> omega
  · exact .inl h
  · refine .inr ⟨x-i-1, by omega, ?_⟩
    unfold bump
    split <;> omega

private theorem sh_fwd {i j t : ℕ} {F G : Forest} (hf : F.flatten.Perm (List.range (i+1))) (hg : G.flatten.Perm (List.range j)) (ht : t ≤ j) : ((relabel (stretch i (i+t)) F).flatten ++ (relabel (bump i (i+t)) G).flatten).Perm (List.range (i+1+j)) := by
  unfold relabel
  rw [← List.map_flatten, ← List.map_flatten]
  exact ((hf.map _).append (hg.map _)).trans (shs_ranges ht)

private theorem shs_unlabel {f : ℕ → ℕ} {k : ℕ} {F : Forest} (hf : StrictMono f)
    (hp : F.flatten.Perm ((List.range k).map f)) :
    ∃ U : Forest, U.flatten.Perm (List.range k) ∧ F = relabel f U := by
  refine ⟨relabel (Function.invFun f) F, ?_, ?_⟩
  · unfold relabel
    rw [← List.map_flatten]
    have h := hp.map (Function.invFun f)
    rwa [List.map_map, Function.invFun_comp hf.injective, List.map_id] at h
  · unfold relabel
    rw [List.map_map]
    symm
    refine (List.map_congr_left ?_).trans (List.map_id F)
    intro w hw
    change (w.map (Function.invFun f)).map f = w
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id w)
    intro y hy
    obtain ⟨x, _, hxy⟩ := List.mem_map.mp (hp.mem_iff.mp (List.mem_flatten_of_mem hw hy))
    exact Function.invFun_eq ⟨x, hxy⟩

private theorem sh_back {n a : ℕ} {F G : Forest} {X : List ℕ} (hp : (F.flatten ++ G.flatten).Perm (List.range n)) (he : F.flatten.Perm (X ++ [a])) (hl : ∀ x ∈ X, x < a) (hg : ∀ x ∈ X, ∀ y ∈ G.flatten, x < y) : ∃ i j t : ℕ, ∃ U V : Forest, n = i+1+j ∧ a = i+t ∧ t ≤ j ∧ U.flatten.Perm (List.range (i+1)) ∧ V.flatten.Perm (List.range j) ∧ F = relabel (stretch i (i+t)) U ∧ G = relabel (bump i (i+t)) V := by
  have hcat := (he.symm.append_right G.flatten).trans hp
  have hn : n = X.length + 1 + G.flatten.length := by
    simpa only [List.length_range, List.length_append, List.length_singleton] using hcat.length_eq.symm
  rw [List.append_assoc, List.singleton_append] at hcat
  have hnd := (List.nodup_append.mp (hcat.symm.nodup List.nodup_range)).1
  have hmin : ∀ y ∈ a :: G.flatten, X.length ≤ y := by
    intro y hy
    have hsub : X ⊆ List.range y := by
      intro x hx
      apply List.mem_range.mpr
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hl x hx
      · exact hg x hx y hy
    simpa using (List.subperm_of_subset hnd hsub).length_le
  have hx : X.Perm (List.range X.length) := by
    symm
    refine (List.subperm_of_subset List.nodup_range ?_).perm_of_length_le (by simp)
    intro x h
    have hxi := List.mem_range.mp h
    have hmem := hcat.mem_iff.mpr (List.mem_range.mpr (show x < n by omega))
    exact (List.mem_append.mp hmem).resolve_right (fun hy => (hmin x hy).not_gt hxi)
  have ha : a < n := List.mem_range.mp (hcat.mem_iff.mp (by simp))
  obtain ⟨t, hat⟩ := Nat.exists_eq_add_of_le (hmin a (by simp))
  subst a n
  have ht : t ≤ G.flatten.length := by omega
  have hF : F.flatten.Perm ((List.range (X.length+1)).map (stretch X.length (X.length+t))) := by
    rw [shs_stretch_range]
    exact he.trans (hx.append_right _)
  have hG : G.flatten.Perm ((List.range G.flatten.length).map (bump X.length (X.length+t))) := by
    apply (List.perm_append_left_iff F.flatten).mp
    exact hp.trans (((hF.append_right _).trans (shs_ranges ht)).symm)
  obtain ⟨U, hu, hfu⟩ := shs_unlabel (st_strict _ _) hF
  obtain ⟨V, hv, hgv⟩ := shs_unlabel (bp_strict _ _) hG
  exact ⟨X.length, G.flatten.length, t, U, V, rfl, rfl, ht, hu, hv, hfu, hgv⟩
private theorem sc_mem {w : List ℕ} {n : ℕ} : n ∈ cuts w ↔ n ≤ w.length ∧ Cut w n := by
  rw [cuts, mem_filter, mem_range_succ_iff]

private theorem sc_pos (w : List ℕ) : 0 ∈ cuts w := by
  simp [sc_mem, Cut]

private theorem sc_extend (L R : List ℕ) (s : Finset ℕ)
    (sep : ∀ x ∈ L, ∀ y ∈ R, x < y) (hs : ∀ k, k + 1 ∈ cuts R ↔ k ∈ s) :
    width (L ++ R) = width L + s.card := by
  have left (n : ℕ) (hn : n ≤ L.length) : n ∈ cuts (L ++ R) ↔ n ∈ cuts L := by
    rw [sc_mem, sc_mem, List.length_append, and_iff_right (by omega : n ≤ L.length + R.length),
      and_iff_right hn, Cut, Cut, List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
    constructor
    · exact fun hc x hx y hy => hc x hx y (List.mem_append_left _ hy)
    · intro hc x hx y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hc x hx y hy
      · exact sep x (List.take_subset _ _ hx) y hy
  have right (n : ℕ) : L.length + n ∈ cuts (L ++ R) ↔ n ∈ cuts R := by
    rw [sc_mem, sc_mem, List.length_append, Nat.add_le_add_iff_left, Cut, Cut,
      List.take_length_add_append, List.drop_length_add_append]
    apply and_congr_right
    intro _
    constructor
    · exact fun hc x hx => hc x (List.mem_append_right _ hx)
    · intro hc x hx y hy
      rcases List.mem_append.mp hx with hx | hx
      · exact sep x hx y (List.drop_subset _ _ hy)
      · exact hc x hx y hy
  let f := fun k : ℕ => L.length + (k + 1)
  have fi : Function.Injective f := by intro a b h; unfold f at h; omega
  have he : cuts (L ++ R) = cuts L ∪ s.image f := by
    ext n
    rw [mem_union, mem_image]
    by_cases hn : n ≤ L.length
    · rw [left n hn, or_iff_left]
      rintro ⟨k, _, hk⟩
      unfold f at hk
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = L.length + (k + 1) := ⟨n - L.length - 1, by omega⟩
      have hnot : L.length + (k + 1) ∉ cuts L := fun h => hn (sc_mem.mp h).1
      rw [right, hs, or_iff_right hnot]
      exact ⟨fun hk => ⟨k, hk, rfl⟩, fun ⟨a, ha, e⟩ => (show a = k from fi e) ▸ ha⟩
  have hd : Disjoint (cuts L) (s.image f) := by
    refine disjoint_left.mpr ?_
    intro n hn h
    obtain ⟨k, _, rfl⟩ := mem_image.mp h
    have hle := (sc_mem.mp hn).1
    unfold f at hle
    omega
  have hpos : 0 < (cuts L).card := card_pos.mpr ⟨0, sc_pos L⟩
  unfold width
  rw [he, card_union_of_disjoint hd, card_image_of_injective s fi]
  omega

private theorem sc_append (w : List ℕ) (m : ℕ) (h : ∀ x ∈ w, x < m) : width (w ++ [m]) = width w + 1 := by
  have hs (k : ℕ) : k + 1 ∈ cuts [m] ↔ k ∈ ({0} : Finset ℕ) := by simp [sc_mem, Cut]
  simpa using sc_extend w [m] {0} (by simpa using h) hs

private theorem sc_threshold {j t : ℕ} {Y : List ℕ} (hp : Y.Perm (List.range j)) (ht : t ≤ j)
    (h : ∀ z ∈ Y.take t, ∀ y ∈ Y.drop t, t ≤ z → y < t → False) :
    (∀ z ∈ Y.take t, z < t) ∧ ∀ y ∈ Y.drop t, t ≤ y := by
  let p : ℕ → Bool := fun z => decide (z < t)
  have total : ((Y.take t).filter p).length + ((Y.drop t).filter p).length = t := by
    have e : List.range j = List.range t ++ (List.range (j - t)).map (t + ·) := by
      rw [← List.range_add, Nat.add_sub_of_le ht]
    have a : (List.range t).filter p = List.range t :=
      List.filter_eq_self.mpr fun _ hz => decide_eq_true (List.mem_range.mp hz)
    have b : ((List.range (j - t)).map (t + ·)).filter p = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro z hz
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
      simp [p]
    rw [← List.length_append, ← List.filter_append, List.take_append_drop,
      (hp.filter p).length_eq, e, List.filter_append, a, b, List.append_nil, List.length_range]
  have len : (Y.take t).length = t :=
    List.length_take_of_le (by simpa [hp.length_eq] using ht)
  have balance : (∀ z ∈ Y.take t, z < t) ↔ ∀ y ∈ Y.drop t, t ≤ y := by
    have eq : ((Y.take t).filter p).length = (Y.take t).length ↔
        ((Y.drop t).filter p).length = 0 := by omega
    rw [List.length_filter_eq_length_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff] at eq
    simpa [p] using eq
  by_cases hl : ∀ z ∈ Y.take t, z < t
  · exact ⟨hl, balance.mp hl⟩
  · obtain ⟨z, hz, hzt⟩ := not_forall.mp hl |>.imp fun _ h' => not_forall.mp h'
    have hr : ∀ y ∈ Y.drop t, t ≤ y := fun y hy => not_lt.mp (h z hz y hy (not_lt.mp hzt))
    exact ⟨balance.mpr hr, hr⟩

private theorem sc_bounds {j t : ℕ} {Y : List ℕ} (hp : Y.Perm (List.range j)) (ht : t ∈ cuts Y) :
    (∀ z ∈ Y.take t, z < t) ∧ ∀ y ∈ Y.drop t, t ≤ y := by
  obtain ⟨hle, hc⟩ := sc_mem.mp ht
  apply sc_threshold hp (by simpa [hp.length_eq] using hle)
  intro z hz y hy htz hyt
  exact (hc z hz y hy).not_ge (hyt.le.trans htz)

private theorem sc_low {i t y : ℕ} (h : y < t) : bump i (i+t) y < i+t := by
  unfold bump
  split <;> omega

private theorem sc_high (i t y : ℕ) : i+t < bump i (i+t) y ↔ t ≤ y := by
  unfold bump
  split <;> omega

private theorem sc_above (i t : ℕ) (Y : List ℕ) : ∀ y ∈ Y.map (bump i (i+t)), i ≤ y := by
  rw [List.forall_mem_map]
  intro y _
  unfold bump
  split <;> omega

private theorem sc_cross {i j t : ℕ} (Y : List ℕ) (hp : Y.Perm (List.range j)) (ht : t ≤ j) : crosses (List.range i) (Y.map (bump i (i+t))) (i+t) ↔ t ∈ cuts Y := by
  constructor
  · intro hc
    have hb : (∀ z ∈ Y.take t, z < t) ∧ ∀ y ∈ Y.drop t, t ≤ y := by
      apply sc_threshold hp ht
      intro z hz y hy hzt hyt
      obtain ⟨B, C, hB⟩ := List.append_of_mem hz
      obtain ⟨D, E, hD⟩ := List.append_of_mem hy
      let f := bump i (i+t)
      apply hc.2 (f y) (List.mem_map_of_mem (List.drop_subset _ _ hy))
        (f z) (List.mem_map_of_mem (List.take_subset _ _ hz)) (sc_low hyt)
        ((sc_high i t z).mpr hzt) (B.map f) ((C ++ D).map f) (E.map f)
      rw [← List.take_append_drop t Y, hB, hD]
      simp only [List.append_assoc, List.cons_append, List.map_append, List.map_cons, f]
    refine sc_mem.mpr ⟨by simpa [hp.length_eq] using ht, ?_⟩
    exact fun x hx y hy => lt_of_lt_of_le (hb.1 x hx) (hb.2 y hy)
  · intro hcut
    obtain ⟨hl, hr⟩ := sc_bounds hp hcut
    refine ⟨fun x hx y hy => lt_of_lt_of_le (List.mem_range.mp hx) (sc_above i t Y y hy), ?_⟩
    have pw : (Y.map (bump i (i+t))).Pairwise (fun z y => z < i+t ∨ i+t < y) := by
      rw [List.pairwise_map, ← List.take_append_drop t Y, List.pairwise_append]
      exact ⟨List.pairwise_of_forall_mem_list fun z hz _ _ => Or.inl (sc_low (hl z hz)),
        List.pairwise_of_forall_mem_list fun _ _ y hy => Or.inr ((sc_high i t y).mpr (hr y hy)),
        fun z hz _ _ => Or.inl (sc_low (hl z hz))⟩
    intro y _ z _ hy hz B C D he
    rw [he] at pw
    have hzy := (List.pairwise_cons.mp (List.pairwise_append.mp pw).2.1).1 y
      (List.mem_append_right C List.mem_cons_self)
    exact hzy.elim hz.not_gt hy.not_gt

private theorem sc_join {i j t : ℕ} (X Y : List ℕ) (hx : X.Perm (List.range i)) (hy : Y.Perm (List.range j)) (ht : t ∈ cuts Y) : width (X ++ (i+t) :: Y.map (bump i (i+t))) = width (X ++ [i]) + ((cuts Y).filter (t < ·)).card := by
  have xl : ∀ x ∈ X, x < i := fun _ h => List.mem_range.mp (hx.mem_iff.mp h)
  have sep : ∀ x ∈ X, ∀ y ∈ (i+t) :: Y.map (bump i (i+t)), x < y := by
    intro x h
    rw [List.forall_mem_cons]
    exact ⟨lt_of_lt_of_le (xl x h) (Nat.le_add_right _ _),
      fun y hy' => lt_of_lt_of_le (xl x h) (sc_above i t Y y hy')⟩
  have mono (x y : ℕ) : bump i (i+t) x < bump i (i+t) y ↔ x < y := by
    unfold bump
    split_ifs <;> omega
  have hs (k : ℕ) : k + 1 ∈ cuts ((i+t) :: Y.map (bump i (i+t))) ↔
      k ∈ (cuts Y).filter (t ≤ ·) := by
    simp only [mem_filter, sc_mem, Cut, List.length_cons, List.length_map, Nat.succ_le_succ_iff,
      List.take_succ_cons, List.drop_succ_cons, ← List.map_take, ← List.map_drop,
      List.forall_mem_cons, List.forall_mem_map, mono, sc_high]
    constructor
    · rintro ⟨hk, hd, hc⟩
      refine ⟨⟨hk, hc⟩, ?_⟩
      by_contra! hkt
      have htj : t ≤ j := by simpa [hy.length_eq] using (sc_mem.mp ht).1
      have hmem : k ∈ Y := hy.mem_iff.mpr (List.mem_range.mpr (lt_of_lt_of_le hkt htj))
      rw [← List.take_append_drop k Y] at hmem
      rcases List.mem_append.mp hmem with h | h
      · exact (lt_irrefl k) ((sc_bounds hy (sc_mem.mpr ⟨hk, hc⟩)).1 k h)
      · exact hkt.not_ge (hd k h)
    · rintro ⟨⟨hk, hc⟩, htk⟩
      exact ⟨hk, fun y h => (sc_bounds hy ht).2 y (List.drop_subset_drop_left Y htk h), hc⟩
  have hfilter : (cuts Y).filter (t ≤ ·) = insert t ((cuts Y).filter (t < ·)) := by
    ext k
    rw [mem_filter, mem_insert, mem_filter]
    rcases eq_or_ne k t with rfl | h
    · simp [ht]
    · simp [h, le_iff_lt_or_eq, Ne.symm h]
  rw [sc_extend _ _ _ sep hs, sc_append X i xl, hfilter, card_insert_of_notMem (by simp)]
  omega

private theorem sc_rank (Y : List ℕ) : ((cuts Y).image (fun t => ((cuts Y).filter (t < ·)).card)) = range (width Y + 1) ∧ Set.InjOn (fun t => ((cuts Y).filter (t < ·)).card) ↑(cuts Y) := by
  let f := fun t : ℕ => ((cuts Y).filter (t < ·)).card
  have less {a b : ℕ} (hb : b ∈ cuts Y) (hab : a < b) : f b < f a := by
    apply card_lt_card
    constructor
    · intro c hc
      obtain ⟨hc, hbc⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hc, hab.trans hbc⟩
    · intro h
      exact (lt_irrefl b) (mem_filter.mp (h (mem_filter.mpr ⟨hb, hab⟩))).2
  have hinj : Set.InjOn f ↑(cuts Y) := by
    intro a ha b hb he
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((less hb h).ne he.symm)
    · exact h
    · exact False.elim ((less ha h).ne he)
  refine ⟨?_, hinj⟩
  have hcard : width Y + 1 = (cuts Y).card :=
    Nat.sub_add_cancel (card_pos.mpr ⟨0, sc_pos Y⟩)
  rw [hcard]
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
    apply mem_range.mpr
    apply card_lt_card
    refine ⟨filter_subset _ _, fun h => ?_⟩
    exact (lt_irrefl t) (mem_filter.mp (h ht)).2
  · rw [card_range, card_image_iff.mpr hinj]
private def Census (T : ℕ → ℕ → (ℕ → ℕ) → ℕ) : Prop :=
  (∀ k f, T 0 k f = f 0) ∧
  (∀ n f, T (n+1) 0 f = 0) ∧
  (∀ n k f, T (n+1) (k+1) f = ∑ b ∈ range (k+1), ∑ l ∈ range (n+1),
    T l (b+2) (fun u => T (n-l) (k-b) (fun v =>
      if l = 0 then f (v+1) else ∑ r ∈ range (v+1), f (u+r+1)))) ∧
  (∀ n k, ∃ S : Finset (List (List ℕ)), ∃ w : List (List ℕ) → ℕ,
    (∀ F ∈ S, w F ≤ n) ∧ ∀ f, T n k f = ∑ F ∈ S, f (w F)) ∧
  (∀ n, T n 1 (fun _ => 1) = threeStackCount n)

private noncomputable def wordsUpTo {α : Type} (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k+1 => insert [] ((s ×ˢ wordsUpTo s k).image fun x => x.1 :: x.2)

private lemma in_words {α : Type} {s : Finset α} {w : List α} {k : ℕ}
    (hl : w.length ≤ k) (hm : ∀ a ∈ w, a ∈ s) : w ∈ wordsUpTo s k := by
  induction k generalizing w with
  | zero => simp [List.eq_nil_of_length_eq_zero (show w.length = 0 by omega), wordsUpTo]
  | succ k ih =>
    rw [wordsUpTo, mem_insert]
    cases w with
    | nil => exact .inl rfl
    | cons a l =>
      right
      exact mem_image.mpr ⟨(a,l),mem_product.mpr ⟨hm a List.mem_cons_self,
        ih (by simpa using hl) (fun x hx => hm x (List.mem_cons_of_mem _ hx))⟩, rfl⟩

private noncomputable def pool (n k : ℕ) : Finset Forest :=
  (wordsUpTo (wordsUpTo (range n) n) k).filter (OK n k)

private theorem in_pool {n k : ℕ} {F : Forest} : F ∈ pool n k ↔ OK n k F := by
  rw [pool,mem_filter,and_iff_right_of_imp]
  rintro ⟨⟨hl,hp⟩,_⟩
  apply in_words hl.le
  intro w hw
  apply in_words
  · obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hw
    have e := hp.length_eq
    simp only [List.flatten_append,List.flatten_cons,List.length_append,List.length_range] at e
    omega
  · intro x hx
    exact mem_range.mpr <| List.mem_range.mp (hp.subset (List.mem_flatten.mpr ⟨w,hw,hx⟩))

private noncomputable def census (n k : ℕ) (f : ℕ → ℕ) :=
  ∑ F ∈ pool n k, f (width (out F))

private lemma post_perm (F : Forest) : (post F).Perm F.flatten := by
  induction F with
  | nil => exact .refl _
  | cons a l ih => exact (ss_perm a).append ih

private lemma out_perm (F : Forest) : (out F).Perm F.flatten :=
  (ss_perm (post F)).trans (post_perm F)

private lemma out_max {w : List ℕ} {a : ℕ} (ha : a ∈ w) (hl : ∀ x ∈ w, x ≤ a)
    (hd : w.Nodup) : ∃ X, stackSort w = X ++ [a] ∧ ∀ x ∈ X, x < a := by
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp ha
  have hr := List.nodup_cons.mp (List.nodup_append.mp hd).2.1
  have hn : a ∉ L := fun h => (List.nodup_append.mp hd).2.2 a h a List.mem_cons_self rfl
  have le : ∀ x ∈ L, x < a := fun x hx => (hl x (List.mem_append_left _ hx)).lt_of_ne
    (fun he => hn (he ▸ hx))
  have re : ∀ x ∈ R, x < a := fun x hx => (hl x (List.mem_append_right _
    (List.mem_cons_of_mem _ hx))).lt_of_ne (fun he => hr.1 (he ▸ hx))
  refine ⟨_, ss_max L R a le re, ?_⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (fun h => le x ((ss_perm L).subset h))
    (fun h => re x ((ss_perm R).subset h))

private lemma final_label {i : ℕ} {F : Forest} (hf : F.flatten.Perm (List.range (i+1))) :
    ∃ X, out F = X ++ [i] ∧ X.Perm (List.range i) := by
  have hp := (post_perm F).trans hf
  obtain ⟨X,e,-⟩ := out_max (hp.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self i)))
    (fun _ hx => Nat.le_of_lt_succ (List.mem_range.mp (hp.subset hx)))
    (hp.nodup_iff.mpr List.nodup_range)
  refine ⟨X,e,?_⟩
  have hx := (out_perm F).trans hf
  change out F = _ at e
  rw [e,List.range_succ] at hx
  exact List.Perm.cons_inv ((List.perm_append_comm.trans hx).trans List.perm_append_comm)

private lemma relabel_out {f : ℕ → ℕ} (hf : StrictMono f) (F : Forest) :
    out (relabel f F) = (out F).map f := by
  have h : post (relabel f F) = (post F).map f := by
    induction F with
    | nil => rfl
    | cons a l ih =>
      change stackSort (a.map f) ++ post (relabel f l) = (stackSort a ++ post l).map f
      rw [List.map_append, ss_map hf, ih]
  rw [out,h,ss_map hf]; rfl

private lemma relabel_clean {f : ℕ → ℕ} (hf : StrictMono f) (F : Forest) :
    Clean (out (relabel f F)) ↔ Clean (out F) := by
  simp only [Clean,relabel_out hf,ss_map hf,List.pairwise_map,hf.lt_iff_lt]

private lemma relabel_inj {f : ℕ → ℕ} (hf : StrictMono f) : Function.Injective (relabel f) :=
  List.map_injective_iff.mpr (List.map_injective_iff.mpr hf.injective)

private lemma stretch_out {i : ℕ} {X : List ℕ} {F : Forest} (t : ℕ)
    (e : out F = X ++ [i]) (hx : X.Perm (List.range i)) :
    out (relabel (stretch i (i+t)) F) = X ++ [i+t] := by
  have fixX : X.map (stretch i (i+t)) = X := by
    refine ((List.map_inj_left (g := id)).mpr ?_).trans (List.map_id _)
    intro x h
    exact if_pos (List.mem_range.mp (hx.subset h))
  rw [relabel_out (st_strict i t), e, List.map_append, fixX]
  simp [stretch]

private lemma empty_forest {F : Forest} (h : F.flatten = []) :
    F = List.replicate F.length [] := by
  induction F with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨rfl,h'⟩ := List.append_eq_nil_iff.mp (show a ++ l.flatten = [] from h)
    rw [List.length_cons,List.replicate_succ,← ih h']

private theorem census_zero (k : ℕ) (f : ℕ → ℕ) : census 0 k f = f 0 := by
  have h : pool 0 k = {List.replicate k []} := by
    ext F
    rw [in_pool,mem_singleton]
    constructor
    · rintro ⟨⟨hl,hp⟩,-⟩
      exact (empty_forest hp.eq_nil).trans (by rw [hl])
    · rintro rfl
      have e : (List.replicate k ([] : List ℕ)).flatten = [] := by
        induction k <;> simp_all [List.replicate_succ]
      refine ⟨⟨List.length_replicate, by rw [e]; exact .refl _⟩,?_⟩
      rw [(out_perm _).trans (List.Perm.of_eq e) |>.eq_nil]
      exact List.Pairwise.nil
  rw [census,h,sum_singleton]
  have e := (in_pool.mp (h.symm ▸ mem_singleton_self (List.replicate k []) :
    List.replicate k [] ∈ pool 0 k)).1.2
  rw [((out_perm _).trans e).eq_nil]
  have hz : cuts [] = {0} := by ext t; simp [cuts,Cut]
  simp [width,hz]

private theorem census_nil (n : ℕ) (f : ℕ → ℕ) : census (n+1) 0 f = 0 := by
  apply sum_eq_zero
  intro F hf
  obtain ⟨⟨hl,hp⟩,-⟩ := in_pool.mp hf
  rw [List.eq_nil_of_length_eq_zero hl] at hp
  simpa using hp.length_eq

private def leftLab : ℕ → ℕ → Forest → Forest
  | 0, _ => id
  | i+1, t => relabel (stretch i (i+t))

private def rightLab : ℕ → ℕ → Forest → Forest
  | 0, _ => id
  | i+1, t => relabel (bump i (i+t))

private noncomputable def choices (l : ℕ) (G : Forest) :=
  if l = 0 then ({0} : Finset ℕ) else cuts (out G)

private def build (n l t : ℕ) (F G : Forest) := splice n (leftLab l t F) (rightLab l t G)

private noncomputable def rankGain (t : ℕ) (w : List ℕ) := ((cuts w).filter (t < ·)).card

private lemma lab_lengths (l t : ℕ) (F G : Forest) :
    (leftLab l t F).length = F.length ∧ (rightLab l t G).length = G.length ∧
    (leftLab l t F).flatten.length = F.flatten.length := by
  cases l <;> simp [leftLab,rightLab,relabel,← List.map_flatten]

private lemma lab_perm {l j t : ℕ} {F G : Forest} (hf : F.flatten.Perm (List.range l))
    (hg : G.flatten.Perm (List.range j)) (ht : t ≤ j) :
    ((leftLab l t F).flatten ++ (rightLab l t G).flatten).Perm (List.range (l+j)) := by
  cases l with
  | zero => simpa [leftLab,rightLab,hf.eq_nil] using hg
  | succ i => exact sh_fwd hf hg ht

private lemma raw_out {n : ℕ} {F G : Forest} (hl : 2 ≤ F.length)
    (hp : (F.flatten ++ G.flatten).Perm (List.range n)) :
    out (splice n F G) = out F ++ out G ++ [n] ∧
    (Clean (out (splice n F G)) ↔ Clean (out F ++ out G)) ∧
    width (out (splice n F G)) = width (out F ++ out G) + 1 := by
  have e := sp_out n G hl (fun x h => List.mem_range.mp (hp.subset (List.mem_append_left _ h)))
    (fun x h => List.mem_range.mp (hp.subset (List.mem_append_right _ h)))
  have z : ∀ x ∈ out F ++ out G, x < n := fun x h =>
    List.mem_range.mp ((((out_perm F).append (out_perm G)).trans hp).subset h)
  rw [e]
  exact ⟨rfl,sb_append _ _ z,sc_append _ _ z⟩

private lemma joint_labels {i j t : ℕ} {F G : Forest} (hf : F.flatten.Perm (List.range (i+1)))
    (hg : G.flatten.Perm (List.range j)) (ht : t ≤ j) :
    let w := out (leftLab (i+1) t F) ++ out (rightLab (i+1) t G)
    (Clean w ↔ Clean (out F) ∧ Clean (out G) ∧ t ∈ cuts (out G)) ∧
    (t ∈ cuts (out G) → width w = width (out F) + rankGain t (out G)) := by
  obtain ⟨X,e,hx⟩ := final_label hf
  have hy := (out_perm G).trans hg
  let f := stretch i (i+t)
  let g := bump i (i+t)
  let Y := (out G).map g
  have E : out (leftLab (i+1) t F) ++ out (rightLab (i+1) t G) = X ++ (i+t) :: Y := by
    change out (relabel f F) ++ out (relabel g G) = _
    rw [stretch_out t e hx,relabel_out (bp_strict i t),List.append_assoc]; rfl
  have hd := (((out_perm (leftLab (i+1) t F)).append (out_perm (rightLab (i+1) t G))).trans
    (lab_perm hf hg ht)).nodup_iff.mpr List.nodup_range
  rw [E] at hd
  have hX : ∀ x ∈ X, x < i+t := fun x h => (List.mem_range.mp (hx.subset h)).trans_le (by omega)
  have hcross : crosses X Y (i+t) ↔ t ∈ cuts (out G) := by
    rw [← sc_cross (out G) hy ht (i := i)]
    simp only [crosses, hx.mem_iff, Y, g]
  have h1 := relabel_clean (st_strict i t) F
  rw [stretch_out t e hx] at h1
  have h2 := relabel_clean (bp_strict i t) G
  rw [relabel_out (bp_strict i t)] at h2
  change Clean Y ↔ _ at h2
  dsimp only
  rw [E,sb_join X Y _ hX hd,h1,h2,hcross]
  exact ⟨Iff.rfl,fun h => by rw [e]; exact sc_join X (out G) hx hy h⟩

private lemma lab_clean {l j t : ℕ} {F G : Forest} (hf : F.flatten.Perm (List.range l))
    (hg : G.flatten.Perm (List.range j)) (ht : t ≤ j) (hz : l = 0 → t = 0) :
    let w := out (leftLab l t F) ++ out (rightLab l t G)
    (Clean w ↔ Clean (out F) ∧ Clean (out G) ∧ t ∈ choices l G) ∧
    (t ∈ choices l G → width w = if l = 0 then width (out G) else width (out F) + rankGain t (out G)) := by
  cases l with
  | zero =>
    have z : Clean [] := List.Pairwise.nil
    simp [leftLab,rightLab,((out_perm F).trans hf).eq_nil,z,choices,hz rfl]
  | succ i => simpa only [choices, Nat.succ_ne_zero, if_false] using joint_labels hf hg ht

private lemma leading_out {F G : Forest} {n : ℕ} (hp : (F.flatten ++ G.flatten).Perm (List.range n))
    (h : Clean (out F ++ out G)) :
    ∃ l j t : ℕ, ∃ U V : Forest, n = l+j ∧ U.flatten.Perm (List.range l) ∧
      V.flatten.Perm (List.range j) ∧ F = leftLab l t U ∧ G = rightLab l t V ∧
      Clean (out U) ∧ Clean (out V) ∧ t ∈ choices l V := by
  suffices ∃ l j t : ℕ, ∃ U V : Forest, n = l+j ∧ U.flatten.Perm (List.range l) ∧
      V.flatten.Perm (List.range j) ∧ F = leftLab l t U ∧ G = rightLab l t V ∧ t ≤ j ∧
      (l = 0 → t = 0) by
    obtain ⟨l,j,t,U,V,e,hu,hv,rfl,rfl,ht,hz⟩ := this
    exact ⟨l,j,t,U,V,e,hu,hv,rfl,rfl,(lab_clean hu hv ht hz).1.mp h⟩
  by_cases he : F.flatten = []
  · exact ⟨0,n,0,F,G,(zero_add n).symm, by rw [he]; exact .refl _, by simpa [he] using hp,
      rfl,rfl,Nat.zero_le _,fun _ => rfl⟩
  have hd := hp.nodup_iff.mpr List.nodup_range
  let a := F.flatten.max (by simpa using he)
  have hm := List.max_mem (l := F.flatten) (by simpa using he)
  obtain ⟨X,e,lt⟩ := out_max ((post_perm F).mem_iff.mpr hm)
    (fun x hx => List.le_max_of_mem ((post_perm F).subset hx))
    ((post_perm F).nodup_iff.mpr (List.nodup_append.mp hd).1)
  change out F = X ++ [a] at e
  have hd' := ((out_perm F).append (out_perm G)).nodup_iff.mpr hd
  rw [e,List.append_assoc,List.singleton_append] at hd' h
  have c := ((sb_join X (out G) a lt hd').mp h).2.2.1
  obtain ⟨i,j,t,U,V,en,ea,ht,hu,hv,fu,gv⟩ := sh_back hp
    ((out_perm F).symm.trans (List.Perm.of_eq e)) lt
    (fun x hx y hy => c x hx y ((out_perm G).mem_iff.mpr hy))
  exact ⟨i+1,j,t,U,V,en,hu,hv,fu,gv,ht,by simp⟩

private abbrev Piece := Σ _ : ℕ, Σ _ : ℕ, Σ _ : Forest × Forest, ℕ

private noncomputable def pieces (n k : ℕ) : Finset Piece :=
  (range (k+1)).sigma fun b => (range (n+1)).sigma fun l =>
    (pool l (b+2) ×ˢ pool (n-l) (k-b)).sigma fun fg => choices l fg.2

private def put (n : ℕ) (p : Piece) :=
  build n p.2.1 p.2.2.2 p.2.2.1.1 p.2.2.1.2

private lemma in_pieces {n k b l t : ℕ} {F G : Forest} :
    (⟨b,l,(F,G),t⟩ : Piece) ∈ pieces n k ↔ b ≤ k ∧ l ≤ n ∧
      OK l (b+2) F ∧ OK (n-l) (k-b) G ∧ t ∈ choices l G := by
  simp only [pieces,mem_sigma,mem_range,Nat.lt_succ_iff,mem_product,in_pool,and_assoc]

private lemma choice_le {l j t : ℕ} {G : Forest} (hg : G.flatten.Perm (List.range j))
    (ht : t ∈ choices l G) : t ≤ j ∧ (l = 0 → t = 0) := by
  by_cases hz : l = 0
  · have : t = 0 := by simpa [choices,hz] using ht
    simp [this]
  · have hy := mem_range.mp (mem_filter.mp (show t ∈ cuts (out G) by simpa [choices,hz] using ht)).1
    rw [((out_perm G).trans hg).length_eq,List.length_range] at hy
    exact ⟨by omega,fun h => (hz h).elim⟩

private lemma build_spec {n k b l t : ℕ} {F G : Forest}
    (h : (⟨b,l,(F,G),t⟩ : Piece) ∈ pieces n k) :
    OK (n+1) (k+1) (build n l t F G) ∧
    width (out (build n l t F G)) =
      if l = 0 then width (out G)+1 else width (out F)+rankGain t (out G)+1 := by
  obtain ⟨hb,hl,⟨⟨fl,fp⟩,fc⟩,⟨⟨gl,gp⟩,gc⟩,ht⟩ := in_pieces.mp h
  obtain ⟨tj,tz⟩ := choice_le gp ht
  have hp := lab_perm fp gp tj
  rw [Nat.add_sub_of_le hl] at hp
  obtain ⟨lf,lg,-⟩ := lab_lengths l t F G
  have ll : 2 ≤ (leftLab l t F).length := by omega
  have hlen := sp_len n (rightLab l t G) ll
  obtain ⟨-,hc,hw⟩ := raw_out ll hp
  obtain ⟨hc',hw'⟩ := lab_clean fp gp tj tz
  unfold build
  refine ⟨⟨⟨by omega,?_⟩,hc.mpr (hc'.mpr ⟨fc,gc,ht⟩)⟩,?_⟩
  · rw [List.range_succ]
    exact ((sp_flat n _ ll).trans (List.Perm.cons n hp)).trans (List.perm_append_comm (l₁ := [n]))
  · rw [hw,hw' ht]; split <;> rfl

private lemma put_surj {n k : ℕ} (H : Forest) (h : H ∈ pool (n+1) (k+1)) :
    ∃ p ∈ pieces n k, put n p = H := by
  obtain ⟨⟨hl,hp⟩,hc⟩ := in_pool.mp h
  obtain ⟨F,G,fl,rfl⟩ := sp_exists (hp.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n)))
  have e := sp_len n G fl
  have p := (sp_flat n G fl).symm.trans hp
  rw [List.range_succ] at p
  have perm : (F.flatten ++ G.flatten).Perm (List.range n) :=
    List.Perm.cons_inv (p.trans List.perm_append_comm)
  obtain ⟨l,j,t,U,V,en,hu,hv,rfl,rfl,cu,cv,ht⟩ :=
    leading_out perm ((raw_out fl perm).2.1.mp hc)
  obtain ⟨lf,lg,-⟩ := lab_lengths l t U V
  refine ⟨⟨U.length-2,l,(U,V),t⟩,in_pieces.mpr ⟨by omega,by omega,⟨⟨by omega,hu⟩,cu⟩,
    ⟨⟨by omega,?_⟩,cv⟩,ht⟩,rfl⟩
  rwa [show n-l = j by omega]

private lemma lab_recover {n b l t : ℕ} {F G : Forest}
    (hl : l ≤ n) (hf : Valid l (b+2) F) (hg : G.flatten.Perm (List.range (n-l)))
    (ht : t ∈ choices l G) :
    (leftLab l t F).length = b+2 ∧ (leftLab l t F).flatten.length = l ∧
    n ∉ (leftLab l t F).flatten := by
  have p := lab_perm hf.2 hg (choice_le hg ht).1
  rw [Nat.add_sub_of_le hl] at p
  obtain ⟨lf,-,le⟩ := lab_lengths l t F G
  exact ⟨lf.trans hf.1,le.trans (hf.2.length_eq.trans List.length_range),
    fun h => (Nat.lt_irrefl n) (List.mem_range.mp (p.subset (List.mem_append_left _ h)))⟩

private lemma put_inj {n k : ℕ} : Set.InjOn (put n) ↑(pieces n k) := by
  rintro ⟨b,l,⟨F,G⟩,t⟩ hx ⟨c,m,⟨P,Q⟩,u⟩ hy eq
  obtain ⟨-,hl,hf,hg,ht⟩ := in_pieces.mp hx
  obtain ⟨-,hm,hp,hq,hu⟩ := in_pieces.mp hy
  obtain ⟨fl,fe,fn⟩ := lab_recover hl hf.1 hg.1.2 ht
  obtain ⟨pl,pe,pn⟩ := lab_recover hm hp.1 hq.1.2 hu
  change splice n (leftLab l t F) (rightLab l t G) = splice n (leftLab m u P) (rightLab m u Q) at eq
  obtain ⟨lf,rg⟩ := sp_unique (by omega : 2 ≤ (leftLab l t F).length)
    (by omega : 2 ≤ (leftLab m u P).length) fn pn eq
  rw [lf] at fe fl
  obtain rfl : b = c := by omega
  obtain rfl : l = m := by omega
  cases l with
  | zero =>
    obtain rfl := (choice_le hg.1.2 ht).2 rfl
    obtain rfl := (choice_le hq.1.2 hu).2 rfl
    change F = P at lf
    change G = Q at rg
    rw [lf,rg]
  | succ i =>
    obtain ⟨X,e,hX⟩ := final_label hf.1.2
    obtain ⟨Y,d,hY⟩ := final_label hp.1.2
    have lab := congrArg out lf
    simp only [leftLab,stretch_out t e hX,stretch_out u d hY] at lab
    have eqt := (List.append_inj lab (hX.length_eq.trans hY.length_eq.symm)).2
    simp only [List.cons.injEq,and_true,add_right_inj] at eqt
    subst u
    have feq := relabel_inj (st_strict i t) lf
    have geq := relabel_inj (bp_strict i t) rg
    rw [feq,geq]

private theorem census_succ (n k : ℕ) (f : ℕ → ℕ) :
    census (n+1) (k+1) f = ∑ b ∈ range (k+1), ∑ l ∈ range (n+1),
      census l (b+2) (fun u => census (n-l) (k-b) (fun v =>
        if l = 0 then f (v+1) else ∑ r ∈ range (v+1), f (u+r+1))) := by
  have e : pool (n+1) (k+1) = (pieces n k).image (put n) := by
    ext H
    rw [mem_image]
    refine ⟨put_surj H,?_⟩
    rintro ⟨⟨b,l,⟨F,G⟩,t⟩,h,rfl⟩
    exact in_pool.mpr (build_spec h).1
  unfold census
  rw [e,sum_image put_inj]
  simp only [pieces,sum_sigma,sum_product]
  refine sum_congr rfl fun b hb => sum_congr rfl fun l hl =>
    sum_congr rfl fun F hf => sum_congr rfl fun G hg => ?_
  have eqw : ∀ t ∈ choices l G, width (out (build n l t F G)) =
      if l = 0 then width (out G)+1 else width (out F)+rankGain t (out G)+1 := by
    intro t ht
    exact (build_spec (k := k) (b := b) (in_pieces.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hb),
      Nat.le_of_lt_succ (mem_range.mp hl),in_pool.mp hf,in_pool.mp hg,ht⟩)).2
  change (∑ t ∈ choices l G, f (width (out (build n l t F G)))) = _
  rw [sum_congr rfl (fun t ht => congrArg f (eqw t ht))]
  by_cases h : l = 0
  · simp [h,choices]
  · simp only [h,if_false,choices]
    obtain ⟨he,hi⟩ := sc_rank (out G)
    rw [← he,sum_image hi]
    rfl

private theorem census_correct : Census census := by
  refine ⟨census_zero,census_nil,census_succ,?_,?_⟩
  · intro n k
    refine ⟨pool n k, fun F => width (out F), ?_, fun f => rfl⟩
    intro F h
    have he := ((out_perm F).trans (in_pool.mp h).1.2).length_eq
    rw [List.length_range] at he
    have le := card_filter_le (range ((out F).length+1)) (Cut (out F))
    rw [card_range] at le
    exact Nat.sub_le_iff_le_add.mpr (le.trans (Nat.add_le_add_right he.le 1))
  · intro n
    rw [ss_word n (pool n 1) (fun _ => in_pool)]
    simp [census]


private theorem ev_sum {α : Type} {s : Finset α} {f g : α → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD 2]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD 2] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem ev_sum_zero {α : Type} {s : Finset α} {f : α → ℕ}
    (h : ∀ i ∈ s, f i ≡ 0 [MOD 2]) : ∑ i ∈ s, f i ≡ 0 [MOD 2] := by
  simpa using ev_sum (g := fun _ => 0) h

private theorem ev_lift {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {n k : ℕ} {f g : ℕ → ℕ} (hfg : ∀ u, f u ≡ g u [MOD 2]) :
    T n k f ≡ T n k g [MOD 2] := by
  obtain ⟨S, w, _, he⟩ := h.2.2.2.1 n k
  rw [he, he]
  exact ev_sum fun i _ => hfg (w i)

private theorem ev_lift_zero {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {n k : ℕ} {f : ℕ → ℕ} (hf : ∀ u, f u ≡ 0 [MOD 2]) : T n k f ≡ 0 [MOD 2] := by
  obtain ⟨S, w, _, he⟩ := h.2.2.2.1 n k
  rw [he]
  exact ev_sum_zero fun i _ => hf (w i)

private theorem ev_pairs (k : ℕ) (f : ℕ → ℕ) :
    ∑ b ∈ range (2*k), f b = ∑ i ∈ range k, (f (2*i) + f (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ _ k, add_assoc]

private def ev_rule (n k : ℕ) (g : ℕ → ℕ) : Prop :=
  (n%2 = 0 → g (2*k+1) ≡ g (2*k) [MOD 2]) ∧ (n%2 = 1 → g (2*k) ≡ 0 [MOD 2])

private theorem ev_row (l r k : ℕ) (p : ℕ → ℕ → ℕ)
    (hl : ∀ i y, ev_rule l i (fun x => p x y))
    (hr : ∀ x j, ev_rule r j (p x)) :
    ev_rule (l+r+1) k (fun a => ∑ b ∈ range a, p (b+2) (a-1-b)) := by
  have pair (i : ℕ) (hi : i ∈ range k) : ev_rule (l+r+1) k (fun a =>
      p (2*i+2) (a-1-2*i) + p (2*i+1+2) (a-1-(2*i+1))) := by
    have hik := mem_range.mp hi
    let j := k-i-1
    let x := 2*(i+1)
    let y := 2*j
    unfold ev_rule
    dsimp only
    rw [show 2*i+2 = x by omega, show 2*i+1+2 = x+1 by omega,
      show 2*k+1-1-2*i = 2*(j+1) by omega,
      show 2*k+1-1-(2*i+1) = y+1 by omega,
      show 2*k-1-2*i = y+1 by omega,
      show 2*k-1-(2*i+1) = y by omega]
    constructor
    · intro hpar
      by_cases ho : l%2 = 1
      · exact (((hl (i+1) _).2 ho).trans ((hl (i+1) _).2 ho).symm).add
          ((hr (x+1) j).1 (by omega))
      · have hro : r%2 = 1 := by omega
        exact (((hr x (j+1)).2 hro).add ((hl (i+1) (y+1)).1 (by omega))).trans (by
          rw [zero_add]
          simpa only [add_zero] using
            (Nat.ModEq.refl (p x (y+1))).add ((hr (x+1) j).2 hro).symm)
    · intro hpar
      by_cases ho : l%2 = 1
      · simpa using ((hl (i+1) (y+1)).2 ho).add ((hr (x+1) j).2 (by omega))
      · have he : p x (y+1) ≡ p (x+1) y [MOD 2] :=
          ((hr x j).1 (by omega)).trans ((hl (i+1) y).1 (by omega)).symm
        refine (he.add (Nat.ModEq.refl _)).trans ?_
        rw [← two_mul]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  unfold ev_rule
  dsimp only
  constructor
  · intro hp
    rw [sum_range_succ, ev_pairs, ev_pairs]
    have last : p (2*k+2) (2*k+1-1-2*k) ≡ 0 [MOD 2] := by
      rw [show 2*k+2 = 2*(k+1) by omega, show 2*k+1-1-2*k = 2*0 by omega]
      by_cases ho : l%2 = 1
      · exact (hl (k+1) _).2 ho
      · exact (hr _ 0).2 (by omega)
    have hs := ev_sum (s := range k) (fun i hi => (pair i hi).1 hp)
    simpa using hs.add last
  · intro hp
    rw [ev_pairs]
    exact ev_sum_zero fun i hi => (pair i hi).2 hp

private theorem ev_slots {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T) (n k : ℕ)
    (f : ℕ → ℕ) : (n%2 = 0 → T n (2*k+1) f ≡ T n (2*k) f [MOD 2]) ∧
    (n%2 = 1 → T n (2*k) f ≡ 0 [MOD 2]) := by
  induction n using Nat.strong_induction_on generalizing k f with
  | h n ih =>
    cases n with
    | zero => simp [h.1, Nat.ModEq]
    | succ n =>
      let p := fun l x y => T l x (fun u => T (n-l) y (fun v =>
        if l = 0 then f (v+1) else ∑ r ∈ range (v+1), f (u+r+1)))
      have eq (a : ℕ) : T (n+1) a f =
          ∑ l ∈ range (n+1), ∑ b ∈ range a, p l (b+2) (a-1-b) := by
        cases a with
        | zero => simp [h.2.1]
        | succ a => rw [h.2.2.1, sum_comm]; rfl
      have row (l : ℕ) (hl : l ∈ range (n+1)) :
          ev_rule (n+1) k (fun a => ∑ b ∈ range a, p l (b+2) (a-1-b)) := by
        have hlt := mem_range.mp hl
        rw [show n+1 = l+(n-l)+1 by omega]
        apply ev_row
        · intro i y
          exact ih l hlt i _
        · intro x j
          constructor
          · intro he
            apply ev_lift h
            intro u
            exact (ih (n-l) (by omega) j _).1 he
          · intro ho
            apply ev_lift_zero h
            intro u
            exact (ih (n-l) (by omega) j _).2 ho
      constructor
      · intro he
        rw [eq, eq]
        exact ev_sum fun l hl => (row l hl).1 he
      · intro ho
        rw [eq]
        exact ev_sum_zero fun l hl => (row l hl).2 ho
private lemma census_const (l k c : ℕ) :
    census l k (fun _ => c) = census l k (fun _ => 1) * c := by
  simp [census]

private lemma census_one (n : ℕ) : threeStackCount (n+1) = census n 2 (fun _ => 1) := by
  rw [← census_correct.2.2.2.2,show 1 = 0+1 from rfl,census_succ,sum_range_one]
  rw [sum_range_succ]
  have h : (∑ l ∈ range n, census l (0+2) (fun _ => census (n-l) (0-0) (fun v =>
      if l = 0 then 1 else ∑ _r ∈ range (v+1), 1))) = 0 := by
    refine sum_eq_zero fun l hl => ?_
    obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero (show n-l ≠ 0 by have := mem_range.mp hl; omega)
    simp only [e,Nat.sub_self,census_nil]
    rw [census_const,mul_zero]
  rw [h, zero_add,Nat.sub_self,Nat.sub_self]
  simp [census_zero]

private lemma census_two (n : ℕ) :
    census (n+1) 2 (fun _ => 1) = census n 3 (fun _ => 1) + census n 1 (fun _ => 1) +
      ∑ i ∈ range n, census (i+1) 2 (fun _ => 1) * census (n-(i+1)) 1 (fun v => v+1) := by
  rw [show 2 = 1+1 from rfl,census_succ,sum_range_succ,sum_range_one]
  have right : (∑ l ∈ range (n+1), census l (1+2) (fun _ => census (n-l) (1-1) (fun v =>
      if l = 0 then 1 else ∑ _r ∈ range (v+1), 1))) = census n 3 (fun _ => 1) := by
    rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
    · simp [census_zero]
    intro i hi hn
    obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by have := mem_range.mp hi; omega)
    simp only [e,Nat.sub_self,census_nil]
    rw [census_const,mul_zero]
  rw [right,sum_range_succ']
  simp only [census_zero, ↓reduceIte, Nat.sub_zero, Nat.succ_ne_zero, sum_const, card_range,
    smul_eq_mul,mul_one]
  rw [add_comm,add_assoc,add_comm _ (census n 1 _)]
  congr 2
  exact sum_congr rfl fun i _ => census_const _ _ _

/-- Even inputs cancel even with an arbitrary test on the number of components. -/
theorem even_input (m : ℕ) (hm : 0 < m) : threeStackCount (2*m) % 2 = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [show 2*n.succ = (2*n+1)+1 by omega,census_one]
  exact (ev_slots census_correct (2*n+1) 1 (fun _ => 1)).2 (by omega)

private lemma odd_split (m : ℕ) (hm : 0 < m) :
    threeStackCount (2*m+1) ≡ census (2*m-1) 3 (fun _ => 1) +
      (census (2*m-1) 1 (fun _ => 1) + ∑ i ∈ Ico 1 m,
        census (2*i) 2 (fun _ => 1) * census (2*(m-i)-1) 1 (fun v => v+1)) [MOD 2] := by
  rw [census_one, show census (2*m) 2 (fun _ => 1) = census (2*m-1+1) 2 (fun _ => 1) by
      rw [Nat.sub_add_cancel (by omega)], census_two, add_assoc]
  refine Nat.ModEq.add Nat.ModEq.rfl (Nat.ModEq.add Nat.ModEq.rfl ?_)
  let f := fun l => census (l+1) 2 (fun _ => 1) * census (2*m-1-(l+1)) 1 (fun v => v+1)
  let E := (range (2*m-1)).filter (fun l => l%2 = 1)
  have half : (∑ l ∈ range (2*m-1), f l) ≡ ∑ l ∈ E, f l [MOD 2] := by
    unfold E
    rw [sum_filter]
    apply Nat.ModEq.sum
    intro l hl
    split
    · exact Nat.ModEq.rfl
    · have e := (ev_slots census_correct (l+1) 1 (fun _ => 1)).2 (by omega)
      exact (e.mul (Nat.ModEq.refl _)).trans (by simp [Nat.ModEq])
  suffices (∑ i ∈ Ico 1 m, census (2*i) 2 (fun _ => 1) * census (2*(m-i)-1) 1 (fun v => v+1)) =
      ∑ l ∈ E, f l by rw [this]; exact half
  refine sum_bij (fun i _ => 2*i-1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [E,mem_filter,mem_range]
    rw [mem_Ico] at hi
    omega
  · intro i hi j hj h
    simp only [mem_Ico] at hi hj
    omega
  · intro l hl
    simp only [E,mem_filter,mem_range] at hl
    refine ⟨l/2+1,mem_Ico.mpr (by omega),by omega⟩
  · intro i hi
    rw [mem_Ico] at hi
    dsimp only [f]
    rw [show 2*i-1+1 = 2*i by omega,show 2*m-1-2*i = 2*(m-i)-1 by omega]


private def digitsGood (m : ℕ) : ℕ := if m &&& (2 * m) = 0 then 1 else 0

private def digitsOdd (m : ℕ) : ℕ := if m % 2 = 1 then digitsGood m else 0

private def digitsCount : ℕ → ℕ
  | 0 => 0
  | m + 1 => digitsCount m + digitsOdd m

private theorem fib_compute (n : ℕ) : oddFibbinaryCount n = digitsCount (n + 1) := by
  have h (m : ℕ) : ∑ i ∈ range m, digitsOdd i = digitsCount m := by
    induction m with
    | zero => simp [digitsCount]
    | succ m ih => rw [sum_range_succ, ih, digitsCount]
  have hi : Icc 0 n = range (n + 1) := by ext i; simp
  rw [oddFibbinaryCount, hi, card_filter, ← h]
  refine sum_congr rfl fun i _ => ?_
  simp only [Nat.odd_iff, Nat.land_eq, digitsOdd, digitsGood, ite_and]

-- Removing the last bit preserves validity for even numbers. Appending a one
-- works precisely for valid numbers whose last bit is zero.
private theorem digits_pair (m : ℕ) :
    digitsGood (2 * m) = digitsGood m ∧ digitsOdd (2 * m) = 0 ∧
    digitsGood (2 * m + 1) = digitsOdd (2 * m + 1) ∧
    digitsOdd (2 * m + 1) + digitsOdd m = digitsGood m := by
  rw [← Nat.bit_true_apply, ← Nat.bit_false_apply]
  obtain ⟨b, j, rfl⟩ : ∃ b j, m = Nat.bit b j := ⟨_, _, (Nat.bit_bodd_div2 m).symm⟩
  cases b <;>
    simp only [digitsOdd, digitsGood, ← Nat.bit_false_apply, Nat.land_bit,
      Nat.bit_mod_two, Nat.bit_eq_zero_iff] <;> simp

private theorem digits_double (m : ℕ) :
    digitsCount (2 * m) + digitsCount m = ∑ i ∈ range m, digitsGood i ∧
    ∑ i ∈ range (2 * m), digitsGood i = digitsCount (2 * m) + ∑ i ∈ range m, digitsGood i := by
  induction m with
  | zero => simp [digitsCount]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [digitsCount, sum_range_succ]
    have hp := digits_pair m
    omega

private theorem digits_fib (k : ℕ) :
    digitsCount (2 ^ k) = Nat.fib k ∧ ∑ i ∈ range (2 ^ k), digitsGood i = Nat.fib (k + 2) := by
  induction k with
  | zero => rw [pow_zero, sum_range_one]; decide +kernel
  | succ k ih =>
    rw [pow_succ', Nat.fib_add_two (n := k + 1), show k + 1 + 1 = k + 2 from rfl]
    have hd := digits_double (2 ^ k)
    have hf := Nat.fib_add_two (n := k)
    omega

private theorem fib_endpoint (k : ℕ) : oddFibbinaryCount (2 ^ k - 1) = Nat.fib k := by
  rw [fib_compute, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < 2 ^ k))]
  exact (digits_fib k).1

private theorem fib_step {n k : ℕ} (hn : n < 2 ^ k) : oddFibbinaryCount n ≤ Nat.fib k := by
  rw [← fib_endpoint k, oddFibbinaryCount, oddFibbinaryCount]
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl (by omega)))

private theorem census_cap {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {n k : ℕ} {f : ℕ → ℕ} (m : ℕ) (hf : ∀ u ≤ n, f u ≤ m) :
    T n k f ≤ T n k (fun _ => 1) * m := by
  obtain ⟨S, w, hw, he⟩ := h.2.2.2.1 n k
  rw [he, he]
  simpa using (Finset.sum_le_sum (s := S) (fun i hi => hf (w i) (hw i hi)))

private theorem census_sum_cap {n m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i ≤ m) :
    ∑ i ∈ range n, f i ≤ n * m := by
  simpa using (Finset.sum_le_sum (s := range n) (fun i hi => hf i (mem_range.mp hi)))

private theorem census_bound {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    (N n k : ℕ) (hn : n+k ≤ N) : T n k (fun _ => 1) ≤ ((N+2)^3)^n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => simp [h.1]
    | succ n =>
      cases k with
      | zero => rw [h.2.1]; exact Nat.zero_le _
      | succ k =>
        rw [h.2.2.1]
        let A := (N+2)^3
        calc
          _ ≤ (k+1) * ((n+1) * (A^n * (N+2))) := by
            apply census_sum_cap
            intro b hb
            apply census_sum_cap
            intro l hl
            refine (census_cap h (A^(n-l) * (N+2)) ?_).trans ?_
            · intro u _
              refine (census_cap h (N+2) ?_).trans
                (Nat.mul_le_mul_right _ (ih (n-l) (by omega) (k-b) (by omega)))
              intro v hv
              split
              · omega
              · simp only [sum_const, card_range, smul_eq_mul, mul_one]
                omega
            · refine (Nat.mul_le_mul_right _ (ih l hl (b+2) (by omega))).trans ?_
              change A^l * (A^(n-l) * (N+2)) ≤ A^n * (N+2)
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : l ≤ n)]
          _ ≤ (N+2) * ((N+2) * (A^n * (N+2))) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
          _ = ((N+2)^3)^n.succ := by rw [pow_succ]; unfold A; ring

private theorem census_mod {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {N n k B : ℕ} (hn : n+k ≤ N) (hb : ((N+2)^3)^N < B-1) :
    T n k (fun u => B^u) % (B-1) = T n k (fun _ => 1) := by
  have hB : Nat.ModEq (B-1) B 1 := by
    change B % (B-1) = 1 % (B-1)
    calc
      _ = (1 + (B-1)) % (B-1) := by rw [show 1 + (B-1) = B by omega]
      _ = _ := Nat.add_mod_right ..
  have hT : Nat.ModEq (B-1) (T n k (fun u => B^u)) (T n k (fun _ => 1)) := by
    obtain ⟨S, w, hw, he⟩ := h.2.2.2.1 n k
    rw [he, he]
    clear he hw
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      have hi : Nat.ModEq (B-1) (B ^ w a) 1 := by simpa using hB.pow (w a)
      exact hi.add ih
  have hlt : T n k (fun _ => 1) < B-1 :=
    lt_of_le_of_lt ((census_bound h N n k hn).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))) hb
  exact Eq.trans hT (Nat.mod_eq_of_lt hlt)
private def pktB (N : ℕ) : ℕ := (N+1) * ((N+2)^3)^N + 2

private def pktSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pktSum f i + f i

private def pktGet (P : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 0
  | i+1, j+1 => P (i+1) (j+1)

private def pktAux (N l p : ℕ) : ℕ := if l = 0 then p else p + p / (pktB N-1)

private def pktNext (N : ℕ) (P : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pktSum (fun b => pktSum (fun l =>
      pktGet P l (b+2) * pktAux N l (pktGet P (n-l) (k-b))) (n+1)) (k+1) * pktB N

private def pktRows (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0 => fun _ _ => 1
  | n+1 => fun i k => if i = n+1 then pktNext N (pktRows N n) n k else pktRows N n i k

private def packedAt (N n k : ℕ) := pktRows N n n k % (pktB N-1)

private def geomAt (N n k : ℕ) :=
  let p := pktRows N n n k
  (p + p / (pktB N-1)) % (pktB N-1)

private def pktW (N u : ℕ) := pktB N ^ u

private theorem pktBase_bound (N : ℕ) : ((N+2)^3)^N < pktB N-1 := by
  have hm := Nat.mul_le_mul_right (((N+2)^3)^N) (show 1 ≤ N+1 by omega)
  rw [one_mul] at hm
  unfold pktB
  omega

private theorem pktGeom (b : ℕ) (hb : 1 ≤ b) (i : ℕ) :
    (b-1) * (∑ r ∈ range (i+1), b^r) + 1 = b * b^i := by
  have hs : b-1+1 = b := Nat.sub_add_cancel hb
  induction i with
  | zero => simp [hs]
  | succ i ih =>
    rw [sum_range_succ, mul_add, add_right_comm, ih, ← pow_succ', add_comm,
        ← Nat.succ_mul, Nat.succ_eq_add_one, hs]

private theorem pktPrefix {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {N n k : ℕ} (hn : n+k ≤ N) :
    T n k (fun v => ∑ r ∈ range (v+1), pktW N r) =
      T n k (pktW N) + T n k (pktW N) / (pktB N-1) := by
  have hb : 1 < pktB N := by unfold pktB; omega
  have eq : (pktB N-1) * T n k (fun v => ∑ r ∈ range (v+1), pktW N r) + T n k (fun _ => 1) =
      pktB N * T n k (pktW N) := by
    obtain ⟨S, w, _, he⟩ := h.2.2.2.1 n k
    rw [he, he, he, mul_sum, ← sum_add_distrib, mul_sum S _ (pktB N)]
    exact sum_congr rfl fun F _ => pktGeom (pktB N) hb.le (w F)
  have hm : T n k (pktW N) % (pktB N-1) = T n k (fun _ => 1) :=
    census_mod h hn (pktBase_bound N)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < pktB N-1 by omega)
  apply Nat.add_right_cancel (m := T n k (fun _ => 1))
  rw [eq, mul_add, add_assoc, ← hm, Nat.div_add_mod, ← Nat.succ_mul,
      show (pktB N-1).succ = pktB N by omega]

private theorem pktProduct {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {N : ℕ} (l a r c : ℕ) (hr : r+c ≤ N) :
    T l a (fun u => T r c (fun v =>
      if l = 0 then pktW N (v+1) else ∑ i ∈ range (v+1), pktW N (u+i+1))) =
    T l a (pktW N) * pktAux N l (T r c (pktW N)) * pktB N := by
  obtain ⟨R, w, _, he⟩ := h.2.2.2.1 r c
  by_cases hl : l = 0
  · subst l
    simp only [h.1, pktAux, if_true, he, pktW, pow_zero, one_mul, sum_mul, pow_succ]
  · obtain ⟨L, z, _, hf⟩ := h.2.2.2.1 l a
    have hp (u : ℕ) : T r c (fun v => ∑ i ∈ range (v+1), pktW N (u+i+1)) =
        pktW N u * T r c (fun v => ∑ i ∈ range (v+1), pktW N i) * pktB N := by
      simp only [he, pktW, mul_sum, sum_mul, pow_succ, pow_add]
    simp only [hf, pktAux, if_neg hl, hp, pktPrefix h hr, sum_mul]

private theorem pktSum_eq (f : ℕ → ℕ) (n : ℕ) : pktSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [pktSum]
  | succ n ih => rw [pktSum, ih, sum_range_succ]

private theorem pktRows_eq {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {N : ℕ} (d i j : ℕ) (hi : i ≤ d) (hij : i+j ≤ N) :
    pktRows N d i j = T i j (pktW N) := by
  induction d generalizing i j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [pktRows, h.1]
    exact (pow_zero (pktB N)).symm
  | succ d ih =>
    simp only [pktRows]
    by_cases e : i = d+1
    · rw [if_pos e]
      subst i
      cases j with
      | zero => rw [pktNext, h.2.1]
      | succ k =>
        have hget (a c : ℕ) (ha : a ≤ d) (hac : a+c ≤ N) :
            pktGet (pktRows N d) a c = T a c (pktW N) := by
          cases a with
          | zero => rw [pktGet, h.1]; exact (pow_zero (pktB N)).symm
          | succ a =>
            cases c with
            | zero => rw [pktGet, h.2.1]
            | succ c => rw [pktGet]; exact ih _ _ ha hac
        rw [pktNext, pktSum_eq, h.2.2.1, sum_mul]
        refine sum_congr rfl fun b hb => ?_
        rw [pktSum_eq, sum_mul]
        refine sum_congr rfl fun l hl => ?_
        rw [mem_range] at hb hl
        rw [hget l (b+2) (by omega) (by omega), hget (d-l) (k-b) (by omega) (by omega),
            pktProduct h (N := N) l (b+2) (d-l) (k-b) (by omega)]
    · rw [if_neg e]
      exact ih i j (by omega) hij

private theorem packedAt_correct {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {N n k : ℕ} (hn : n+k ≤ N) : T n k (fun _ => 1) = packedAt N n k := by
  rw [packedAt, pktRows_eq h _ _ _ le_rfl hn]
  exact (census_mod h hn (pktBase_bound N)).symm

private theorem pktSum_mod {α : Type} {m : ℕ} (S : Finset α) (f g : α → ℕ)
    (he : ∀ i, Nat.ModEq m (f i) (g i)) : Nat.ModEq m (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (he i).add ih

private theorem geomAt_correct {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {N n k : ℕ} (hn : n+k ≤ N) : T n k (fun v => v+1) = geomAt N n k := by
  have hB : Nat.ModEq (pktB N-1) (pktB N) 1 := by
    change pktB N % (pktB N-1) = 1 % (pktB N-1)
    calc
      _ = (1 + (pktB N-1)) % (pktB N-1) := by
        rw [show 1 + (pktB N-1) = pktB N by unfold pktB; omega]
      _ = _ := Nat.add_mod_right ..
  have hp (v : ℕ) : Nat.ModEq (pktB N-1) (∑ i ∈ range (v+1), pktW N i) (v+1) := by
    have hw (i : ℕ) : Nat.ModEq (pktB N-1) (pktW N i) 1 := by
      simpa only [pktW, one_pow] using hB.pow i
    simpa using pktSum_mod (range (v+1)) (pktW N) (fun _ => 1) hw
  obtain ⟨S, w, hw, he⟩ := h.2.2.2.1 n k
  have hm : Nat.ModEq (pktB N-1) (T n k (fun v => ∑ i ∈ range (v+1), pktW N i))
      (T n k (fun v => v+1)) := by
    rw [he, he]
    exact pktSum_mod S _ _ (fun F => hp (w F))
  have hlt : T n k (fun v => v+1) < pktB N-1 := by
    calc
      _ ≤ (N+1) * T n k (fun _ => 1) := by
        rw [he, he, mul_sum]
        refine sum_le_sum fun F hF => ?_
        rw [mul_one]
        have := hw F hF
        omega
      _ ≤ (N+1) * ((N+2)^3)^N :=
        Nat.mul_le_mul_left _ ((census_bound h N n k hn).trans
          (Nat.pow_le_pow_right (by positivity) (by omega)))
      _ < pktB N-1 := by unfold pktB; omega
  simp only [geomAt, pktRows_eq h _ _ _ le_rfl hn, ← pktPrefix h hn]
  exact (Eq.trans hm (Nat.mod_eq_of_lt hlt)).symm

private def packed (n : ℕ) := packedAt 41 n 1

private theorem packed_correct {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {n : ℕ} (hn : n ≤ 40) : threeStackCount n = packed n := by
  rw [← h.2.2.2.2]
  exact packedAt_correct h (N := 41) (by omega)

private def packedValues : List ℕ :=
  [1, 1, 2, 6, 24, 114, 606, 3494, 21426, 137901, 922862, 6377818, 45281958, 328969075,
   2437728712, 18378435667, 140675908516, 1091364628837, 8569030580864, 68010267723813,
   545061073269660, 4407108705811905, 35922134951424486, 294968178121716449,
   2438561301243269070, 20286580039173687748, 169745224383116239636, 1427969006150574467196,
   12072864967945195325556, 102547829911500040935364, 874854094155362852856704,
   7494086291551133851403175, 64441768130981623997465200, 556138940959982312962938993,
   4815885652400527428793922852, 41837284187439426142791679418, 364560358510006515226852156168,
   3185842010317037244910346560340, 27916659567024741332174807524912,
   245260454946048212103600669326497, 2160037477328731462934918331891692]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem packed_table : (List.range 41).map packed = packedValues := by decide +kernel

private theorem packedValues_correct {T : ℕ → ℕ → (ℕ → ℕ) → ℕ} (h : Census T)
    {n : ℕ} (hn : n ≤ 40) : threeStackCount n = packedValues[n]?.getD 0 := by
  rw [packed_correct h hn, ← packed_table, List.getElem?_map,
      List.getElem?_range (show n < 41 by omega)]
  rfl
private def parityPrefix (n : ℕ) := pktSum (fun j => packedValues[j+1]?.getD 0 % 2) n

private lemma initial_eq (n : ℕ) (h : n ≤ 40) : paritySum n = parityPrefix n := by
  rw [paritySum, parityPrefix, pktSum_eq]
  symm
  apply sum_bij (fun j _ => j+1)
  · intro j hj
    rw [mem_range] at hj
    exact mem_Icc.mpr (by omega)
  · intro _ _ _ _ h; omega
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
  · intro j hj
    rw [mem_range] at hj
    rw [packedValues_correct census_correct (by omega : j+1 ≤ 40)]

private theorem initial (n : ℕ) (hn : n ≤ 40) :
    (13 ≤ n → oddFibbinaryCount n ≤ paritySum n) ∧
    (15 ≤ n → oddFibbinaryCount n < paritySum n) := by
  rw [initial_eq n hn,fib_compute]
  have h : ∀ j : Fin 41, (13 ≤ j.val → digitsCount (j.val+1) ≤ parityPrefix j.val) ∧
      (15 ≤ j.val → digitsCount (j.val+1) < parityPrefix j.val) := by decide +kernel
  exact h ⟨n,by omega⟩

private lemma start32 : paritySum 32 = 9 := by
  rw [initial_eq 32 (by decide)]
  decide +kernel

-- Evaluate both contributions separately. The three-slot term comes from
-- the last possible maximum slot. All other terms form a convolution.
private def lastBit (m : ℕ) := packedAt (2*m+3) (2*m-1) 3 % 2

private def otherBit (m : ℕ) := (packedAt (2*m+3) (2*m-1) 1 +
  ∑ i ∈ Ico 1 m, packedAt (2*m+3) (2*i) 2 * geomAt (2*m+3) (2*(m-i)-1) 1) % 2

private def marginals (L : ℕ) := ∑ i ∈ Ico L (2*L), (lastBit i + otherBit i)
private def overlaps (L : ℕ) := ∑ i ∈ Ico L (2*L), lastBit i * otherBit i

private lemma bit_balance (m : ℕ) (hm : 0 < m) :
    threeStackCount (2*m+1) % 2 + 2 * (lastBit m * otherBit m) = lastBit m + otherBit m := by
  have s := odd_split m hm
  rw [packedAt_correct census_correct (by omega : 2*m-1+3 ≤ 2*m+3),
    packedAt_correct census_correct (by omega : 2*m-1+1 ≤ 2*m+3)] at s
  have z : (∑ i ∈ Ico 1 m, census (2*i) 2 (fun _ => 1) * census (2*(m-i)-1) 1 (fun v => v+1)) =
      ∑ i ∈ Ico 1 m, packedAt (2*m+3) (2*i) 2 * geomAt (2*m+3) (2*(m-i)-1) 1 := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    rw [packedAt_correct census_correct (by omega : 2*i+2 ≤ 2*m+3),
      geomAt_correct census_correct (by omega : 2*(m-i)-1+1 ≤ 2*m+3)]
  rw [z] at s
  have e : threeStackCount (2*m+1) % 2 = (lastBit m + otherBit m) % 2 := by
    unfold lastBit otherBit
    exact s.trans (Nat.ModEq.add (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm)
  rw [e]
  have a : lastBit m < 2 := Nat.mod_lt _ (by decide)
  have b : otherBit m < 2 := Nat.mod_lt _ (by decide)
  interval_cases lastBit m <;> interval_cases otherBit m <;> decide

private lemma parity_mono : Monotone paritySum := by
  intro m n h
  exact sum_le_sum_of_subset (Icc_subset_Icc le_rfl h)

private lemma parity_le (n : ℕ) : paritySum n ≤ n := by
  calc
    _ ≤ ∑ _i ∈ Icc 1 n, (1 : ℕ) := sum_le_sum fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    _ = _ := by simp

/-- An exact identity for a dyadic block, with the two margins counted
separately and their intersection counted twice. -/
theorem block_balance (L : ℕ) (h : 0 < L) :
    paritySum (4*L) + 2 * overlaps L = paritySum (2*L) + marginals L := by
  let f := fun i => threeStackCount i % 2
  let S := Ico L (2*L)
  have odds : ∑ i ∈ S, f (2*i+1) = ∑ i ∈ Icc (2*L+1) (4*L), f i := by
    rw [← sum_image (f := f) (g := fun i => 2*i+1) (by intro i _ j _ he; dsimp at he; omega)]
    apply sum_subset
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      simp only [S,mem_Ico] at hj
      exact mem_Icc.mpr (by omega)
    intro i hi hni
    rw [mem_Icc] at hi
    have ev : i = 2*(i/2) := by
      by_contra e
      exact hni (mem_image.mpr ⟨i/2,mem_Ico.mpr (by omega),by omega⟩)
    unfold f
    rw [ev]
    exact even_input _ (by omega)
  have blocks : paritySum (2*L) + ∑ i ∈ S, f (2*i+1) = paritySum (4*L) := by
    rw [odds]
    refine (sum_union ?_).symm.trans ?_
    · rw [disjoint_left]
      intro i a b
      simp only [mem_Icc] at a b
      omega
    · rw [show Icc 1 (2*L) ∪ Icc (2*L+1) (4*L) = Icc 1 (4*L) by ext i; simp; omega]
      rfl
  rw [← blocks,add_assoc,overlaps,marginals,mul_sum,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i hi => bit_balance i (h.trans_le (mem_Ico.mp hi).1)

private theorem fib_comparison (k : ℕ) (hk : 5 ≤ k) : 8 * Nat.fib (k+1) ≤ 2^k + 40 := by
  rcases hk.eq_or_lt with rfl|h
  · decide
  suffices 8 * Nat.fib (k+1) ≤ 2^k + 40 ∧ 8 * Nat.fib (k+2) ≤ 2^(k+1) + 40 from this.1
  clear hk
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    have b : (2:ℕ)^6 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    norm_num at b
    refine ⟨ih.2,?_⟩
    rw [Nat.fib_add_two (n := k+1), show k+1+1 = k+2 from rfl, pow_succ, pow_succ]
    rw [pow_succ] at ih
    omega

private def BlockGain : Prop := ∀ d : ℕ, 4 ≤ d →
  4 * paritySum (2 * 2^d) + 2^d ≤ 4 * paritySum (4 * 2^d)

private lemma at_power (gain : BlockGain) (k : ℕ) (h : 5 ≤ k) :
    2^k + 40 ≤ 8 * paritySum (2^k) := by
  induction k, h using Nat.le_induction with
  | base => rw [show (2:ℕ)^5 = 32 by decide, start32]
  | succ k h ih =>
    have a := gain (k-1) (by omega)
    have b : 2 * 2^(k-1) = (2:ℕ)^k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [b, show 4 * 2^(k-1) = 2^(k+1) by rw [pow_succ',← b]; ring] at a
    rw [pow_succ'] at a ⊢
    omega

private lemma between_powers (gain : BlockGain) (n : ℕ) (hn : 32 ≤ n) :
    n ≤ 16 * paritySum n ∧ oddFibbinaryCount n ≤ paritySum n := by
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^5 ≤ n from hn)
  have low := parity_mono (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have b : oddFibbinaryCount n ≤ Nat.fib (Nat.log 2 n + 1) := fib_step high
  have c := fib_comparison _ h
  have a := at_power gain _ h
  rw [pow_succ'] at high
  omega

open Filter in
private theorem exponent_one (gain : BlockGain) :
    Tendsto (fun n : ℕ => Real.log (paritySum n : ℝ) / Real.log (n : ℝ)) atTop (nhds 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub (hlog.const_div_atTop (Real.log 16))
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 32] with n hn
    have h := (between_powers gain n hn).1
    have hn' : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hp : 0 < (paritySum n : ℝ) := by exact_mod_cast (by omega : 0 < paritySum n)
    have l := Real.log_le_log (by linarith : 0 < (n:ℝ)) (by exact_mod_cast h : (n:ℝ) ≤ 16 * paritySum n)
    rw [Real.log_mul (by norm_num) hp.ne'] at l
    have pos := Real.log_pos hn'
    rw [← div_self pos.ne', ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  · filter_upwards [eventually_ge_atTop 32] with n hn
    have h := (between_powers gain n hn).1
    have p : 0 < (paritySum n : ℝ) := by exact_mod_cast (by omega : 0 < paritySum n)
    have q : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact (div_le_one (Real.log_pos q)).2 (Real.log_le_log p (by exact_mod_cast parity_le n))

/-- The sum of the two separate bit counts on a block of length L is at least 7L/8. -/
def H1 : Prop := ∀ d : ℕ, 4 ≤ d → 7 * 2^d ≤ 8 * marginals (2^d)

/-- At most 5L/16 of the positions have both bits set. -/
def H2 : Prop := ∀ d : ℕ, 4 ≤ d → 16 * overlaps (2^d) ≤ 5 * 2^d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324918.main := by
  intro h1 h2
  have gain : BlockGain := by
    intro d hd
    have a := h1 d hd
    have b := h2 d hd
    have c := block_balance (2^d) (by positivity)
    omega
  refine ⟨⟨1,one_pos,exponent_one gain⟩,?_⟩
  intro n hn
  by_cases h : n ≤ 40
  · exact (initial n h).1 hn
  exact (between_powers gain n (by omega)).2

end OMA.R_oeis_a324918_R1
