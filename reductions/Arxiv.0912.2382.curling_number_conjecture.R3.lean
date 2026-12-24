import FormalConjectures.Arxiv.«0912.2382».CurlingNumberConjecture
import Mathlib
-- Credit: @Qwert-ly

/-
The curling number conjecture via two recurrent markers

Assume that all outputs avoid one. A restart on a suffix gives either
a binary orbit or a cropped orbit with a recurrent maximum above three.
In either case the recurrent tail has two disjoint hard markers ending
in two. Here hard means that every square at a marker endpoint has
period at least the marker length. Maximize their combined length, then
take the longest recurrent rows between them in the two directions.

H1 treats an isolated marker. H2 treats repetition in both rows.
The coordinate descriptions at the end specify exactly which integer
sequences and endpoints the two questions concern.
-/

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3

namespace Restart
open Arxiv.«0912.2382»

-- Source: @para1lel, PR #222059, committed proof
-- proofs/Arxiv.0912.2382.curling_number_conjecture.R1.H2.R2.H1.lean
private theorem crop (P T : List ℤ) (c : ℤ) (hlen : P.length + 1 ≤ T.length)
    (hc : c ∉ T) : k (P ++ [c] ++ T) = k T := by
  set L := P ++ [c] ++ T with hL
  have hT : T ≠ [] := by
    intro h
    simp [h] at hlen
  have htail : T <:+ L := List.suffix_append _ _
  apply le_antisymm
  · by_cases htwo : 2 ≤ k L
    · obtain ⟨X, Y, hY, hrep⟩ := k_attained (htail.ne_nil hT)
      let R := (List.replicate (k L) Y).flatten
      have hR : R <:+ L := ⟨X, hrep.symm⟩
      have htotal : L.length = P.length + 1 + T.length := by
        rw [hL, List.length_append, List.length_append, List.length_singleton]
      have hlength := congrArg List.length hrep
      simp only [List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate_nat] at hlength
      have hsize : Y.length ≤ T.length := by
        have hcopies := Nat.mul_le_mul_right Y.length htwo
        omega
      have hlast : Y <:+ R := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show k L ≠ 0 by omega)
        dsimp [R]
        rw [hr, List.replicate_succ', List.flatten_append, List.flatten_singleton]
        exact List.suffix_append _ _
      have hyT : Y <:+ T := List.suffix_of_suffix_length_le (hlast.trans hR) htail hsize
      have hRc : c ∉ R := by
        intro h
        obtain ⟨Z, hZ, hcZ⟩ := List.mem_flatten.mp h
        have hZY := (List.mem_replicate.mp hZ).2
        exact hc (hyT.subset (hZY ▸ hcZ))
      have hRT : R <:+ T := by
        apply List.suffix_of_suffix_length_le hR htail
        by_contra! hlarge
        have hcut : c :: T <:+ L := by
          rw [hL, List.append_assoc]
          exact List.suffix_append P (c :: T)
        have hcutR : c :: T <:+ R :=
          List.suffix_of_suffix_length_le hcut hR (by simpa using hlarge)
        exact hRc (hcutR.subset (by simp))
      obtain ⟨W, hW⟩ := hRT
      exact le_csSup (bddAbove_exponents T) ⟨W, Y, hY, hW.symm⟩
    · have hone := one_le_k hT
      omega
  · obtain ⟨X, Y, hY, hrep⟩ := k_attained hT
    have hrepT : (List.replicate (k T) Y).flatten <:+ T := ⟨X, hrep.symm⟩
    obtain ⟨W, hW⟩ := hrepT.trans htail
    exact le_csSup (bddAbove_exponents L) ⟨W, Y, hY, hW.symm⟩
private theorem shift (L : List ℤ) (j m : ℕ) : S (S L j) m = S L (j + m) := by
  induction m with
  | zero => simp [S]
  | succ m ih => simp [S, ih]
private theorem split_last_bad (W : List ℤ)
    (hW : ¬ ∀ x ∈ W, x = 2 ∨ x = 3) :
    ∃ P T c, W = P ++ [c] ++ T ∧ (c ≠ 2 ∧ c ≠ 3) ∧
      (∀ x ∈ T, x = 2 ∨ x = 3) := by
  induction W using List.reverseRecOn with
  | nil => simp at hW
  | append_singleton W a ih =>
    by_cases ha : a = 2 ∨ a = 3
    · have hW' : ¬ ∀ x ∈ W, x = 2 ∨ x = 3 := by
        intro hw
        apply hW
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hw x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
      obtain ⟨P, T, c, he, hc, ht⟩ := ih hW'
      refine ⟨P, T ++ [a], c, ?_, hc, ?_⟩
      · rw [he, List.append_assoc]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ht x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
    · exact ⟨W, [], a, by simp, by simpa using ha, by simp⟩
private theorem binary_restart (L : List ℤ) (hL : L ≠ []) (N : ℕ)
    (hb : ∀ n ≥ N, (k (S L n) : ℤ) = 2 ∨ (k (S L n) : ℤ) = 3) :
    ∃ j T, T ≠ [] ∧ (∀ x ∈ T, x = 2 ∨ x = 3) ∧
      ∀ m, k (S T m) = k (S L (j + m)) := by
  by_cases hgood : ∀ x ∈ S L N, x = 2 ∨ x = 3
  · exact ⟨N, S L N, S_ne_nil hL N, hgood,
      fun m => congrArg k (shift L N m)⟩
  obtain ⟨P, Q, c, he, hc, hQ⟩ := split_last_bad (S L N) hgood
  have grow (n : ℕ) : ∃ T, S L (N + n) = P ++ [c] ++ T ∧ n ≤ T.length ∧
      (∀ x ∈ T, x = 2 ∨ x = 3) := by
    induction n with
    | zero => exact ⟨Q, he, Nat.zero_le _, hQ⟩
    | succ n ih =>
      obtain ⟨T, ht, hn, hT⟩ := ih
      refine ⟨T ++ [(k (S L (N + n)) : ℤ)], ?_, ?_, ?_⟩
      · calc
          S L (N + (n + 1)) = S L (N + n) ++ [Int.ofNat (k (S L (N + n)))] := by
            rw [show N + (n + 1) = N + n + 1 by omega, Arxiv.«0912.2382».S.eq_def]
          _ = P ++ [c] ++ (T ++ [Int.ofNat (k (S L (N + n)))]) := by rw [ht, List.append_assoc]
          _ = P ++ [c] ++ (T ++ [(k (S L (N + n)) : ℤ)]) := by rfl
      · simpa using Nat.succ_le_succ hn
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hT x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hb (N + n) (by omega)
  obtain ⟨T, ht, hlen, hT⟩ := grow (P.length + 1)
  let j := N + (P.length + 1)
  have inv (m : ℕ) : S L (j + m) = P ++ [c] ++ S T m ∧
      (∀ x ∈ S T m, x = 2 ∨ x = 3) := by
    induction m with
    | zero => exact ⟨ht, hT⟩
    | succ m ih =>
      have hnot : c ∉ S T m := by
        intro hm
        exact (ih.2 c hm).elim hc.1 hc.2
      have same : k (S L (j + m)) = k (S T m) := by
        rw [ih.1]
        exact crop P (S T m) c (by rw [S_length]; omega) hnot
      constructor
      · calc
          S L (j + (m + 1)) = S L (j + m) ++ [Int.ofNat (k (S L (j + m)))] := by
            rw [show j + (m + 1) = j + m + 1 by omega, Arxiv.«0912.2382».S.eq_def]
          _ = P ++ [c] ++ (S T m ++ [Int.ofNat (k (S T m))]) := by
            rw [same, ih.1, List.append_assoc]
          _ = P ++ [c] ++ S T (m + 1) := by simp [S]
      · have hg := hb (j + m) (by dsimp [j]; omega)
        rw [same] at hg
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih.2 x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hg
  refine ⟨j, T, ?_, hT, ?_⟩
  · intro hz
    simp [hz] at hlen
  · intro m
    rw [(inv m).1]
    exact (crop P (S T m) c (by rw [S_length]; omega) (by
      intro hm
      exact ((inv m).2 c hm).elim hc.1 hc.2)).symm
private def Binary : Prop :=
  ∀ L : List ℤ, L ≠ [] → (∀ x ∈ L, x = 2 ∨ x = 3) → ∃ m, k (S L m) = 1
private def TailBound : Prop :=
  ∀ L : List ℤ, L ≠ [] → (∀ m, k (S L m) ≠ 1) →
    ∃ N : ℕ, ∀ m ≥ N, k (S L m) ≤ 3

theorem fromTail : Binary → TailBound →
    ∀ L : List ℤ, L ≠ [] → ∃ m, k (S L m) = 1 := by
  intro binary upper L hL
  by_contra! never
  obtain ⟨N, hN⟩ := upper L hL never
  have hb (n : ℕ) (hn : N ≤ n) :
      (k (S L n) : ℤ) = 2 ∨ (k (S L n) : ℤ) = 3 := by
    have hlow := one_le_k (S_ne_nil hL n)
    have hhigh := hN n hn
    have hne := never n
    omega
  obtain ⟨j, T, ht, hT, same⟩ := binary_restart L hL N hb
  obtain ⟨m, hm⟩ := binary T ht hT
  exact never (j + m) ((same m).symm.trans hm)
end Restart

section

/- Periods, repeated suffixes and minimal witnesses -/

private abbrev Line := ℤ → ℤ
private def Pat (x : Line) (a b p : ℤ) : Prop :=
  ∀ i, a ≤ i → i+p < b → x i = x (i+p)
private def Cyc (x : Line) (p : ℤ) : Prop :=
  ∀ i, x i = x (i+p)
private def MinCyc (x : Line) (p : ℤ) : Prop :=
  0 < p ∧ Cyc x p ∧ ∀ e, 0 < e → e < p → ¬ Cyc x e
private def Same (x y : Line) (a b : ℤ) : Prop :=
  ∀ i, a ≤ i → i < b → x i = y i
private def SqAt (x : Line) (t p : ℤ) : Prop := 0 < p ∧ Pat x (t-2*p) t p
private def CuAt (x : Line) (t p : ℤ) : Prop := 0 < p ∧ Pat x (t-3*p) t p
variable {x y z : Line} {p q a b c d t : ℤ}
lemma Pat.sub (h : Pat x a b p) (ac : a ≤ c) (db : d ≤ b) : Pat x c d p :=
  fun i hi hj => h i (by omega) (by omega)
lemma Same.flip (h : Same x y a b) : Same y x a b :=
  fun i hi hj => (h i hi hj).symm
lemma Same.sub (h : Same x y a b) (ac : a ≤ c) (db : d ≤ b) : Same x y c d :=
  fun i hi hj => h i (by omega) (by omega)
lemma Same.move (h : Same x y a b) (pos : 0 < p) (k : Pat x a b p) :
    Pat y a b p := by
  intro i lo hi
  rw [← h i lo (by omega), ← h (i+p) (by omega) hi, k i lo hi]
lemma Cyc.onSeg (h : Cyc x p) (a b : ℤ) : Pat x a b p := fun i _ _ => h i
lemma Cyc.back (h : Cyc x p) (i : ℤ) : x i = x (i-p) := by
  have e := h (i-p)
  rw [show i-p+p = i by omega] at e
  exact e.symm
lemma Cyc.diff (h : Cyc x p) (g : Cyc x q) : Cyc x (p-q) := by
  intro i
  rw [← add_sub_assoc, ← g.back (i+p), ← h i]
lemma spread {R : ℤ → Prop} (pos : 0 < p)
    (step : ∀ i, R i ↔ R (i+p)) (first : ∀ i, a ≤ i → i < a+p → R i) :
    ∀ i, R i := by
  have both (n : ℕ) (i : ℤ) (lo : a-n ≤ i) (hi : i < a+p+n) : R i := by
    induction n generalizing i with
    | zero => exact first i (by omega) (by omega)
    | succ n ih =>
      by_cases l : i < a
      · exact (step i).mpr (ih (i+p) (by omega) (by omega))
      by_cases r : i < a+p
      · exact first i (by omega) r
      have e := (step (i-p)).mp (ih (i-p) (by omega) (by omega))
      rwa [show i-p+p = i by omega] at e
  intro i
  exact both ((a-i).toNat+(i-a).toNat) i (by omega) (by omega)
lemma Cyc.allShift (h : Cyc x p) (pos : 0 < p)
    (loc : ∀ i, a ≤ i → i < a+p → x i = x (i+q)) : Cyc x q := by
  refine spread (R:=fun i => x i = x (i+q)) pos ?_ loc
  intro i
  rw [show i+p+q = i+q+p by omega, ← h i, ← h (i+q)]
lemma Cyc.ofPat (h : Cyc x p) (pos : 0 < p) (loc : Pat x a b q)
    (len : a+p+q ≤ b) : Cyc x q :=
  h.allShift (a:=a) pos (fun i lo hi => loc i lo (by omega))
lemma Pat.extend (h : Pat x a b p) (pos : 0 < p) :
    ∃ y, Cyc y p ∧ Same x y a b := by
  let y : Line := fun i => x (a+(i-a)%p)
  have per : Cyc y p := by
    intro i
    dsimp only [y]
    rw [show i+p-a = i-a+p by omega, Int.add_emod_right]
  refine ⟨y,per,?_⟩
  have aux (n : ℕ) (i : ℤ) (lo : a ≤ i) (hi : i < b) (bd : i-a ≤ n) :
      x i = y i := by
    induction n generalizing i with
    | zero =>
      have e : i = a := by omega
      subst i
      simp [y]
    | succ n ih =>
      by_cases l : i < a+p
      · dsimp only [y]
        rw [Int.emod_eq_of_lt (by omega : 0 ≤ i-a) (by omega : i-a< p),
          show a+(i-a) = i by omega]
      have e := h (i-p) (by omega) (by omega)
      rw [show i-p+p = i by omega] at e
      exact e.symm.trans ((ih (i-p) (by omega) (by omega) (by omega)).trans
        (per.back i).symm)
  exact fun i lo hi => aux (i-a).toNat i lo hi (by omega)
private def Short (x : Line) (t d : ℤ) : Prop :=
  SqAt x t d ∧ ∀ e, e < d → ¬ SqAt x t e
private def LeastCu (x : Line) (t p : ℤ) : Prop :=
  CuAt x t p ∧ ∀ e, e < p → ¬ CuAt x t e
lemma MinCyc.forbid (h : MinCyc x p) (small : 0 < q) (lt : q < p)
    (seg : Pat x a b q) (len : a+p+q ≤ b) : False :=
  h.2.2 q small lt (h.2.1.ofPat h.1 seg len)
lemma MinCyc.forbidAbove (h : MinCyc x p) (lt : p < q) (sm : q < 2*p)
    (seg : Pat x a b q) (len : a+p+q ≤ b) : False := by
  have g := h.2.1.ofPat h.1 seg len
  exact h.2.2 (q-p) (by omega) (by omega) (g.diff h.2.1)
lemma LeastCu.root (h : LeastCu x t p) :
    ∃ y, MinCyc y p ∧ Same x y (t-3*p) t := by
  obtain ⟨y,per,same⟩ := h.1.2.extend h.1.1
  refine ⟨y,⟨h.1.1,per,?_⟩,same⟩
  intro e ep ed ey
  exact h.2 e ed ⟨ep,(same.flip.sub (by omega) le_rfl).move ep (ey.onSeg _ _)⟩
lemma LeastCu.forbid (h : LeastCu x t p) (small : 0 < q) (lt : q < p)
    (seg : Pat x a b q) (lo : t-3*p ≤ a) (hi : b ≤ t) (len : a+p+q ≤ b) : False := by
  obtain ⟨y,pr,eq⟩ := h.root
  exact pr.forbid small lt ((eq.sub lo hi).move small seg) len
lemma LeastCu.forbidAbove (h : LeastCu x t p) (lt : p < q) (sm : q < 2*p)
    (seg : Pat x a b q) (lo : t-3*p ≤ a) (hi : b ≤ t) (len : a+p+q ≤ b) : False := by
  obtain ⟨y,pr,eq⟩ := h.root
  have pos := h.1.1
  exact pr.forbidAbove lt sm ((eq.sub lo hi).move (by omega) seg) len
lemma CuAt.step (h : CuAt x t p) (e : x (t-p) = x t) : CuAt x (t+1) p := by
  refine ⟨h.1,?_⟩
  intro i lo hi
  by_cases lt : i+p< t
  · exact h.2 i (by omega) lt
  · rw [show i+p = t by omega,show i = t-p by omega]
    exact e
lemma CuAt.square (h : CuAt x t p) (lo : t-p ≤ a) (hi : a ≤ t) :
    SqAt x a p := ⟨h.1,h.2.sub (by omega) hi⟩
lemma Pat.unite (h : Pat x a b p) (k : Pat x c d p)
    (middle : c+p ≤ b) : Pat x a d p := by
  intro i lo hi
  by_cases l : i< c
  · exact h i lo (by omega)
  · exact k i (by omega) hi
private def offset (x : Line) (a : ℤ) : Line := fun i => x (a+i)
lemma offset_pat : Pat (offset x t) a b p ↔ Pat x (t+a) (t+b) p := by
  constructor
  · intro h i lo hi
    have e := h (i-t) (by omega) (by omega)
    change x (t+(i-t)) = x (t+(i-t+p)) at e
    rwa [show t+(i-t) = i by omega,show t+(i-t+p) = i+p by omega] at e
  · intro h i lo hi
    change x (t+i) = x (t+(i+p))
    rw [← add_assoc]
    exact h (t+i) (by omega) (by omega)
lemma offset_cube : CuAt (offset x t) a p ↔ CuAt x (t+a) p := by
  unfold CuAt
  rw [offset_pat,show t+(a-3*p) = t+a-3*p by omega]
lemma offset_square : SqAt (offset x t) a p ↔ SqAt x (t+a) p := by
  unfold SqAt
  rw [offset_pat,show t+(a-2*p) = t+a-2*p by omega]
lemma offset_least : LeastCu (offset x t) a p ↔ LeastCu x (t+a) p := by
  simp only [LeastCu,offset_cube]
lemma MinCyc.firstMismatch {Q : ℤ} (h : MinCyc x Q)
    (dp : 0< d) (lt : d< Q) (t : ℤ) :
    ∃ j : ℤ, 0≤ j ∧ x (t+j) ≠ x (t+j+d) ∧ Pat x t (t+j+d) d := by
  classical
  have ex : ∃ n : ℕ, x (t+n) ≠ x (t+n+d) := by
    by_contra! all
    apply h.2.2 d dp lt
    apply h.2.1.allShift (a:=t) h.1
    intro i lo _
    have e := all (i-t).toNat
    rwa [show t+((i-t).toNat:ℤ) = i by omega] at e
  refine ⟨Nat.find ex,by omega,Nat.find_spec ex,?_⟩
  intro i lo hi
  have n : ¬ (x (t+(i-t).toNat) ≠ x (t+(i-t).toNat+d)) :=
    Nat.find_min ex (by omega)
  rw [show t+((i-t).toNat:ℤ) = i by omega] at n
  exact not_not.mp n
end

section
section Rules
variable {x y z : Line} {t i j a b c d e k l s h r p q B M Q : ℤ}
private def Tail (x y : Line) (i j h : ℤ) : Prop :=
  ∀ u, -h ≤ u → u < 0 → x (i+u) = y (j+u)
lemma Tail.flip (u : Tail x y i j h) : Tail y x j i h :=
  fun v lo hi => (u v lo hi).symm
lemma Tail.sub (u : Tail x y i j h) (le : l ≤ h) : Tail x y i j l :=
  fun v lo hi => u v (by omega) hi
lemma Tail.trans (u : Tail x y i j h) (v : Tail y z j k h) : Tail x z i k h :=
  fun n lo hi => (u n lo hi).trans (v n lo hi)
lemma Tail.refl (x : Line) (i h : ℤ) : Tail x x i i h := fun _ _ _ => rfl
lemma Same.tail (u : Same x y a b) (lo : a+h ≤ i) (hi : i ≤ b) :
    Tail x y i i h := fun v l r' => u _ (by omega) (by omega)
lemma Pat.tail (u : Pat x a b p) (lo : a+h ≤ i) (hi : i+p ≤ b) :
    Tail x x i (i+p) h := by
  intro v l r'
  rw [show i+p+v = i+v+p by omega]
  exact u _ (by omega) (by omega)
lemma Tail.pat (u : Tail x y i j h) (pos : 0 < p)
    (w : Pat x (i-l) i p) (le : l ≤ h) : Pat y (j-l) j p := by
  intro v lo hi
  have left := u (v-j) (by omega) (by omega)
  have right := u (v-j+p) (by omega) (by omega)
  rw [show j+(v-j) = v by omega] at left
  rw [show j+(v-j+p) = v+p by omega, ← add_assoc] at right
  rw [← left,← right]
  exact w _ (by omega) (by omega)
lemma Tail.cube (u : Tail x y i j h) (w : CuAt x i p) (le : 3*p ≤ h) :
    CuAt y j p := ⟨w.1,u.pat w.1 w.2 le⟩
lemma Tail.sq (u : Tail x y i j h) (w : SqAt x i p) (le : 2*p ≤ h) :
    SqAt y j p := ⟨w.1,u.pat w.1 w.2 le⟩
lemma SqAt.tail (w : SqAt x t p) : Tail x x (t-p) t p := by
  have u := w.2.tail (i:=t-p) (h:=p) (by omega) (by omega)
  rwa [show t-p+p = t by omega] at u
private def Power (x : Line) (t r p : ℤ) : Prop := 0 < p ∧ Pat x (t-r*p) t p
lemma Power.cube (w : Power x t r p) (hr : 3 ≤ r) : CuAt x t p := by
  have e := mul_le_mul_of_nonneg_right hr w.1.le
  exact ⟨w.1,w.2.sub (by omega) le_rfl⟩

private structure LocalRule (x : Line) (t B M : ℤ) : Prop where
  bounds : 2 ≤ x t ∧ x t ≤ M
  high : 4 ≤ x t → ∃ p, Power x t (x t) p ∧ x t*p ≤ B
  lower : ∀ r p, 4 ≤ r → r*p ≤ B → Power x t r p → r ≤ x t
lemma LocalRule.copy (u : LocalRule x i B M) (v : LocalRule y j B M)
    (tail : Tail x y i j B) (high : 4 ≤ x i) : x i ≤ y j := by
  obtain ⟨p,w,le⟩ := u.high high
  exact v.lower _ _ high le ⟨w.1,tail.pat w.1 w.2 le⟩
lemma LocalRule.mismatch (u : LocalRule x i B M) (v : LocalRule y j B M)
    (tail : Tail x y i j B) (ne : x i ≠ y j) :
    (x i = 3 ∧ y j = 2) ∨ (x i = 2 ∧ y j = 3) := by
  have lo := u.bounds.1
  have hi := v.bounds.1
  have a := u.copy v tail
  have b' := v.copy u tail.flip
  omega

private structure Rule (x : Line) (t Q B M : ℤ) : Prop where
  bounds : 2 ≤ x t ∧ x t ≤ M
  force : ∀ r p, 3 ≤ r → p < Q → Power x t r p → r ≤ x t
  mark : x t = 3 → ∃ p, p < Q ∧ CuAt x t p
  high : 4 ≤ x t → ∃ p, Power x t (x t) p ∧ x t*p ≤ B
private def Window (x : Line) (i B M : ℤ) : Prop :=
  ∀ z : ℤ, 2 ≤ z → z ≤ M → ∃ j, i-B ≤ j ∧ j < i ∧ x j = z

private structure Circle (x : Line) (Q B M : ℤ) : Prop where
  prim : MinCyc x Q
  bp : 0 < B
  bq : B < Q
  top : 2 ≤ M
  law : ∀ i, Rule x i Q B M
  windows : ∀ i, Window x i B M
lemma Rule.small (u : Rule x i Q B M) (bq : B < Q) : LocalRule x i B M := by
  refine ⟨u.bounds,u.high,?_⟩
  intro r p hr le w
  have pos := w.1
  have := mul_le_mul_of_nonneg_right hr pos.le
  exact u.force r p (by omega) (by omega) w
lemma Circle.localRule (g : Circle x Q B M) (i : ℤ) : LocalRule x i B M :=
  (g.law i).small g.bq
lemma Circle.force (g : Circle x Q B M) (lt : p < Q) (w : CuAt x i p) : 3 ≤ x i :=
  (g.law i).force 3 p le_rfl lt w
lemma Circle.ban (g : Circle x Q B M) (lt : p < Q) (low : x i = 2)
    (w : CuAt x i p) : False := by have := g.force lt w; omega
lemma Circle.two (g : Circle x Q B M) (a : ℤ) :
    ∃ i, a ≤ i ∧ i < a+B ∧ x i = 2 := by
  obtain ⟨i,lo,hi,e⟩ := g.windows (a+B) 2 le_rfl g.top
  exact ⟨i,by omega,hi,e⟩
lemma Circle.gap (g : Circle x Q B M) (pos : 0 < p) (lt : p < Q)
    (w : Pat x a b p) : b-a ≤ 3*p+B := by
  obtain ⟨i,lo,hi,two⟩ := g.two (a+3*p)
  by_contra! bad
  exact g.ban lt two ⟨pos,w.sub (by omega) (by omega)⟩
lemma leastCube (w : CuAt x i p) : ∃ r, r ≤ p ∧ LeastCu x i r := by
  classical
  have e : ∃ n : ℕ, CuAt x i n := by
    have pos := w.1
    exact ⟨p.toNat,by rwa [Int.toNat_of_nonneg pos.le]⟩
  have sm (r : ℤ) (v : CuAt x i r) : (Nat.find e : ℤ) ≤ r := by
    have pos := v.1
    have := Nat.find_min' e (m:=r.toNat) (by rwa [Int.toNat_of_nonneg pos.le])
    omega
  exact ⟨_,sm p w,Nat.find_spec e,fun r lt v => (not_le_of_gt lt) (sm r v)⟩
lemma Circle.least (g : Circle x Q B M) (three : x i = 3) :
    ∃ p, p < Q ∧ LeastCu x i p := by
  obtain ⟨p,lt,w⟩ := (g.law i).mark three
  obtain ⟨r,le,v⟩ := leastCube w
  exact ⟨r,by omega,v⟩
lemma Circle.cubeSmall (g : Circle x Q B M) (lt : p < Q) (w : CuAt x t p) :
    2*p < Q := by
  by_contra! bad
  exact g.prim.forbid w.1 lt w.2 (by omega)
lemma MinCyc.fit (pr : MinCyc y p) (_pos : 3 ≤ r) (lt : d < p)
    (w : Power y i r d) : r*d < 2*p := by
  by_contra! bad
  exact pr.forbid w.1 lt w.2 (by omega)
lemma Cyc.shiftTail (per : Cyc x p) (i h : ℤ) : Tail x x i (i+p) h := by
  intro u _ _
  rw [show i+p+u = i+u+p by omega]
  exact per _
lemma Cyc.stepRule (per : Cyc x p) (i : ℤ) :
    Rule x i Q B M ↔ Rule x (i+p) Q B M := by
  have step (j k : ℤ) (eq : x j = x k) (u : ∀ h, Tail x x j k h)
      (v : ∀ h, Tail x x k j h) (w : Rule x j Q B M) : Rule x k Q B M := by
    refine ⟨by rw [← eq]; exact w.bounds,?_,?_,?_⟩
    · intro r d hr lt pow
      rw [← eq]
      exact w.force _ _ hr lt ⟨pow.1,(v (r*d)).pat pow.1 pow.2 le_rfl⟩
    · intro e
      obtain ⟨d,lt,cu⟩ := w.mark (eq.trans e)
      exact ⟨d,lt,(u (3*d)).cube cu le_rfl⟩
    · rw [← eq]
      intro hi
      obtain ⟨d,pow,le⟩ := w.high hi
      exact ⟨d,⟨pow.1,(u B).pat pow.1 pow.2 le⟩,le⟩
  exact ⟨step i _ (per i) (per.shiftTail i) (fun h => (per.shiftTail i h).flip),
    step _ i (per i).symm (fun h => (per.shiftTail i h).flip) (per.shiftTail i)⟩
lemma Cyc.stepWindow (per : Cyc x p) (i : ℤ) :
    Window x i B M ↔ Window x (i+p) B M := by
  constructor
  · intro w z lo hi
    obtain ⟨j,l,u,e⟩ := w z lo hi
    exact ⟨j+p,by omega,by omega,(per j).symm.trans e⟩
  · intro w z lo hi
    obtain ⟨j,l,u,e⟩ := w z lo hi
    exact ⟨j-p,by omega,by omega,(per.back j).symm.trans e⟩

private structure LastTurn (x : Line) (i p B M : ℤ) : Prop where
  bounds : 2 ≤ x i ∧ x i ≤ M
  force : ∀ r d, 3 ≤ r → d < p → r*d ≤ 2*p → Power x i r d → r ≤ x i
  mark : x i = 3 → ∃ d, d < p ∧ CuAt x i d
  high : 4 ≤ x i → ∃ d, Power x i (x i) d ∧ x i*d ≤ B
  win : Window x i B M
lemma LastTurn.move (w : LastTurn x i p B M) (bp : B < p) (pr : MinCyc y p)
    (eq : x i = y i) (tail : Tail x y i i (2*p)) :
    Rule y i p B M ∧ Window y i B M := by
  have pos := pr.1
  refine ⟨⟨by rw [← eq]; exact w.bounds,?_,?_,?_⟩,?_⟩
  · intro r d hr lt pow
    have fit := pr.fit hr lt pow
    rw [← eq]
    exact w.force r d hr lt fit.le ⟨pow.1,tail.flip.pat pow.1 pow.2 fit.le⟩
  · intro three
    obtain ⟨d,lt,cu⟩ := w.mark (eq.trans three)
    have fit : 2*d < p := by
      by_contra! bad
      apply pr.forbid cu.1 lt (a:=i-min (3*d) (2*p)) (b:=i)
      · exact tail.pat cu.1 (cu.2.sub (by omega) le_rfl) (by omega)
      · omega
    exact ⟨d,lt,tail.cube cu (by omega)⟩
  · rw [← eq]
    intro hi
    obtain ⟨d,pow,le⟩ := w.high hi
    exact ⟨d,⟨pow.1,tail.pat pow.1 pow.2 (by omega)⟩,le⟩
  · intro z lo hi
    obtain ⟨j,l,u,e⟩ := w.win z lo hi
    have a' := tail (j-i) (by omega) (by omega)
    rw [show i+(j-i) = j by omega] at a'
    exact ⟨j,l,u,a'.symm.trans e⟩
lemma makeCircle (bp : 0 < B) (big : B < p) (top : 2 ≤ M) (pr : MinCyc y p)
    (matchY : Same x y (t-3*p) t)
    (test : ∀ i, t-p ≤ i → i < t → LastTurn x i p B M) :
    Circle y p B M := by
  have all (i : ℤ) (lo : t-p ≤ i) (hi : i < t-p+p) :
      Rule y i p B M ∧ Window y i B M :=
    (test i lo (by omega)).move big pr (matchY i (by omega) (by omega))
      (matchY.tail (by omega) (by omega))
  exact ⟨pr,bp,big,top,
    spread (a:=t-p) pr.1 pr.2.1.stepRule (fun i l u => (all i l u).1),
    spread (a:=t-p) pr.1 pr.2.1.stepWindow (fun i l u => (all i l u).2)⟩
end Rules
end

section
section Runs
variable {x y : Line} {Q B M a b i j t K p q r d h u : ℤ}

private structure Run (x : Line) (a K p : ℤ) : Prop where
  pos : 0 < p
  pat : Pat x a K p
  left : x (a-1) ≠ x (a-1+p)
  right : x (K-p) ≠ x K
lemma MinCyc.maximal (pr : MinCyc x Q) (pos : 0 < p) (lt : p < Q)
    (w : Pat x a b p) (_len : a+p ≤ b) :
    ∃ l K, l ≤ a ∧ b ≤ K ∧ Run x l K p := by
  classical
  obtain ⟨j,jp,ne,pat⟩ := pr.firstMismatch pos lt (b-p)
  have ex : ∃ n : ℕ, x (a-1-n) ≠ x (a-1-n+p) := by
    by_contra! all
    apply pr.2.2 p pos lt
    refine pr.2.1.allShift (a:=a-Q) pr.1 ?_
    intro i lo hi
    have e := all (a-1-i).toNat
    rwa [show a-1-((a-1-i).toNat:ℤ) = i by omega] at e
  let l := a-(Nat.find ex : ℤ)
  let K := b-p+j+p
  have el : l-1 = a-1-Nat.find ex := by dsimp [l]; omega
  refine ⟨l,K,by dsimp [l]; omega,by dsimp [K]; omega,pos,?_,?_,?_⟩
  · intro i lo hi
    by_cases left : i < a
    · have e : ¬ x (a-1-(a-1-i).toNat) ≠ x (a-1-(a-1-i).toNat+p) :=
        Nat.find_min ex (by dsimp [l] at lo; omega)
      rw [show a-1-((a-1-i).toNat:ℤ) = i by omega] at e
      exact not_not.mp e
    by_cases early : i+p < b
    · exact w i (by omega) early
    exact pat i (by omega) hi
  · rw [el]
    exact Nat.find_spec ex
  · rw [show K-p = b-p+j by dsimp [K]; omega]
    exact ne
lemma Run.noEarlier (run : Run x a K p) (lo : a+2*p ≤ i) (hi : i < a+3*p)
    (cu : CuAt x i p) : False :=
  run.left (cu.2 _ (by omega) (by have := run.pos; omega))
lemma CuAt.earlier (w : CuAt x i p) (v : CuAt x i q) (lt : q < p) :
    ∃ d, d < p ∧ CuAt x (i-p) d := by
  have qp := v.1
  by_cases sm : 3*q ≤ 2*p
  · exact ⟨q,lt,w.2.tail (i:=i-p) (h:=3*q) (by omega) (by omega) |>.flip.cube
      (by rw [show i-p+p = i by omega]; exact v) le_rfl⟩
  refine ⟨p-q,by omega,by omega,?_⟩
  intro j lo hi
  rw [w.2 j (by omega) (by omega),show j+p = j+(p-q)+q by omega]
  exact (v.2 _ (by omega) (by omega)).symm

private structure Departure (x : Line) (a K p B : ℤ) : Prop extends Run x a K p where
  length : a+3*p ≤ K
  bound : K ≤ a+3*p+B
  two : x (K-p) = 2
  three : x K = 3
  least : LeastCu x K p
  excess : ∀ i, a+3*p ≤ i → i < K → x i ≠ 2
lemma Circle.departure (g : Circle x Q B M) (run : Run x a K p)
    (big : B ≤ p) (lt : p < Q) (len : a+3*p ≤ K) :
    Departure x a K p B := by
  have pos := run.pos
  have cube : CuAt x K p := ⟨pos,run.pat.sub (by omega) le_rfl⟩
  have high := g.force lt cube
  have tail := run.pat.tail (i:=K-p) (h:=B) (by omega) (by omega)
  rw [show K-p+p = K by omega] at tail
  have mm := (g.localRule _).mismatch (g.localRule _) tail run.right
  have two : x (K-p) = 2 := by omega
  have bound := g.gap pos lt run.pat
  refine ⟨run,len,by omega,two,by omega,⟨cube,?_⟩,?_⟩
  · intro q qp v
    obtain ⟨d,dp,w⟩ := cube.earlier v qp
    exact g.ban (by omega) two w
  · intro i lo hi low
    exact g.ban lt low ⟨pos,run.pat.sub (by omega) (by omega)⟩
lemma Circle.enclose (g : Circle x Q B M) (cu : CuAt x t p)
    (big : B ≤ p) (lt : p < Q) :
    ∃ a K, a ≤ t-3*p ∧ t ≤ K ∧ Departure x a K p B := by
  have pos := cu.1
  obtain ⟨a,K,lo,hi,run⟩ := g.prim.maximal pos lt cu.2 (by omega)
  exact ⟨a,K,lo,hi,g.departure run big lt (by omega)⟩
lemma Departure.root (w : Departure x a K p B) :
    ∃ y, MinCyc y p ∧ Same x y a K := by
  obtain ⟨y,per,same⟩ := w.pat.extend w.pos
  refine ⟨y,⟨w.pos,per,?_⟩,same⟩
  intro q pos lt cyc
  have := w.length
  exact w.least.2 q lt ⟨pos,(same.flip.sub (by omega) le_rfl).move pos (cyc.onSeg _ _)⟩
lemma Departure.start (w : Departure x a K p B) : x (K-3*p) = 2 := by
  have pos := w.pos
  have len := w.length
  rw [w.pat _ (by omega) (by omega),w.pat (K-3*p+p) (by omega) (by omega),
    show K-3*p+p+p = K-p by omega,w.two]
lemma Departure.ratio (w : Departure x a K p B) (g : Circle x Q B M) (lt : p < Q) :
    5*p < 2*Q := by
  have small := g.cubeSmall lt w.least.1
  have pos := w.pos
  have len := w.length
  let d := Q-2*p
  let u := K-3*p
  have eq : u = K-3*p := rfl
  have ed : d = Q-2*p := rfl
  by_contra! bad
  have copy (i : ℤ) (lo : u-d ≤ i) (hi : i+d < u+p) : x i = x (i+d) := by
    rw [g.prim.2.1 i,w.pat (i+d) (by omega) (by omega),
      w.pat (i+d+p) (by omega) (by omega),show i+d+p+p = i+Q by omega]
  have low : x (u+2*d) = 2 := by
    by_cases e : 2*d = p
    · rw [show u+2*d = u+p by omega,← w.pat u (by omega) (by omega)]
      exact w.start
    rw [show u+2*d = u+d+d by omega,← copy (u+d) (by omega) (by omega),
      ← copy u (by omega) (by omega)]
    exact w.start
  apply g.ban (p:=d) (by omega) low
  exact ⟨by omega,fun i lo hi => copy _ (by omega) (by omega)⟩
lemma Circle.ratio (g : Circle x Q B M) (big : B ≤ p) (lt : p < Q)
    (cu : CuAt x t p) : 5*p < 2*Q := by
  obtain ⟨_,_,_,_,w⟩ := g.enclose cu big lt
  exact w.ratio g lt
lemma Departure.growth (w : Departure x a K p B) (g : Circle x Q B M)
    (lt : p < Q) (lo : a+2*p ≤ i) (hi : i < a+3*p)
    (gt : p < r) (cu : CuAt x i r) :
    3*p-B ≤ 2*r ∧ (2*r < 3*p → i < K-p) := by
  have len := w.length
  have bound := w.bound
  have pos := w.pos
  let d := r-p
  let u := K-3*p
  have ed : d = r-p := rfl
  have eu : u = K-3*p := rfl
  suffices fail : 2*d < p → u+p+2*d < i → False by
    constructor
    · by_contra! bad
      exact fail (by omega) (by omega)
    · intro low
      by_contra! bad
      exact fail (by omega) (by omega)
  intro small early
  have copy (j : ℤ) (l : u-d ≤ j) (h : j ≤ u+d) : x j = x (j+d) := by
    rw [cu.2 j (by omega) (by omega),show j+r = j+d+p by omega,
      ← w.pat (j+d) (by omega) (by omega)]
  have low : x (u+2*d) = 2 := by
    rw [show u+2*d = u+d+d by omega,← copy (u+d) (by omega) (by omega),
      ← copy u (by omega) (by omega)]
    exact w.start
  exact g.ban (p:=d) (by omega) low ⟨by omega,fun j l h => copy j (by omega) (by omega)⟩

private structure Lift (x : Line) (a K p i r Q B : ℤ) : Prop where
  lo : a+2*p ≤ i
  hi : i < a+3*p
  gt : p < r
  lt : r < Q
  mark : x i = 3
  cube : LeastCu x i r
  grow : 3*p-B ≤ 2*r
  early : 2*r < 3*p → i < K-p
  margin : i < a+2*r
lemma Departure.lift (w : Departure x a K p B) (g : Circle x Q B M)
    (big : B < p) (lt : p < Q) (pr : MinCyc y p) (same : Same x y a K) :
    Circle y p B M ∨ ∃ i r, Lift x a K p i r Q B := by
  have pos := w.pos
  have len := w.length
  by_cases grow : ∃ i r, Lift x a K p i r Q B
  · exact Or.inr grow
  left
  apply makeCircle (x:=x) (t:=a+3*p) g.bp big g.top pr (same.sub (by omega) len)
  intro i lo hi
  have early : a+2*p ≤ i := by omega
  have law := g.law i
  refine ⟨law.bounds,fun r d hr dp _ pow => law.force r d hr (by omega) pow,
    ?_,law.high,g.windows i⟩
  intro hit
  obtain ⟨r,rq,cu⟩ := g.least hit
  by_cases small : r < p
  · exact ⟨r,small,cu.1⟩
  have gt : p < r := by
    by_contra! le
    have : r = p := by omega
    subst r
    exact w.toRun.noEarlier early hi cu.1
  have growth := w.growth g lt early hi gt cu.1
  have margin : i < a+2*r := by
    by_contra! bad
    exact cu.forbid pos gt (w.pat.sub le_rfl (show i ≤ K by omega))
      (by omega) le_rfl (by omega)
  exact False.elim (grow ⟨i,r,early,hi,gt,rq,hit,cu,growth.1,growth.2,margin⟩)
end Runs
end

section
section Caps
variable {x y : Line} {Q P B M t a b c i j k K p r h d : ℤ}

private structure Cap (x : Line) (Q P : ℤ) : Prop where
  hit : ∃ i, x i = 3 ∧ P < Q ∧ LeastCu x i P
  upper : ∀ i p, x i = 3 → p < Q → LeastCu x i p → p ≤ P
lemma Circle.cap (g : Circle x Q B M) (top : 3 ≤ M) : ∃ P, Cap x Q P := by
  classical
  let Test := fun p => ∃ i, x i = 3 ∧ p < Q ∧ LeastCu x i p
  have ex : ∃ n : ℕ, Test (Q-n) := by
    obtain ⟨i,_,_,e⟩ := g.windows 0 3 (by omega) top
    obtain ⟨p,lt,cu⟩ := g.least e
    refine ⟨(Q-p).toNat,?_⟩
    rw [show Q-((Q-p).toNat:ℤ) = p by omega]
    exact ⟨i,e,lt,cu⟩
  refine ⟨_,Nat.find_spec ex,?_⟩
  intro i p e lt cu
  have test : Test (Q-(Q-p).toNat) := by
    rw [show Q-((Q-p).toNat:ℤ) = p by omega]
    exact ⟨i,e,lt,cu⟩
  have := Nat.find_min' ex test
  omega
lemma Cap.ratio (cap : Cap x Q P) (g : Circle x Q B M) (big : B ≤ P) :
    5*P < 2*Q := by
  obtain ⟨_,_,lt,cu⟩ := cap.hit
  exact g.ratio big lt cu.1
lemma Departure.below (w : Departure x a K p B) (cap : Cap x Q P) (lt : p < Q) :
    p ≤ P := cap.upper _ _ w.three lt w.least
lemma Cap.root (cap : Cap x Q P) (g : Circle x Q B M) (big : B < P) :
    ∃ a K y, Departure x a K P B ∧ Circle y P B M ∧ Same x y a K := by
  obtain ⟨t,_,lt,cu⟩ := cap.hit
  obtain ⟨a,K,_,_,run⟩ := g.enclose cu.1 big.le lt
  obtain ⟨y,pr,same⟩ := run.root
  rcases run.lift g big lt pr same with good|⟨i,r,w⟩
  · exact ⟨a,K,y,run,good,same⟩
  · exact False.elim ((not_le_of_gt w.gt) (cap.upper _ _ w.mark w.lt w.cube))
lemma Cyc.translate (per : Cyc x Q) (i j : ℤ) (rel : Q ∣ j-i) :
    x i = x j := by
  obtain ⟨k,hk⟩ := rel
  suffices aux : ∀ n : ℕ, ∀ a, x a = x (a+Q*n) by
    by_cases pos : 0 ≤ k
    · have h := aux k.toNat i
      rw [Int.toNat_of_nonneg pos,← hk,show i+(j-i) = j by omega] at h
      exact h
    · have h := aux (-k).toNat j
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -k),mul_neg,← hk,show j+ -(j-i) = i by omega] at h
      exact h.symm
  intro n a
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,mul_add,mul_one,← add_assoc,← per _,← ih]
lemma Cyc.matchCut (per : Cyc x Q) (rel : Q ∣ j-i) (h : ℤ) : Tail x x i j h := by
  intro u _ _
  apply per.translate
  rwa [show j+u-(i+u) = j-i by omega]
lemma Cyc.moveLeast (per : Cyc x Q) (rel : Q ∣ j-i) (cu : LeastCu x i p) :
    LeastCu x j p := by
  refine ⟨(per.matchCut rel (3*p)).cube cu.1 le_rfl,?_⟩
  intro r rp w
  exact cu.2 _ rp ((per.matchCut rel (3*r)).flip.cube w le_rfl)
lemma Circle.shortMark (g : Circle x Q B M) (big : 5*B < 2*Q) (hit : x i = 3) :
    ∃ p, 5*p < 2*Q ∧ CuAt x i p := by
  obtain ⟨p,lt,cu⟩ := g.least hit
  by_cases le : B ≤ p
  · exact ⟨p,g.ratio le lt cu.1,cu.1⟩
  exact ⟨p,by omega,cu.1⟩
lemma Departure.space (w : Departure x a K p B) (good : Circle y p B M)
    (same : Same x y a K) (big : 5*B < 2*p)
    (hit : x i = 3) (cu : LeastCu x i r) (large : 2*p ≤ 5*r) (early : i < K) :
    9*p < 5*(K-i) := by
  have len := w.length
  have pos := w.pos
  by_contra! bad
  obtain ⟨d,small,sub⟩ := good.shortMark big ((same i (by omega) early).symm.trans hit)
  exact cu.2 d (by omega) ((same.flip.tail (h:=3*d) (by omega) early.le).cube sub le_rfl)
lemma Departure.apart {l v : ℤ} {z : Line}
    (g : Circle x Q B M) (w : Departure x a K p B) (v' : Departure x l v r B)
    (good : Circle y p B M) (same : Same x y a K)
    (good' : Circle z r B M) (same' : Same x z l v)
    (big : 5*B < 2*p) (pr : p < r) (near : r < 2*p) :
    9*(r+p) < 5*Q := by
  have qp := g.prim.1
  have pos := w.pos
  let h := (K-v)%Q
  have hn : 0 ≤ h := Int.emod_nonneg _ qp.ne'
  have hq : h < Q := Int.emod_lt_of_pos _ qp
  have rel : Q ∣ (K-h)-v := by
    rw [show K-h-v = K-v-h by omega]
    exact Int.dvd_self_sub_emod
  have hit := (g.prim.2.1.translate _ _ rel).symm.trans v'.three
  have cu := g.prim.2.1.moveLeast rel v'.least
  have ne : K-h ≠ K := by
    intro e
    rw [e] at cu
    exact cu.2 p pr w.least.1
  have b₁ := w.space good same big hit cu (by omega) (by omega)
  have rel' : Q ∣ (v+h-Q)-K := by
    rw [show v+h-Q-K= -((K-h)-v)-Q by omega]
    obtain ⟨m,hm⟩ := rel
    refine ⟨-m-1,?_⟩
    rw [mul_sub,mul_neg,mul_one,← hm]
  have hit' := (g.prim.2.1.translate _ _ rel').symm.trans w.three
  have cu' := g.prim.2.1.moveLeast rel' w.least
  have b₂ := v'.space good' same' (by omega) hit' cu' (by omega) (by omega)
  omega
lemma Circle.diverge (g : Circle x Q B M) (tail : Tail x x i j h)
    (big : B ≤ h) (ne : x i ≠ x j) :
    ∃ t p, ((t = i ∧ x j = 2) ∨ (t = j ∧ x i = 2)) ∧ x t = 3 ∧
      p < Q ∧ LeastCu x t p ∧ h < 3*p := by
  rcases (g.localRule i).mismatch (g.localRule j) (tail.sub big) ne with
    ⟨u,v⟩|⟨u,v⟩
  · obtain ⟨p,lt,cu⟩ := g.least u
    exact ⟨i,p,Or.inl ⟨rfl,v⟩,u,lt,cu,lt_of_not_ge
      (fun fit => g.ban lt v (tail.cube cu.1 fit))⟩
  · obtain ⟨p,lt,cu⟩ := g.least v
    exact ⟨j,p,Or.inr ⟨rfl,u⟩,v,lt,cu,lt_of_not_ge
      (fun fit => g.ban lt u (tail.flip.cube cu.1 fit))⟩
lemma Cap.distinct (cap : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ h) (len : 3*P ≤ h) (pos : 0 < d) (lt : d < Q)
    (pat : Pat x a (a+h+d) d) : False := by
  obtain ⟨j,jp,ne,u⟩ := g.prim.firstMismatch pos lt (a+h)
  have w := pat.unite u (by omega)
  obtain ⟨t,p,_,hit,pq,cu,size⟩ := g.diverge (w.tail (i:=a+h+j) (h:=h) (by omega)
    (by omega)) big ne
  have := cap.upper _ _ hit pq cu
  omega
end Caps
end

section
namespace CurlingAudit

/- Completing a circle observed for two turns -/

private abbrev Line := ℤ → ℤ
private def Shift (x : Line) (p a b : ℤ) : Prop :=
  ∀ i : ℤ, a ≤ i → i < b → x i = x (i + p)
private def MatchOn (x y : Line) (a b : ℤ) : Prop :=
  ∀ i : ℤ, a ≤ i → i < b → x i = y i

private structure Root (y : Line) (p : ℤ) : Prop where
  pos : 0 < p
  step : ∀ i, y i = y (i + p)
  prim : ∀ a u, 0 < u → u < p → ¬ Shift y u a (a + p)
private def Hole (x : Line) (Q t : ℤ) : Prop :=
  ∀ p, 0 < p → p < Q → ¬ Shift x p (t - 2*p) (t - p)
private def Gap (x : Line) (Q B : ℤ) : Prop :=
  ∀ u a b, 0 < u → u < Q → Shift x u a b → b - a ≤ 2*u + B
private def Cross (x : Line) (P Q : ℤ) : Prop :=
  ∀ v a b, P < v → v < Q → a + v ≤ b → Shift x v a b →
    ∃ r y, Root y r ∧ r ≤ P ∧ b - a < 3*r ∧ MatchOn x y a b
private def Lag (x : Line) (Q t h w : ℤ) : Prop :=
  0 < w ∧ w < Q ∧ h < 2*w ∧ Shift x w (t-h) (t-h+w+1)
private def Lags (x : Line) (P Q t b : ℤ) : Prop :=
  ∀ h, P < h → h ≤ Q - b → ∃ w, Lag x Q t h w
variable {x y : Line} {P Q B a b c d i j k l m n p q r t u v w z : ℤ}

theorem Shift.atEq (s : Shift x p a b) (hi : a ≤ i) (hi' : i < b)
    (hj : j = i + p) : x i = x j := by
  rw [hj]
  exact s i hi hi'

theorem Shift.restrict (s : Shift x p a b) (h : a ≤ c) (h' : d ≤ b) :
    Shift x p c d := by
  intro i hi hi'
  exact s i (by omega) (by omega)

theorem Root.eq (hy : Root y p) (h : j = i+p) : y i = y j := by
  rw [h]
  exact hy.step i

theorem MatchOn.periodEq (h : MatchOn x y a b) (hy : Root y p)
    (hi : a ≤ i) (hj : j < b) (he : j = i+p) : x i = x j := by
  have pos := hy.pos
  exact (h i hi (by omega)).trans ((hy.eq he).trans (h j (by omega) hj).symm)

theorem Root.noExtra (hy : Root y p) (h₁ : p < u) (h₂ : u < 2*p)
    (s : Shift y u a (a+p)) : False := by
  apply hy.prim a (u-p) (by omega) (by omega)
  intro i hi hi'
  exact (s i hi hi').trans (hy.eq (i := i+(u-p)) (j := i+u) (by omega)).symm

theorem Shift.compare (su : Shift x u a (a+u)) (sv : Shift x v a (a+v))
    (lt : u < v) : Shift x (v-u) (a+u) (a+2*u) := by
  intro i hi hi'
  have h₁ : x (i-u) = x i := su.atEq (by omega) (by omega) (by omega)
  have h₂ : x (i-u) = x (i+(v-u)) := sv.atEq (by omega) (by omega) (by omega)
  exact h₁.symm.trans h₂

theorem Gap.two (g : Gap x Q B) (su : Shift x u a (a+u))
    (sv : Shift x v a (a+v)) (hu : 0 < u) (lt : u < v) (hv : v < Q) :
    3*u ≤ 2*v+B := by
  have h := g (v-u) (a+u) (a+2*u) (by omega) (by omega) (su.compare sv lt)
  omega

theorem Cross.short (cr : Cross x P Q) (pd : P < d) (dq : d < Q)
    (pp : 0 ≤ P) (s : Shift x d a (a+d+P)) : False := by
  obtain ⟨r, y, hy, rp, len, same⟩ := cr d a (a+d+P) pd dq (by omega) s
  apply hy.noExtra (a := a) (u := d) (by omega) (by omega)
  intro i hi hi'
  exact (same i hi (by omega)).symm.trans
    ((s i hi (by omega)).trans (same (i+d) (by omega) (by omega)))

theorem reduced_one (su : Shift x u a (a+u)) (same : MatchOn x y a (a+v))
    (hy : Root y r) (ru : r < u) (n₁ : n ≤ u) (n₂ : n+u ≤ v) :
    Shift x (u-r) a (a+n) := by
  intro i hi hi'
  have h : x (i+(u-r)) = x (i+u) :=
    same.periodEq hy (by omega) (by omega) (by omega)
  exact (su i hi (by omega)).trans h.symm

theorem reduced_two (su : Shift x u a (a+u)) (same : MatchOn x y a (a+v))
    (hy : Root y r) (ru : 2*r < u) (n₁ : n ≤ u) (n₂ : n+u ≤ v) :
    Shift x (u-2*r) a (a+n) := by
  intro i hi hi'
  have h := reduced_one su same hy (by have := hy.pos; omega) n₁ n₂
  have h' : x (i+(u-2*r)) = x (i+(u-r)) :=
    same.periodEq hy (by omega) (by have := hy.pos; omega) (by omega)
  exact (h i hi hi').trans h'.symm

theorem four_turns (su : Shift x u a (a+u)) (same : MatchOn x y a (a+v))
    (hy : Root y r) (eq : u = 2*r) (uv : u < v) :
    Shift x r a (a+3*r) := by
  have pos := hy.pos
  intro i hi hi'
  by_cases h : i < a+r
  · exact same.periodEq hy hi (by omega) rfl
  by_cases h' : i < a+2*r
  · have f : x (i-r) = x i := same.periodEq hy (by omega) (by omega) (by omega)
    have e : x (i-r) = x (i+r) := su.atEq (by omega) (by omega) (by omega)
    exact f.symm.trans e
  · have f : x (i-u) = x i := su.atEq (by omega) (by omega) (by omega)
    have e : x (i-u) = x (i-u+r) :=
      same.periodEq hy (by omega) (by omega) rfl
    have h₃ : x (i-u+r) = x (i+r) := su.atEq (by omega) (by omega) (by omega)
    exact f.symm.trans (e.trans h₃)

theorem root_rectangle (hy : Root y r) (he : 0 < p) (pe : p < r)
    (_hl : 0 < l) (ld : 2*l ≤ r)
    (se : Shift y p a (a+r-l)) (sl : Shift y l (a-l) (a+p)) : False := by
  apply hy.prim (a-l) p he pe
  intro i hi hi'
  by_cases ai : a ≤ i
  · exact se i ai (by omega)
  · have h₁ := sl i hi (by omega)
    have h₂ := se (i+l) (by omega) (by omega)
    have h₃ : y (i+p) = y (i+l+p) := sl.atEq (by omega) (by omega) (by omega)
    exact h₁.trans (h₂.trans h₃.symm)

theorem two_squares (g : Gap x Q B) (bp : 0 < B) (big : 20*B < u)
    (su : Shift x u a (a+u)) (sv : Shift x v a (a+v)) (uv : u < v)
    (vq : v < Q) (hy : Root y r) (ru : r < u) (vr : v < 3*r)
    (same : MatchOn x y a (a+v)) : False := by
  have rp := hy.pos
  have num := g.two su sv (by omega) uv vq
  let n := min u (v-u)
  have n₁ : n ≤ u := min_le_left _ _
  have n₂ : n ≤ v-u := min_le_right _ _
  have large : 3*B < n := lt_min (by omega) (by omega)
  have ur : u < 2*r := by
    by_contra! le
    rcases lt_or_eq_of_le le with h|h
    · have s := reduced_two su same hy h n₁ (by omega)
      have := g (u-2*r) a (a+n) (by omega) (by omega) s
      omega
    · have s := four_turns su same hy h.symm uv
      have := g r a (a+3*r) rp (by omega) s
      omega
  have se := reduced_one su same hy ru n₁ (by omega)
  have sep := g (u-r) a (a+n) (by omega) (by omega) se
  have small : v-u < r := by
    by_contra! h
    apply hy.noExtra (a := a) ru ur
    intro i hi hi'
    exact (same i hi (by omega)).symm.trans
      ((su i hi (by omega)).trans (same (i+u) (by omega) (by omega)))
  let l := r-(v-u)
  have hl : 0 < l := by dsimp [l]; omega
  have ld : 2*l ≤ r := by dsimp [l]; omega
  apply root_rectangle (a := a) (p := u-r) hy (by omega) (by omega) hl ld
  · intro i hi hi'
    have h : i+u < a+v := by dsimp [l] at hi'; omega
    have h₁ := (same i hi (by omega)).symm.trans
      ((su i hi (by omega)).trans (same (i+u) (by omega) h))
    exact h₁.trans (hy.eq (i := i+(u-r)) (j := i+u) (by omega)).symm
  · intro i hi hi'
    dsimp [l] at hi ⊢
    let j := i+(r-(v-u))
    have hj : a ≤ j := by dsimp [j]; omega
    have hj' : j+(v-u) < a+u := by dsimp [j]; omega
    have h₁ : x j = x (j+v) := sv j hj (by omega)
    have h₂ : x (j+(v-u)) = x (j+v) :=
      su.atEq (by omega) hj' (by omega)
    have h₃ : y j = y (j+(v-u)) :=
      (same j hj (by omega)).symm.trans
        ((h₁.trans h₂.symm).trans (same _ (by omega) (by omega)))
    have h₄ : y i = y (j+(v-u)) := hy.eq (by dsimp [j]; omega)
    exact h₄.trans h₃.symm

theorem extend_left (sl : Shift x l (a-l) (a+p)) (se : Shift x p (a-d) a)
    (lp : 0 < l) (pp : 0 < p) : Shift x l (a-d) (a+p) := by
  have step (N : ℕ) : ∀ i : ℤ, a-d ≤ i → i < a+p → a-i ≤ (N : ℤ) →
      x i = x (i+l) := by
    induction N with
    | zero =>
      intro i hi hi' hN
      exact sl i (by omega) hi'
    | succ N ih =>
      intro i hi hi' hN
      by_cases h : a-l ≤ i
      · exact sl i h hi'
      have f := se i hi (by omega)
      have s : x (i+l) = x (i+p+l) := se.atEq (by omega) (by omega) (by omega)
      exact f.trans ((ih (i+p) (by omega) (by omega) (by omega)).trans s.symm)
  intro i hi hi'
  exact step (a-i).toNat i hi hi' (by omega)

theorem switch_up (g : Gap x Q B) (bp : 0 < B) (big : 20*B < u)
    (hy : Root y r) (same : MatchOn x y (a-d) (a+v))
    (su : Shift x u a (a+u)) (sv : Shift x v (a-d) (a+v))
    (ur : u < r) (rv : r < v) (vq : v < Q)
    (small : v < 2*u) (large : 2*(r-u) < d) : False := by
  have num := g.two su (sv.restrict (by omega) (by omega)) (by omega)
    (by omega : u < v) vq
  have se : Shift x (v-r) (a-d) a := by
    intro i hi hi'
    have s : x (i+(v-r)) = x (i+v) :=
      same.periodEq hy (by omega) (by omega) (by omega)
    exact (sv i hi (by omega)).trans s.symm
  have sl : Shift x (r-u) (a-(r-u)) (a+(v-r)) := by
    intro i hi hi'
    have e : x i = x (i+r) := same.periodEq hy (by omega) (by omega) rfl
    have s : x (i+(r-u)) = x (i+r) := su.atEq (by omega) (by omega) (by omega)
    exact e.trans s.symm
  have f := extend_left sl se (by omega) (by omega)
  have h₁ := g (r-u) (a-d) (a+(v-r)) (by omega) (by omega) f
  have h₂ := g (v-r) (a-d) a (by omega) (by omega) se
  omega

theorem switch_unique (g : Gap x Q B) (cr : Cross x P Q)
    (bp : 0 < B) (big : 100*B < P) (hole : Hole x Q t)
    (pd : 0 < d) (ht : t = a+2*P-d) (short : d < P)
    (su : Shift x u a (a+u)) (sv : Shift x v (a-d) (a+v))
    (pv : P < v) (vq : v < Q) (uq : u < Q) (uh : 2*P-d < 2*u) :
    u = v := by
  have sub : Shift x v a (a+v) := sv.restrict (by omega) (by omega)
  rcases lt_trichotomy u v with uv|eq|vu
  · obtain ⟨r,y,hy,rp,len,same⟩ :=
      cr v (a-d) (a+v) pv vq (by omega) sv
    have pos := hy.pos
    have vh : v < 2*P-d := by
      by_contra! le
      apply hole r pos (by omega)
      intro i hi hi'
      exact same.periodEq hy (by omega) (by omega) rfl
    rcases lt_trichotomy r u with ru|ru|ur
    · have h : MatchOn x y a (a+v) :=
        fun i hi hi' => same i (by omega) hi'
      exact (two_squares g bp (by omega) su sub uv vq hy ru (by omega) h).elim
    · exfalso
      apply hole u (by omega) uq
      intro i hi hi'
      by_cases h : a ≤ i
      · exact su i h (by omega)
      · exact same.periodEq hy (by omega) (by omega) (by omega)
    · exact (switch_up g bp (by omega) hy same su sv ur (by omega)
        vq (by omega) (by omega)).elim
  · exact eq
  · obtain ⟨r,y,hy,rp,len,same⟩ :=
      cr u a (a+u) (by omega) uq (by omega) su
    exact (two_squares g bp (by omega) sub su vu uq hy (by omega)
      (by omega) same).elim

theorem big_center (g : Gap x Q B) (cr : Cross x P Q)
    (bp : 0 < B) (big : 100*B < P) (hole : Hole x Q t)
    (lags : Lags x P Q t b) : Q-2*P < b := by
  by_contra! le
  obtain ⟨v, vp, vq, vh, s⟩ := lags (2*P) (by omega) (by omega)
  have pv : P < v := by omega
  let a := t-2*P
  have ha : a = t-2*P := rfl
  have all (N : ℕ) (hn : (N : ℤ) < P) :
      Shift x v a (a+v+1+(N : ℤ)) := by
    induction N with
    | zero =>
      exact s.restrict (by omega) (by omega)
    | succ N ih =>
      have prior := ih (by omega)
      let d : ℤ := (N : ℤ)+1
      have hd : d = (N : ℤ)+1 := rfl
      obtain ⟨u, _, uq, uh, su⟩ := lags (2*P-d) (by omega) (by omega)
      have su' : Shift x u (a+d) (a+d+u) := su.restrict (by omega) (by omega)
      have sv' : Shift x v (a+d-d) (a+d+v) :=
        prior.restrict (by omega) (by omega)
      have eq := switch_unique g cr bp big hole (by omega) (by omega)
        (by omega) su' sv' pv vq uq uh
      subst u
      intro i hi hi'
      by_cases h : i < a+d
      · exact prior i hi (by omega)
      · exact su i (by omega) (by omega)
  have result := all (P-1).toNat (by omega)
  exact cr.short (a := a) pv vq (by omega) (result.restrict (by omega) (by omega))

theorem long_at_start (g : Gap x Q B) (cr : Cross x P Q) (bp : 0 < B)
    (big : 100*B < P) (root : Root y P) (run : MatchOn x y a (a+3*P))
    (left : x (a-1) ≠ x (a+P-1)) (kp : 0 < k) (km : 5*k ≤ 2*P)
    (wp : 2*P ≤ w) (wq : w < Q) (s : Shift x w (a-k) (a-k+w+1)) : False := by
  obtain ⟨r,z,hz,rp,_,same⟩ :=
    cr w (a-k) (a-k+w+1) (by omega) wq (by omega) s
  have rpos := hz.pos
  have lt : r < P := by
    by_contra! le
    exact left (same.periodEq hz (by omega) (by omega) (by omega))
  let T := 2*P-k
  have et : T = 2*P-k := rfl
  by_cases h : r ≤ T-P
  · apply root.prim a r rpos lt
    intro i hi hi'
    have f : x i = x (i+r) := same.periodEq hz (by omega) (by omega) rfl
    exact (run i hi (by omega)).symm.trans
      (f.trans (run (i+r) (by omega) (by omega)))
  · have lag : Shift x (P-r) (a+r) (a+T) := by
      intro i hi hi'
      have f : x (i-r) = x i := same.periodEq hz (by omega) (by omega) (by omega)
      have e : x (i-r) = x (i+(P-r)) :=
        run.periodEq root (by omega) (by omega) (by omega)
      exact f.symm.trans e
    have := g (P-r) (a+r) (a+T) (by omega) (by omega) lag
    omega

theorem middle_at_start (g : Gap x Q B) (bp : 0 < B) (big : 100*B < P)
    (root : Root y P) (run : MatchOn x y a (a+3*P))
    (kp : 0 < k) (km : 5*k ≤ 2*P) (pw : P < w) (wp : w < 2*P)
    (wq : w < Q) (s : Shift x w (a-k) (a-k+w+1)) : False := by
  have eq (i : ℤ) (hi : a ≤ i) (hi' : i < a-k+w+1) (fit : i+w < a+3*P) :
      x i = x (i+(w-P)) := by
    have e : x (i+(w-P)) = x (i+w) :=
      run.periodEq root (by omega) fit (by omega)
    exact (s i (by omega) hi').trans e.symm
  by_cases h : k-1 ≤ w-P
  · apply root.prim a (w-P) (by omega) (by omega)
    intro i hi hi'
    exact (run i hi (by omega)).symm.trans
      ((eq i hi (by omega) (by omega)).trans (run (i+(w-P)) (by omega) (by omega)))
  · have lag : Shift x (w-P) a (a-k+w+1) := by
      intro i hi hi'
      exact eq i hi hi' (by omega)
    have := g (w-P) a (a-k+w+1) (by omega) (by omega) lag
    omega

theorem lag_at_start (g : Gap x Q B) (cr : Cross x P Q)
    (bp : 0 < B) (big : 100*B < P) (pq : P < Q) (root : Root y P)
    (run : MatchOn x y a (a+3*P)) (left : x (a-1) ≠ x (a+P-1))
    (kp : 0 < k) (km : 5*k ≤ 2*P) (wp : 0 < w) (wq : w < Q)
    (s : Shift x w (a-k) (a-k+w+1)) : 3*w ≤ 2*P+k+B := by
  have lt : w < P := by
    by_contra! pw
    rcases lt_or_eq_of_le pw with h|h
    · by_cases wlarge : 2*P ≤ w
      · exact long_at_start g cr bp big root run left kp km wlarge wq s
      · exact middle_at_start g bp big root run kp km h (by omega) wq s
    · exact left (s.atEq (by omega) (by omega) (by omega))
  have lag : Shift x (P-w) (a+w) (a-k+2*w+1) := by
    intro i hi hi'
    have f : x (i-w) = x i := s.atEq (by omega) (by omega) (by omega)
    have e : x (i-w) = x (i+(P-w)) :=
      run.periodEq root (by omega) (by omega) (by omega)
    exact f.symm.trans e
  have := g (P-w) (a+w) (a-k+2*w+1) (by omega) (by omega) lag
  omega

theorem near_lags (g : Gap x Q B) (big : 100*B < P) (bp : 0 < B)
    (kp : 2 ≤ k) (up : 0 < u) (uq : u < Q) (vp : 0 < v) (vq : v < Q)
    (low₁ : P+k ≤ 2*u) (low₂ : P+k ≤ 2*v)
    (hi₁ : 3*u ≤ 2*P+k+B) (hi₂ : 3*v ≤ 2*P+k+B)
    (s : Shift x u a (a+u)) (s' : Shift x v a (a+v)) : u = v := by
  rcases lt_trichotomy u v with h|h|h
  · have := g.two s s' up h vq
    omega
  · exact h
  · have := g.two s' s vp h uq
    omega

theorem last_switch (g : Gap x Q B) (cr : Cross x P Q) (bp : 0 < B)
    (big : 100*B < P) (ratio : 5*P < 2*Q)
    (root : Root y P) (run : MatchOn x y a (a+3*P))
    (left : x (a-1) ≠ x (a+P-1)) (zp : 0 ≤ z) (zg : z < Q-2*P)
    (lags : Lags x P Q (a+P+z) P) : False := by
  have obtainLag (k : ℤ) (kp : 1 ≤ k) (km : 5*k ≤ 2*P) (kg : z+k ≤ Q-2*P) :
      ∃ w, 0 < w ∧ w < Q ∧ P+z+k < 2*w ∧ 3*w ≤ 2*P+k+B ∧
        Shift x w (a-k) (a-k+w+1) := by
    obtain ⟨w,wp,wq,low,s⟩ := lags (P+z+k) (by omega) (by omega)
    have s' : Shift x w (a-k) (a-k+w+1) := s.restrict (by omega) (by omega)
    exact ⟨w,wp,wq,low,lag_at_start g cr bp big (by omega) root run left kp km wp wq s',s'⟩
  obtain ⟨v,vp,vq,low,hi,sv⟩ := obtainLag 1 (by omega) (by omega) (by omega)
  have extend (N : ℕ) (hm : 5*((N : ℤ)+1) ≤ 2*P)
      (hg : z+((N : ℤ)+1) ≤ Q-2*P) :
      P+z+((N : ℤ)+1) < 2*v ∧
      Shift x v (a-((N : ℤ)+1)) (a-((N : ℤ)+1)+v+1) := by
    induction N with
    | zero =>
      exact ⟨by omega, sv.restrict (by omega) (by omega)⟩
    | succ N ih =>
      obtain ⟨old,prior⟩ := ih (by omega) (by omega)
      let k := (N : ℤ)+2
      have hk : k = (N : ℤ)+2 := rfl
      obtain ⟨u,up,uq,low',hi',su⟩ := obtainLag k (by omega) (by omega) (by omega)
      have s₁ : Shift x u (a-k+1) (a-k+1+u) := su.restrict (by omega) (by omega)
      have s₂ : Shift x v (a-k+1) (a-k+1+v) := prior.restrict (by omega) (by omega)
      have eq := near_lags g big bp (by omega : 2 ≤ k) up uq vp vq
        (by omega) (by omega) hi' (by omega) s₁ s₂
      subst u
      exact ⟨by omega,su.restrict (by omega) (by omega)⟩
  have h := extend (2*v-P-z-1).toNat (by omega) (by omega)
  have := h.1
  omega

private structure Center (x : Line) (P Q t b : ℤ) : Prop where
  le : b ≤ P
  apart : P < 2*b → b < P → 9*(P+b) < 5*Q
  atMax : b = P → ∃ a z y, t = a+P+z ∧ 0 ≤ z ∧ z < P ∧ Root y P ∧
    MatchOn x y a (a+3*P) ∧ x (a-1) ≠ x (a+P-1)

theorem exclude_hole (g : Gap x Q B) (cr : Cross x P Q)
    (circle : Root x Q) (bp : 0 < B) (big : 100*B < P) (ratio : 5*P < 2*Q)
    (hole : Hole x Q t) (center : Center x P Q t b) (lags : Lags x P Q t b) :
    False := by
  have high := big_center g cr bp big hole lags
  have eq : b = P := by
    have le := center.le
    by_contra ne
    have := center.apart (by omega) (by omega)
    omega
  obtain ⟨a,z,y,et,zp,zz,root,run,left⟩ := center.atMax eq
  have zg : z < Q-2*P := by
    by_contra! bad
    apply hole (Q-P) (by omega) (by omega)
    intro i hi hi'
    have e : x (i+(Q-P)) = x (i+Q) :=
      run.periodEq root (by omega) (by omega) (by omega)
    exact (circle.step i).trans e.symm
  rw [eq,et] at lags
  exact last_switch g cr bp big ratio root run left zp zg lags
private def Discrepancies (x : Line) (P Q : ℤ) : Prop :=
  ∀ v a b, P < v → v < Q → a+v ≤ b → Shift x v a b →
    x b ≠ x (b+v) → ∃ r y, Root y r ∧ r ≤ P ∧ b-a < 3*r ∧ MatchOn x y a b

theorem crossing (g : Gap x Q B) (mismatch : Discrepancies x P Q)
    (pp : 0 < P) : Cross x P Q := by
  intro v a b pv vq len s
  by_contra bad
  have all (N : ℕ) : Shift x v a (b+(N : ℤ)) := by
    induction N with
    | zero => exact s.restrict (by omega) (by omega)
    | succ N ih =>
      intro i hi hi'
      by_cases lt : i < b+(N : ℤ)
      · exact ih i hi lt
      have ei : i = b+(N : ℤ) := by omega
      subst i
      by_contra ne
      obtain ⟨r,y,hy,rp,num,same⟩ :=
        mismatch v a (b+(N : ℤ)) pv vq (by omega) ih ne
      exact bad ⟨r,y,hy,rp,by omega,fun j hj hj' => same j hj (by omega)⟩
  have := g v a _ (by omega) vq (all (2*v+B+1).toNat)
  omega
private def First (w : Line) (t h : ℤ) : Prop :=
  ∀ p : ℤ, 0 < p → ¬ Shift w p (t-h-p) (t-p)
private def SquareAt (w : Line) (t : ℤ) : Prop :=
  ∃ p : ℤ, 0 < p ∧ Shift w p (t-2*p) (t-p)
private def CenterCap (x : Line) (Q t b : ℤ) : Prop :=
  ∀ p : ℤ, 0 < p → p < Q → Shift x p (t-p) t → p ≤ b
variable {W : Line} {h f : ℤ}

theorem First.short (first : First W t h) (pos : 0 < f)
    (s : Shift W f (t-2*f) (t-f)) : f < h := by
  by_contra! ge
  exact first f pos (s.restrict (by omega) (by omega))

theorem from_support (circle : Root x Q) (hole : Hole x Q t)
    (cap : CenterCap x Q t b) (known : MatchOn W x (t-Q-m) t)
    (s : Shift W f (t-2*f) (t-f)) (fp : 0 < f) (fq : f < Q) (mp : 0 ≤ m) :
    m < Q-f ∧ Q-f ≤ b := by
  have far : Q+m < 2*f := by
    by_contra! le
    apply hole f fp fq
    intro i hi hi'
    exact (known i (by omega) (by omega)).symm.trans
      ((s i hi hi').trans (known (i+f) (by omega) (by omega)))
  have cen : Shift x (Q-f) (t-(Q-f)-m) t := by
    intro i hi hi'
    have h₁ : W (i-f) = W i := s.atEq (by omega) (by omega) (by omega)
    have h₂ : x (i-f) = x (i+(Q-f)) := circle.eq (by omega)
    exact (known i (by omega) hi').symm.trans
      (h₁.symm.trans ((known (i-f) (by omega) (by omega)).trans h₂))
  constructor
  · by_contra! ge
    exact hole (Q-f) (by omega) (by omega) (cen.restrict (by omega) (by omega))
  · exact cap (Q-f) (by omega) (by omega) (cen.restrict (by omega) (by omega))

theorem cannot_match (circle : Root x Q) (hole : Hole x Q t)
    (cap : CenterCap x Q t b) (first : First W t h)
    (bh : b < h) (hq : h ≤ Q-b) (bn : 0 ≤ b) (sq : SquareAt W t)
    (sq' : SquareAt W (t+Q)) (full : MatchOn W x (t-h) (t-h+2*Q)) :
    False := by
  have qp := circle.pos
  obtain ⟨f,fp,s⟩ := sq'
  rcases lt_trichotomy f Q with lt|eq|gt
  · let V : Line := fun i => W (i+Q)
    have known : MatchOn V x (t-Q-h) t := by
      intro i hi hi'
      exact (full (i+Q) (by omega) (by omega)).trans (circle.step i).symm
    have s' : Shift V f (t-2*f) (t-f) := by
      intro i hi hi'
      show W (i+Q) = W (i+f+Q)
      exact s.atEq (by omega) (by omega) (by omega)
    have h₁ := from_support circle hole cap known s' fp lt (by omega)
    omega
  · subst f
    have known : MatchOn W x (t-Q-0) t := by
      intro i hi hi'
      exact (s i (by omega) (by omega)).trans
        ((full (i+Q) (by omega) (by omega)).trans (circle.step i).symm)
    obtain ⟨e,ep,se⟩ := sq
    have low := first.short ep se
    have h₁ := from_support circle hole cap known se ep (by omega) (by omega)
    omega
  · apply first (f-Q) (by omega)
    intro i hi hi'
    have h₁ := s i (by omega) (by omega)
    have h₂ : x (i+(f-Q)) = x (i+f) := circle.eq (by omega)
    exact h₁.trans ((full (i+f) (by omega) (by omega)).trans
      (h₂.symm.trans (full (i+(f-Q)) (by omega) (by omega)).symm))
private def FirstMismatch (W x : Line) (Q t h : ℤ) : Prop :=
  ∀ j : ℤ, t ≤ j → j < t-h+2*Q → MatchOn W x (t-h) j → W j ≠ x j →
    ∃ p : ℤ, 0 < p ∧ j-(t-h) < 3*p ∧
      (Shift W p (j-3*p) (j-p) ∨ (p < h ∧ p < Q ∧ Shift x p (j-3*p) (j-p)))

theorem lag_of_mismatch (hole : Hole x Q t) (first : First W t h)
    (_p0 : 0 < h) (jt : t ≤ j) (jq : j < t-h+2*Q)
    (known : MatchOn W x (t-h) j) (pp : 0 < p) (size : j-(t-h) < 3*p)
    (choice : Shift W p (j-3*p) (j-p) ∨ (p < h ∧ p < Q ∧ Shift x p (j-3*p) (j-p))) :
    Lag x Q t h p := by
  have claim : 2*p < j-(t-h) ∧ Shift x p (t-h) (j-p) := by
    rcases choice with sw|⟨ph,pq,sx⟩
    · constructor
      · by_contra! le
        exact first p pp (sw.restrict (by omega) (by omega))
      · intro i hi hi'
        exact (known i hi (by omega)).symm.trans
          ((sw i (by omega) hi').trans (known (i+p) (by omega) (by omega)))
    · have late : p < j-t := by
        by_contra! le
        exact hole p pp pq (sx.restrict (by omega) (by omega))
      exact ⟨by omega,sx.restrict (by omega) (by omega)⟩
  obtain ⟨long,s⟩ := claim
  have pq : p < Q := by omega
  have hp : h < 2*p := by
    by_contra! le
    exact hole p pp pq (s.restrict (by omega) (by omega))
  exact ⟨pp,pq,hp,s.restrict (by omega) (by omega)⟩
private def Observations (x : Line) (P Q t b : ℤ) : Prop :=
  ∀ h, P < h → h ≤ Q-b → ∃ W : Line, First W t h ∧ MatchOn W x (t-h) t ∧
    SquareAt W t ∧ SquareAt W (t+Q) ∧ FirstMismatch W x Q t h

theorem first_lags (circle : Root x Q) (hole : Hole x Q t)
    (cap : CenterCap x Q t b) (bn : 0 ≤ b) (bp : b ≤ P)
    (obs : Observations x P Q t b) : Lags x P Q t b := by
  intro h ph hq
  obtain ⟨W,first,initial,sq,sq',mm⟩ := obs h ph hq
  by_contra bad
  have all (N : ℕ) (bound : t+(N : ℤ) ≤ t-h+2*Q) :
      MatchOn W x (t-h) (t+(N : ℤ)) := by
    induction N with
    | zero =>
      intro i hi hi'
      exact initial i hi (by omega)
    | succ N ih =>
      have prev := ih (by omega)
      intro i hi hi'
      by_cases lt : i < t+(N : ℤ)
      · exact prev i hi lt
      have ei : i = t+(N : ℤ) := by omega
      subst i
      by_contra ne
      obtain ⟨p,pp,size,choice⟩ := mm (t+(N : ℤ)) (by omega) (by omega) prev ne
      exact bad ⟨p,lag_of_mismatch hole first (by omega) (by omega)
        (by omega : t+(N : ℤ) < t-h+2*Q) prev pp size choice⟩
  have full := all (2*Q-h).toNat (by omega)
  exact cannot_match circle hole cap first (by omega) hq bn sq sq'
    (fun i hi hi' => full i hi (by omega))

theorem observed_holeless (circle : Root x Q) (bp : 0 < B) (big : 100*B < P)
    (ratio : 5*P < 2*Q) (gap : Gap x Q B) (mm : Discrepancies x P Q)
    (input : ∀ t, Hole x Q t → ∃ b, 0 ≤ b ∧ CenterCap x Q t b ∧
      Center x P Q t b ∧ Observations x P Q t b) :
    ∀ t, ∃ p : ℤ, 0 < p ∧ p < Q ∧ Shift x p (t-2*p) (t-p) := by
  intro t
  by_contra bad
  have hole : Hole x Q t := fun p pp pq s => bad ⟨p,pp,pq,s⟩
  obtain ⟨b,bn,cap,center,obs⟩ := input t hole
  have lags := first_lags circle hole cap bn center.le obs
  exact exclude_hole gap (crossing gap mm (by omega)) circle bp big ratio
    hole center lags
end CurlingAudit
end

section
section Centers
open CurlingAudit
variable {x y : Line} {a b c d h j i l r p q t u K Q P B M : ℤ}
lemma MinCyc.audit (g : MinCyc x Q) : Root x Q := by
  refine ⟨g.1,g.2.1,?_⟩
  intro a d pos lt shift
  exact g.2.2 d pos lt (g.2.1.allShift g.1 shift)
lemma Circle.auditGap (g : Circle x Q B M) : Gap x Q B := by
  intro d a b pos lt w
  have pat : Pat x a (b+d) d := fun i lo hi => w i lo (by omega)
  have := g.gap pos lt pat
  omega
lemma Cap.discrepancies (cap : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ P) : Discrepancies x P Q := by
  intro v a b pv vq len pat ne
  have tail : Tail x x b (b+v) (b-a) := by
    intro i lo hi
    rw [show b+v+i = b+i+v by omega]
    exact pat _ (by omega) (by omega)
  obtain ⟨t,p,side,hit,lt,cu,size⟩ := g.diverge tail (by omega) ne
  obtain ⟨y,pr,same⟩ := cu.root
  have le := cap.upper _ _ hit lt cu
  rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨p,y,pr.audit,le,size,same.sub (by omega) le_rfl⟩
  · refine ⟨p,offset y v,?_,le,size,?_⟩
    · refine ⟨pr.1,?_,?_⟩
      · intro i
        change y (v+i) = y (v+(i+p))
        rw [← add_assoc]
        exact pr.2.1 _
      · intro c d pos dp w
        have u : Pat (offset y v) c (c+p+d) d := fun i lo hi => w i lo (by omega)
        exact pr.forbid pos dp (offset_pat.mp u) (by omega)
    · intro i lo hi
      change x i = y (v+i)
      rw [pat i lo hi,add_comm v i]
      exact same _ (by omega) (by omega)
lemma auditNoSq (hole : Hole x Q t) (lt : p < Q) (w : SqAt x t p) : False :=
  hole p w.1 lt (fun i lo hi => w.2 i lo (by omega))
lemma auditFar (hole : Hole x Q t) (lt : p < Q) (w : CuAt x i p) (after : t ≤ i) :
    t+p < i := by
  by_contra! bad
  exact auditNoSq hole lt (w.square (by omega) after)
lemma LeastCu.overlap (cu : LeastCu x t p) (pos : 0 < d) (small : d < 2*p)
    (run : Pat x a b d) (length : a+d+p ≤ t) (stop : t ≤ b) : d = p := by
  have tile : Pat x (t-d-p) t d := run.sub (by omega) stop
  rcases lt_trichotomy d p with lt|eq|gt
  · exact False.elim (cu.forbid pos lt tile (by omega) le_rfl (by omega))
  · exact eq
  · exact False.elim (cu.forbidAbove gt small tile (by omega) le_rfl (by omega))
lemma Run.complete (run : Run x a K p) (g : Circle x Q B M)
    (hole : Hole x Q t) (big : B < p) (_lt : p < Q)
    (lo : a+p ≤ t) (hi : t+p ≤ K) : a+3*p ≤ K := by
  have pos := run.pos
  by_contra! bad
  have tail := run.pat.tail (i:=K-p) (h:=K-p-a) (by omega) (by omega)
  rw [show K-p+p = K by omega] at tail
  obtain ⟨i,r,side,_,rq,cu,size⟩ := g.diverge tail (by omega) run.right
  rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
  · have far := auditFar hole rq cu.1 (by omega)
    have eq := cu.overlap pos (by omega) run.pat (by omega) (by omega)
    omega
  · have far := auditFar hole rq cu.1 (by omega)
    have longer : p < 2*r := by
      by_contra! short
      have sq := cu.1.square (a:=t+p) (by omega) (by omega)
      exact auditNoSq hole rq ((run.pat.tail (i:=t) (h:=p) (by omega)
        (by omega)).flip.sq sq short)
    have eq := cu.overlap pos longer run.pat (by omega) le_rfl
    subst r
    exact run.noEarlier (by omega) bad cu.1
lemma centered_circle (g : Circle x Q B M) (hole : Hole x Q t)
    (big : B < p) (lt : p < Q) (sq : Shift x p (t-p) t) :
    ∃ a K y, Departure x a K p B ∧ Circle y p B M ∧ Same x y a K ∧
      a+p ≤ t ∧ t < a+2*p := by
  have bp := g.bp
  have w : Pat x (t-p) (t+p) p := fun i l u => sq _ l (by omega)
  obtain ⟨a,K,lo,hi,run⟩ := g.prim.maximal (by omega) lt w (by omega)
  have bound : t < a+2*p := by
    by_contra! bad
    exact auditNoSq hole lt ⟨by omega,run.pat.sub (by omega) (by omega)⟩
  have dep := g.departure run big.le lt (run.complete g hole big lt (by omega) hi)
  obtain ⟨y,pr,same⟩ := dep.root
  rcases dep.lift g big lt pr same with good|⟨i,r,h⟩
  · exact ⟨a,K,y,dep,good,same,by omega,bound⟩
  · have gt := h.gt
    have st := h.lo
    have ed := h.hi
    have far := auditFar hole h.lt h.cube.1 (by omega)
    have len := dep.length
    have eq := h.cube.overlap run.pos (by omega) run.pat (by omega) (by omega)
    omega
lemma Cap.center (cap : Cap x Q P) (g : Circle x Q B M) (big : 100*B < P)
    (hole : Hole x Q t) : ∃ b, 0 ≤ b ∧ CenterCap x Q t b ∧ Center x P Q t b := by
  classical
  have bp := g.bp
  by_cases ex : ∃ n : ℕ, B < Q-n ∧ Q-n < Q ∧ Shift x (Q-n) (t-(Q-n)) t
  · let b := Q-(Nat.find ex : ℤ)
    have spec : B < b ∧ b < Q ∧ Shift x b (t-b) t := Nat.find_spec ex
    obtain ⟨bb,bq,sq⟩ := spec
    obtain ⟨a,K,y,dep,good,same,lo,hi⟩ := centered_circle g hole bb bq sq
    have le := dep.below cap bq
    refine ⟨b,by omega,?_,le,?_,?_⟩
    · intro p pos lt w
      by_contra! high
      have test : B < Q-(Q-p).toNat ∧ Q-(Q-p).toNat < Q ∧
          Shift x (Q-(Q-p).toNat) (t-(Q-(Q-p).toNat)) t := by
        rw [show Q-((Q-p).toNat:ℤ) = p by omega]
        exact ⟨by omega,lt,w⟩
      have := Nat.find_min' ex test
      dsimp [b] at high
      omega
    · intro near lt
      obtain ⟨l,v,z,other,good',same'⟩ := cap.root g (by omega)
      exact dep.apart g other good same good' same' (by omega) lt near
    · intro eq
      have len := dep.length
      refine ⟨a,t-a-P,y,by omega,by omega,by omega,?_,?_,?_⟩
      · rw [← eq]
        exact good.prim.audit
      · exact same.sub le_rfl (by omega)
      · rw [show a+P-1 = a-1+b by omega]
        exact dep.left
  · refine ⟨B,bp.le,?_,by omega,by omega,by omega⟩
    intro p pos lt w
    by_contra! high
    apply ex
    refine ⟨(Q-p).toNat,?_⟩
    rw [show Q-((Q-p).toNat:ℤ) = p by omega]
    exact ⟨high,lt,w⟩
end Centers
end

section
section ObservedWords
open CurlingAudit
variable {w x y z : Line} {Q P B M i j t p r h a b l m n d : ℤ}

private structure History (w : Line) (B M : ℤ) : Prop where
  bp : 0 < B
  pad : ∀ i, i < 0 → w i = 0
  law : ∀ i, B ≤ i → LocalRule w i B M
  support : ∀ i, B ≤ i → ∃ d, SqAt w i d
  force : ∀ i p, B ≤ i → 3*p ≤ i → CuAt w i p → 3 ≤ w i
  mark : ∀ i, B ≤ i → w i = 3 → ∃ p, 3*p ≤ i ∧ CuAt w i p
private def Block (w x : Line) (a b n : ℤ) : Prop :=
  ∀ i, 0 ≤ i → i < n → w (a+i) = x (b+i)
private def Observed (w x : Line) (Q : ℤ) : Prop :=
  ∃ a b, 0 ≤ a ∧ Block w x a b (2*Q)
private def HoleFree (x : Line) (Q : ℤ) : Prop :=
  ∀ i, ∃ p, p < Q ∧ SqAt x i p
lemma Block.rotate (bl : Block w x a b n) (nn : 0 ≤ a) (pr : MinCyc x Q)
    (bound : h+Q ≤ n) (t : ℤ) :
    ∃ u, 0 ≤ u ∧ Block w x u t h := by
  let z := (t-b)%Q
  have zp : 0 ≤ z := Int.emod_nonneg _ pr.1.ne'
  have zq : z < Q := Int.emod_lt_of_pos _ pr.1
  refine ⟨a+z,by omega,?_⟩
  intro i lo hi
  rw [add_assoc,bl _ (by omega) (by omega)]
  apply pr.2.1.translate
  rw [show t+i-(b+(z+i)) = t-b-z by omega]
  exact Int.dvd_self_sub_emod
lemma Observed.factor (obs : Observed w x Q) (pr : MinCyc x Q)
    (small : h ≤ Q) (t : ℤ) : ∃ u, 0 ≤ u ∧ Block w x u t h := by
  obtain ⟨a,b,nn,bl⟩ := obs
  exact bl.rotate nn pr (by omega) t
lemma Block.tail (bl : Block w x a b n) : Tail w x (a+n) (b+n) n := by
  intro i lo hi
  rw [add_assoc,add_assoc]
  exact bl _ (by omega) (by omega)
lemma Block.agree (bl : Block w x a b n) :
    Same (offset w (a-b)) x b (b+n) := by
  intro i lo hi
  change w (a-b+i) = x i
  have e := bl (i-b) (by omega) (by omega)
  rwa [show a+(i-b) = a-b+i by omega,show b+(i-b) = i by omega] at e
lemma History.first (f : History w B M) (g : Circle x Q B M)
    (hp : 0 < h) (occ : ∃ u, 0 ≤ u ∧ Block w x u (t-h) h) :
    ∃ s, 0 ≤ s+(t-h) ∧ First (offset w s) t h ∧ Same (offset w s) x (t-h) t := by
  classical
  have ex : ∃ a : ℕ, Block w x a (t-h) h := by
    obtain ⟨u,nn,bl⟩ := occ
    exact ⟨u.toNat,by rwa [Int.toNat_of_nonneg nn]⟩
  let a := (Nat.find ex : ℤ)
  let s := a-(t-h)
  have eq : s+(t-h) = a := by dsimp [s]; omega
  have nn : 0 ≤ a := by dsimp [a]; omega
  have bl : Block w x a (t-h) h := Nat.find_spec ex
  have same : Same (offset w s) x (t-h) t := bl.agree.sub le_rfl (by omega)
  refine ⟨s,by omega,?_,same⟩
  intro p pp shift
  have earlier : Block w x (a-p) (t-h) h := by
    intro i lo hi
    have e := shift (t-h+i-p) (by omega) (by omega)
    rw [show t-h+i-p+p = t-h+i by omega,same (t-h+i) (by omega) (by omega)] at e
    change w (s+(t-h+i-p)) = _ at e
    rwa [show s+(t-h+i-p) = a-p+i by omega] at e
  have good : 0 ≤ a-p := by
    by_contra! bad
    have e := earlier 0 le_rfl hp
    rw [add_zero,add_zero,f.pad _ bad] at e
    have := (g.law (t-h)).bounds.1
    omega
  have v : Block w x ((a-p).toNat : ℤ) (t-h) h := by rwa [Int.toNat_of_nonneg good]
  have := Nat.find_min' ex v
  dsimp [a] at good
  dsimp [a] at *
  omega
lemma History.offsetLocal (f : History w B M) (hi : B ≤ a+t) :
    LocalRule (offset w a) t B M := by
  have u := f.law _ hi
  refine ⟨u.bounds,?_,?_⟩
  · intro high
    obtain ⟨p,pow,le⟩ := u.high high
    refine ⟨p,⟨pow.1,offset_pat.mpr ?_⟩,le⟩
    rw [show a+(t-offset w a t*p) = a+t-w (a+t)*p by change a+(t-w (a+t)*p) = _; omega]
    exact pow.2
  · intro r p hr le pow
    have v := offset_pat.mp pow.2
    rw [show a+(t-r*p) = a+t-r*p by omega] at v
    exact u.lower r p hr le ⟨pow.1,v⟩
lemma History.offsetSquare (f : History w B M) (hi : B ≤ a+t) :
    SquareAt (offset w a) t := by
  obtain ⟨d,sq⟩ := f.support _ hi
  have u : SqAt (offset w a) t d := offset_square.mpr sq
  exact ⟨d,u.1,fun i lo up => u.2 i lo (by omega)⟩
lemma History.differ (f : History w B M) (g : Circle x Q B M)
    (start : 0 ≤ a+b) (late : B ≤ j-b) (short : j-b < 3*Q)
    (same : Same (offset w a) x b j) (ne : offset w a j ≠ x j) :
    (∃ p, 3*p ≤ a+j ∧ CuAt (offset w a) j p ∧ j-b < 3*p) ∨
      (x j = 3 ∧ ∀ p, CuAt x j p → j-b < 3*p) := by
  have gen : B ≤ a+j := by omega
  have tail := same.tail (i:=j) (h:=j-b) (by omega) le_rfl
  rcases (f.offsetLocal gen).mismatch (g.localRule _) (tail.sub late) ne with
      ⟨hit,low⟩|⟨low,hit⟩
  · obtain ⟨p,fit,cu⟩ := f.mark _ gen hit
    have cube : CuAt (offset w a) j p := offset_cube.mpr cu
    left
    refine ⟨p,fit,cube,?_⟩
    by_contra! bad
    exact g.ban (by omega) low (tail.cube cube bad)
  · right
    refine ⟨hit,?_⟩
    intro p cu
    by_contra! bad
    have forced := f.force _ _ gen (by omega : 3*p ≤ a+j)
      (offset_cube.mp (tail.flip.cube cu bad))
    change w (a+j) = 2 at low
    omega
lemma History.observations (f : History w B M) (obs : Observed w x Q)
    (g : Circle x Q B M) (cap : Cap x Q P) (big : B ≤ P)
    (bn : 0 ≤ b) (t : ℤ) : Observations x P Q t b := by
  intro h ph hq
  have pos := g.bp
  have qp := g.prim.1
  obtain ⟨a,nn,first,same⟩ := f.first g (t:=t) (by omega : 0 < h)
    (obs.factor g.prim (by omega) _)
  refine ⟨offset w a,first,same,f.offsetSquare (by omega),
    f.offsetSquare (by omega),?_⟩
  intro j early late known ne
  rcases f.differ g nn (by omega) (by omega) known ne with ⟨p,_,cu,size⟩|⟨hit,no⟩
  · exact ⟨p,cu.1,size,Or.inl (fun i lo hi => cu.2 i lo (by omega))⟩
  · obtain ⟨p,lt,cu⟩ := g.least hit
    have le := cap.upper _ _ hit lt cu
    exact ⟨p,cu.1.1,no _ cu.1,Or.inr ⟨by omega,lt,
      fun i lo hi => cu.1.2 i lo (by omega)⟩⟩

theorem History.holeless (f : History w B M) (obs : Observed w x Q)
    (g : Circle x Q B M) (cap : Cap x Q P) (big : 100*B < P) :
    HoleFree x Q := by
  have bp := g.bp
  have free := observed_holeless g.prim.audit bp big (cap.ratio g (by omega))
    g.auditGap (cap.discrepancies g (by omega)) (by
      intro t hole
      obtain ⟨b,bn,cap',center⟩ := cap.center g big hole
      exact ⟨b,bn,cap',center,f.observations obs g cap (by omega) bn t⟩)
  intro i
  obtain ⟨p,pos,lt,shift⟩ := free i
  exact ⟨p,lt,pos,fun j lo hi => shift j lo (by omega)⟩
end ObservedWords
end

section
section Promotion
variable {w x y : Line} {Q R B M a b h n p : ℤ}
private def Earliest (w x : Line) (a Q : ℤ) : Prop :=
  ∀ v u, 0 ≤ v → v < a → ¬ Block w x v u (2*Q)
lemma Observed.firstSquare (obs : Observed w x Q) :
    ∃ a b, 0 ≤ a ∧ Block w x a b (2*Q) ∧ Earliest w x a Q := by
  classical
  obtain ⟨u,v,nn,bl⟩ := obs
  have ex : ∃ n : ℕ, ∃ j, Block w x n j (2*Q) :=
    ⟨u.toNat,v,by rwa [Int.toNat_of_nonneg nn]⟩
  obtain ⟨b,e⟩ := Nat.find_spec ex
  refine ⟨_,b,by omega,e,?_⟩
  intro i j nn' lt w'
  exact Nat.find_min ex (show i.toNat < Nat.find ex by omega)
    ⟨j,by rwa [Int.toNat_of_nonneg nn']⟩
lemma Earliest.external (first : Earliest w x a Q)
    (pr : MinCyc x Q) (bl : Block w x a b n) (long : 2*Q ≤ n) (short : n < 3*Q)
    (fit : 3*p ≤ a+n) (cu : CuAt (offset w (a-b)) (b+n) p)
    (outside : n < 3*p) : False := by
  have pp := cu.1
  have qp := pr.1
  by_cases le : n ≤ 2*p
  · apply first (a-p) b (by omega) (by omega)
    intro i lo hi
    have eq := cu.2 (b+i-p) (by omega) (by omega)
    rw [show b+i-p+p = b+i by omega] at eq
    change w (a-b+(b+i-p)) = w (a-b+(b+i)) at eq
    rw [show a-b+(b+i-p) = a-p+i by omega,show a-b+(b+i) = a+i by omega] at eq
    exact eq.trans (bl i lo (by omega))
  have pat := bl.agree.move pp (cu.2.sub (by omega) le_rfl)
  have eq : p = Q := by
    rcases lt_trichotomy p Q with small|eq|large
    · exact False.elim (pr.forbid pp small pat (by omega))
    · exact eq
    · exact False.elim (pr.forbidAbove large (by omega) pat (by omega))
  subst p
  apply first (a-1) (b-1) (by omega) (by omega)
  intro i lo hi
  by_cases zero : i = 0
  · subst i
    have e := cu.2 (b-1) (by omega) (by omega)
    change w (a-b+(b-1)) = w (a-b+(b-1+Q)) at e
    rw [show a-b+(b-1) = a-1 by omega,show a-b+(b-1+Q) = a+(Q-1) by omega] at e
    rw [add_zero,add_zero,e,bl _ (by omega) (by omega),
      show b+(Q-1) = b-1+Q by omega,← pr.2.1 _]
  rw [show a-1+i = a+(i-1) by omega,show b-1+i = b+(i-1) by omega]
  exact bl _ (by omega) (by omega)
lemma Earliest.extend (first : Earliest w x a Q) (f : History w B M)
    (g : Circle x Q B M) (nn : 0 ≤ a) (bl : Block w x a b n)
    (long : 2*Q ≤ n) (short : n < 3*Q) : Block w x a b (n+1) := by
  intro i lo hi
  by_cases old : i < n
  · exact bl _ lo old
  have eq : i = n := by omega
  subst i
  by_contra ne
  have bq := g.bq
  have qp := g.prim.1
  have diff : offset w (a-b) (b+n) ≠ x (b+n) := by
    change w (a-b+(b+n)) ≠ _
    rwa [show a-b+(b+n) = a+n by omega]
  rcases f.differ g (by omega : 0 ≤ a-b+b) (by omega) (by omega) bl.agree diff with
      ⟨p,fit,cu,size⟩|⟨hit,forbid⟩
  · exact first.external g.prim bl long short (by omega) cu (by omega)
  · obtain ⟨p,lt,cu⟩ := (g.law _).mark hit
    have := g.cubeSmall lt cu
    have := forbid _ cu
    omega

theorem Observed.promote (obs : Observed w x Q) (f : History w B M)
    (g : Circle x Q B M) : ∃ a b, 0 ≤ a ∧ Block w x a b (3*Q) := by
  obtain ⟨a,b,nn,bl,first⟩ := obs.firstSquare
  have qp := g.prim.1
  have all (k : ℕ) (le : k ≤ Q) : Block w x a b (2*Q+k) := by
    induction k with
    | zero => simpa using bl
    | succ k ih =>
      rw [Int.natCast_succ,← add_assoc]
      exact first.extend f g nn (ih (by omega)) (by omega) (by omega)
  refine ⟨a,b,nn,?_⟩
  have h := all Q.toNat (by omega)
  rwa [show 2*Q+(Q.toNat:ℤ) = 3*Q by omega] at h
private def Inside (x y : Line) (R : ℤ) : Prop := ∃ a, Same x y a (a+2*R)
private def Cubed (x y : Line) (R : ℤ) : Prop := ∃ a, Same x y a (a+3*R)
lemma Cubed.inside (h : Cubed x y R) (pos : 0 < R) : Inside x y R := by
  obtain ⟨a,e⟩ := h
  exact ⟨a,e.sub le_rfl (by omega)⟩
lemma Observed.subsquare (obs : Observed w x Q) (f : History w B M)
    (g : Circle x Q B M) (small : R < Q) (sub : Inside x y R) :
    Observed w y R := by
  obtain ⟨a,b,nn,bl⟩ := obs.promote f g
  obtain ⟨t,e⟩ := sub
  obtain ⟨u,un,part⟩ := bl.rotate nn g.prim (by omega : 2*R+Q ≤ 3*Q) t
  exact ⟨u,t,un,fun i lo hi => (part i lo hi).trans (e _ (by omega) (by omega))⟩
end Promotion
end

section
section Closure
variable {w x y : Line} {Q P B M R h t p : ℤ}
lemma Cap.count (cap : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ h) (len : 3*P ≤ h) :
    Q.toNat ≤ (M-1).toNat ^ h.toNat := by
  let code : Fin Q.toNat → Fin h.toNat → Fin (M-1).toNat :=
    fun i j => ⟨(x (i.val+j.val : ℤ) - 2).toNat,by
      have := (g.law (i.val+j.val : ℤ)).bounds
      omega⟩
  have distinct (i j : Fin Q.toNat) (lt : i.val < j.val) (same : code i = code j) : False := by
    have jq := j.isLt
    apply cap.distinct g big len (d:=(j.val:ℤ)-i.val) (a:=i.val) (by omega) (by omega)
    intro u lo hi
    let v : Fin h.toNat := ⟨(u-i.val).toNat,by omega⟩
    have e := congrArg Fin.val (congrFun same v)
    change (x (i.val+v.val : ℤ)-2).toNat = (x (j.val+v.val : ℤ)-2).toNat at e
    have eq : (v.val:ℤ) = u-i.val := by dsimp [v]; omega
    rw [show (i.val+v.val : ℤ) = u by omega,
      show (j.val+v.val : ℤ) = u+(j.val-i.val) by omega] at e
    have := (g.law u).bounds
    have := (g.law (u+((j.val:ℤ)-i.val))).bounds
    omega
  have inj : Function.Injective code := by
    intro i j e
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact False.elim (distinct _ _ lt e)
    · exact Fin.ext eq
    · exact False.elim (distinct _ _ gt e.symm)
  have count := Fintype.card_le_of_injective code inj
  rwa [Fintype.card_pi_const,Fintype.card_fin,Fintype.card_fin] at count
private def cutoff (B M : ℤ) : ℤ :=
  max (100*B) (((M-1).toNat ^ (300*B).toNat : ℕ) : ℤ)
lemma cutoff_ge (B M : ℤ) : 100*B ≤ cutoff B M := le_max_left _ _
lemma Cap.large (cap : Cap x Q P) (g : Circle x Q B M) (late : cutoff B M < Q) :
    100*B < P := by
  by_contra! bad
  have bp := g.bp
  have count := cap.count g (h:=300*B) (by omega) (by omega)
  unfold cutoff at late
  omega

theorem History.closed (f : History w B M) (top : 3 ≤ M)
    (obs : Observed w x Q) (g : Circle x Q B M) (late : cutoff B M < Q) :
    HoleFree x Q := by
  obtain ⟨P,cap⟩ := g.cap top
  exact f.holeless obs g cap (cap.large g late)
lemma leastSquare (w : SqAt x t p) : ∃ d, d ≤ p ∧ Short x t d := by
  classical
  have e : ∃ n : ℕ, SqAt x t n := by
    have pos := w.1
    exact ⟨p.toNat,by rwa [Int.toNat_of_nonneg pos.le]⟩
  have sm (r : ℤ) (v : SqAt x t r) : (Nat.find e : ℤ) ≤ r := by
    have pos := v.1
    have := Nat.find_min' e (m:=r.toNat) (by rwa [Int.toNat_of_nonneg pos.le])
    omega
  exact ⟨_,sm p w,Nat.find_spec e,fun r lt v => (not_le_of_gt lt) (sm r v)⟩
end Closure
end

section
section Transport
variable {x y z : Line} {Q B M a K t c p m l r i b k : ℤ}
private def Inherited (x : Line) (Q B M t l m : ℤ) : Prop :=
  ∃ y R j, m ≤ R ∧ R < Q ∧ 5*R < 2*Q ∧ (∀ P, Cap x Q P → R ≤ P) ∧
    Circle y R B M ∧ Cubed x y R ∧ Tail x y t j l
lemma Inherited.weaken (h : Inherited x Q B M t l m) (le : b ≤ m) (sz : k ≤ l) :
    Inherited x Q B M t k b := by
  obtain ⟨y,R,j,lo,lt,ratio,cap,g,cu,tail⟩ := h
  exact ⟨y,R,j,le.trans lo,lt,ratio,cap,g,cu,tail.sub sz⟩
lemma Inherited.ofTail (h : Inherited x Q B M c l m) (tail : Tail x x t c l) :
    Inherited x Q B M t l m := by
  obtain ⟨y,R,j,lo,lt,ratio,cap,g,cu,u⟩ := h
  exact ⟨y,R,j,lo,lt,ratio,cap,g,cu,tail.trans u⟩
lemma Departure.send (dep : Departure x a K p B) (g : Circle x Q B M)
    (lt : p < Q) (good : Circle y p B M) (same : Same x y a K)
    (lo : a+l ≤ c) (hi : c ≤ K) : Inherited x Q B M c l p :=
  ⟨y,p,c,le_rfl,lt,dep.ratio g lt,fun _ cap => dep.below cap lt,
    good,⟨a,same.sub le_rfl dep.length⟩,same.tail lo hi⟩
lemma Departure.rotate (dep : Departure x a K p B) (pr : MinCyc y p)
    (same : Same x y a K) (lo : a+l ≤ c) (hi : c ≤ K) (sz : l ≤ p) :
    ∃ v, a+l ≤ v ∧ v ≤ a+2*p ∧ Tail x x c v l := by
  let v := a+l+(c-(a+l))%p
  have nn := Int.emod_nonneg (c-(a+l)) pr.1.ne'
  have sm := Int.emod_lt_of_pos (c-(a+l)) pr.1
  have len := dep.length
  have pos := pr.1
  have rel : p ∣ c-v := by
    rw [show c-v = c-(a+l)-(c-(a+l))%p by dsimp [v]; omega]
    exact Int.dvd_self_sub_emod
  have vl : a+l ≤ v := by dsimp [v]; omega
  have vh : v ≤ a+2*p := by dsimp [v]; omega
  exact ⟨v,vl,vh,(same.tail lo hi).trans
    ((pr.2.1.matchCut rel l).flip.trans (same.flip.tail vl (by omega)))⟩
lemma Departure.carry (g : Circle x Q B M) (dep : Departure x a K p B)
    (big : B < p) (lt : p < Q) (lo : a+l ≤ c) (hi : c ≤ K) (sz : l ≤ p) :
    Inherited x Q B M c l p := by
  suffices aux : ∀ n : ℕ, ∀ p a K c, Q-p ≤ n → Departure x a K p B →
      B < p → p < Q → a+l ≤ c → c ≤ K → l ≤ p → Inherited x Q B M c l p from
    aux (Q-p).toNat p a K c (by omega) dep big lt lo hi sz
  intro n
  induction n with
  | zero => intro p a K c bound _ _ lt; omega
  | succ n ih =>
    intro p a K c bound w bp pq lc ck lp
    obtain ⟨y,pr,same⟩ := w.root
    rcases w.lift g bp pq pr same with good|⟨i,r,v⟩
    · exact w.send g pq good same lc ck
    obtain ⟨j,jl,jh,tail⟩ := w.rotate pr same lc ck lp
    have gt := v.gt
    have st := v.lo
    have ed := v.hi
    obtain ⟨a',K',le,ge,dep'⟩ := g.enclose v.cube.1 (by omega) v.lt
    have h := ih r a' K' j (by omega) dep' (by omega) v.lt (by omega) (by omega) (by omega)
    exact (h.weaken gt.le le_rfl).ofTail tail
lemma CuAt.carry (cu : CuAt x i p) (g : Circle x Q B M)
    (bp : B < p) (pq : p < Q) (lo : i-3*p+l ≤ c) (hi : c ≤ i) (sz : l ≤ p) :
    Inherited x Q B M c l p := by
  obtain ⟨a,K,u,v,dep⟩ := g.enclose cu bp.le pq
  exact dep.carry g bp pq (by omega) (by omega) sz
lemma Cubed.realize (cu : Cubed x y r) (pr : MinCyc y r) (sz : l ≤ 2*r) (i : ℤ) :
    ∃ j, Tail y x i j l := by
  obtain ⟨a,same⟩ := cu
  let j := a+2*r+(i-(a+2*r))%r
  have nn := Int.emod_nonneg (i-(a+2*r)) pr.1.ne'
  have sm := Int.emod_lt_of_pos (i-(a+2*r)) pr.1
  have rel : r ∣ i-j := by
    rw [show i-j = i-(a+2*r)-(i-(a+2*r))%r by dsimp [j]; omega]
    exact Int.dvd_self_sub_emod
  exact ⟨j,(pr.2.1.matchCut rel l).flip.trans
    (same.flip.tail (by dsimp [j]; omega) (by dsimp [j]; omega))⟩
end Transport
end

section
section LastGapBase
variable {x y : Line} {d Q B M p v a b t l k K r m u : ℤ}
private def NoTwo (x : Line) (a b : ℤ) : Prop := ∀ i, a ≤ i → i < b → x i ≠ 2
lemma NoTwo.sub (v : NoTwo x a b) (lo : a ≤ l) (hi : u ≤ b) : NoTwo x l u :=
  fun i left right => v i (lo.trans left) (lt_of_lt_of_le right hi)
lemma NoTwo.extend (v : NoTwo x (t-p) b) (pos : 0 < p)
    (pat : Pat x a t p) (endLe : t ≤ b) : NoTwo x a b := by
  suffices aux : ∀ n : ℕ, ∀ i, a ≤ i → i < b → t-p-i ≤ n → x i ≠ 2 from
    fun i lo hi => aux (t-p-i).toNat i lo hi (by omega)
  intro n
  induction n with
  | zero => intro i lo hi le; exact v i (by omega) hi
  | succ n ih =>
    intro i lo hi le
    by_cases late : t-p ≤ i
    · exact v i late hi
    rw [pat i lo (by omega)]
    exact ih _ (by omega) (by omega) (by omega)
end LastGapBase
end

section
section Terminal
variable {x y : Line} {Q B M d p a K b t i r s : ℤ}
lemma offset_power : Power (offset x a) i r p ↔ Power x (a+i) r p := by
  unfold Power
  rw [offset_pat,show a+(i-r*p) = a+i-r*p by omega]
end Terminal
end

section
section ChronologicalLift

/- The recurrence after a finite initial segment -/

private structure Actual (w : Line) (B M : ℤ) : Prop extends History w B M where
  top : 3 ≤ M
  strong : ∀ i r p, B ≤ i → 3 ≤ r → r*p ≤ i → Power w i r p → r ≤ w i
  windows : ∀ i, 2*B ≤ i → Window w i B M
variable {w x : Line} {a t B M p q d i j c l k h : ℤ}
lemma Actual.least (A : Actual w B M) (late : B ≤ i) (hit : w i = 3) :
    ∃ r, 3*r ≤ i ∧ LeastCu w i r := by
  obtain ⟨p,fit,cu⟩ := A.mark i late hit
  obtain ⟨r,le,least⟩ := leastCube cu
  exact ⟨r,by omega,least⟩

private structure ContainsWord (w : Line) (c l t p : ℤ) : Prop where
  hit : w t = 3
  cube : LeastCu w t p
  fit : 3*p ≤ t
  long : l ≤ p
  part : ∃ j, t-3*p+l ≤ j ∧ j ≤ t ∧ Tail w w c j l
lemma ContainsWord.rotate (h : ContainsWord w c l t p) :
    ∃ j, t-3*p+l ≤ j ∧ j ≤ t-p ∧ Tail w w c j l := by
  obtain ⟨j,lo,hi,copy⟩ := h.part
  by_cases early : j ≤ t-p
  · exact ⟨j,lo,early,copy⟩
  have size := h.long
  have v := h.cube.1.2.tail (i:=j-p) (h:=l) (by omega) (by omega)
  rw [sub_add_cancel] at v
  exact ⟨j-p,by omega,by omega,copy.trans v.flip⟩
lemma Actual.earliest_root (A : Actual w B M) (big : B < l)
    (u : ContainsWord w c l t p)
    (first : ∀ i r, i < t → ¬ ContainsWord w c l i r) :
    ∃ y, Circle y p B M ∧ Same w y (t-3*p) t := by
  have len := u.long
  have fit := u.fit
  have bp := A.bp
  obtain ⟨y,pr,same⟩ := u.cube.root
  refine ⟨y,makeCircle A.bp (by omega) (by have := A.top; omega : 2 ≤ M)
    pr same ?_,same⟩
  intro i lo hi
  have law := A.law i (by omega)
  refine ⟨law.bounds,fun r d hr _ bound pow => A.strong i r d
    (by omega) hr (by omega) pow,?_,law.high,A.windows i (by omega)⟩
  intro hit
  obtain ⟨r,rfit,least⟩ := A.least (by omega : B ≤ i) hit
  by_cases small : r < p
  · exact ⟨r,small,least.1⟩
  obtain ⟨j,left,right,copy⟩ := u.rotate
  exact False.elim (first i r hi ⟨hit,least,rfit,by omega,j,by omega,by omega,copy⟩)

theorem Actual.lift (A : Actual w B M) (big : B < l)
    (u : ContainsWord w c l t p) :
    ∃ y r i j, i ≤ t ∧ w i = 3 ∧ 3*r ≤ i ∧ LeastCu w i r ∧ l ≤ r ∧
      Circle y r B M ∧ Observed w y r ∧ Tail w y c j l := by
  classical
  have fit := u.fit
  have pos := u.cube.1.1
  have ex : ∃ n : ℕ, ∃ r, ContainsWord w c l n r :=
    ⟨t.toNat,p,by rwa [Int.toNat_of_nonneg (by omega : 0 ≤ t)]⟩
  obtain ⟨r,v⟩ := Nat.find_spec ex
  have low := Nat.find_min' ex (m:=t.toNat)
    ⟨p,by rwa [Int.toNat_of_nonneg (by omega : 0 ≤ t)]⟩
  have first (i q : ℤ) (lt : i < Nat.find ex) (other : ContainsWord w c l i q) :
      False := by
    have start := other.fit
    have qp := other.cube.1.1
    exact Nat.find_min ex (show i.toNat < Nat.find ex by omega)
      ⟨q,by rwa [Int.toNat_of_nonneg (by omega : 0 ≤ i)]⟩
  obtain ⟨y,g,e⟩ := A.earliest_root big v first
  obtain ⟨j,lo,hi,tail⟩ := v.part
  have st := v.fit
  have rp := g.prim.1
  exact ⟨y,r,_,j,by omega,v.hit,st,v.cube,v.long,g,
    ⟨(Nat.find ex:ℤ)-3*r,(Nat.find ex:ℤ)-3*r,by omega,
      fun _ l u => e _ (by omega) (by omega)⟩,tail.trans (e.tail lo hi)⟩
lemma Actual.expose (A : Actual w B M) (tail : Tail w w i j h)
    (big : B ≤ h) (lo : h ≤ i) (hi : h ≤ j) (ne : w i ≠ w j) :
    ∃ a p, (a = i ∨ a = j) ∧ w a = 3 ∧ 3*p ≤ a ∧ LeastCu w a p ∧ h < 3*p := by
  rcases (A.law i (by omega)).mismatch (A.law j (by omega))
      (tail.sub big) ne with ⟨hit,low⟩ | ⟨low,hit⟩
  · obtain ⟨p,fit,least⟩ := A.least (by omega : B ≤ i) hit
    refine ⟨i,p,Or.inl rfl,hit,fit,least,?_⟩
    by_contra! small
    have := A.force _ _ (by omega : B ≤ j) (by omega) (tail.cube least.1 small)
    omega
  obtain ⟨p,fit,least⟩ := A.least (by omega : B ≤ j) hit
  refine ⟨j,p,Or.inr rfl,hit,fit,least,?_⟩
  by_contra! small
  have := A.force _ _ (by omega : B ≤ i) (by omega) (tail.flip.cube least.1 small)
  omega
lemma Actual.mismatch (A : Actual w B M) (sq : SqAt w t d)
    (fit : 2*d ≤ t) (large : B < d) :
    ∃ j, 0 ≤ j ∧ j < d+B ∧ w (t-d+j) ≠ w (t-d+j+d) ∧
      Pat w (t-2*d) (t-d+j+d) d := by
  classical
  have pos := sq.1
  have bp := A.bp
  have top := A.top
  obtain ⟨u,lo,hi,low⟩ := A.windows (t+d+B) (by omega) 2 le_rfl (by omega)
  have ex : ∃ n : ℕ, (n:ℤ) < d+B ∧ w (t-d+n) ≠ w (t-d+n+d) := by
    by_contra! all
    have pattern : Pat w (t-d) (t+d+B) d := by
      intro i l h
      have e := all (i-(t-d)).toNat (by omega)
      rwa [show t-d+((i-(t-d)).toNat:ℤ) = i by omega] at e
    have cu : CuAt w u d := ⟨pos,(sq.2.unite pattern (by omega)).sub (by omega) hi.le⟩
    have := A.force u d (by omega) (by omega) cu
    omega
  obtain ⟨lt,ne⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,by omega,lt,ne,sq.2.unite (c:=t-d) ?_ (by omega)⟩
  intro i l h
  by_contra bad
  refine Nat.find_min ex (show (i-(t-d)).toNat < Nat.find ex by omega) ⟨by omega,?_⟩
  rwa [show t-d+((i-(t-d)).toNat:ℤ) = i by omega]
end ChronologicalLift
end

section
section Markers
variable {w x y : Line} {Q B M t m u v c i p : ℤ}
private def Hard (x : Line) (t m : ℤ) : Prop :=
  ∀ j, Tail x x t j m → ∀ d, SqAt x j d → m ≤ d
lemma Hard.move (hard : Hard x t m) (cu : Cubed x y p) (pr : MinCyc y p)
    (len : m ≤ p) (tail : Tail x y t u m) : Hard y u m := by
  intro i copy d sq
  by_contra! small
  obtain ⟨j,atJ⟩ := cu.realize pr (le_refl (2*p)) i
  have pos := pr.1
  have old := (tail.trans copy).trans (atJ.sub (by omega))
  exact (not_le_of_gt small) (hard j old d (atJ.sq sq (by omega)))
lemma Tail.square (copy : Tail x x c (c+p) m) (pos : 0 < p) (len : p ≤ m) :
    SqAt x (c+p) p := by
  refine ⟨pos,?_⟩
  intro j lo hi
  have e := copy (j-c) (by omega) (by omega)
  rwa [show c+(j-c) = j by omega,show c+p+(j-c) = j+p by omega] at e
lemma Hard.period (hard : Hard x t m) (tail : Tail x x t c m)
    (cu : CuAt x i p) (lo : i-3*p+m ≤ c) (hi : c ≤ i) : m ≤ p := by
  by_cases fit : i-p ≤ c
  · exact hard c tail p (cu.square fit hi)
  by_contra! small
  have copy := cu.2.tail (i:=c) (h:=m) lo (by omega)
  exact (not_le_of_gt small) (hard _ (tail.trans copy) p (copy.square cu.1 small.le))
lemma Hard.descend (hard : Hard x t m) (g : Circle x Q B M)
    (free : HoleFree x Q) (big : B < m) :
    ∃ y r j, m ≤ r ∧ r < Q ∧ Circle y r B M ∧ Cubed x y r ∧ Hard y j m := by
  obtain ⟨d,dq,sq⟩ := free t
  have dp := sq.1
  have md := hard _ (Tail.refl _ _ _) _ sq
  obtain ⟨j,jp,ne,pat⟩ := g.prim.firstMismatch dp dq (t-d)
  have long := sq.2.unite pat (by omega)
  obtain ⟨i,p,side,_,lt,cu,size⟩ := g.diverge
    (long.tail (i:=t-d+j) (h:=m+j) (by omega) (by omega)) (by omega) ne
  have tail : Tail x x t (i-j) m := by
    rcases side with ⟨e,_⟩|⟨e,_⟩
    · rw [show i-j = t-d by omega]
      exact sq.tail.flip.sub md
    · rw [show i-j = t by omega]
      exact Tail.refl _ _ _
  have mp := hard.period tail cu.1 (by omega) (by omega)
  obtain ⟨y,r,u,pr,rq,_,_,good,cube,copy⟩ :=
    cu.1.carry g (by omega) lt (c:=i-j) (l:=m) (by omega) (by omega) mp
  exact ⟨y,r,u,mp.trans pr,rq,good,cube,hard.move cube good.prim (mp.trans pr)
    (tail.trans copy)⟩

theorem History.hard_bound (f : History w B M) (top : 3 ≤ M)
    (obs : Observed w x Q) (g : Circle x Q B M) (hard : Hard x t m) :
    m ≤ cutoff B M := by
  have sz := hard t (Tail.refl x t m) Q ⟨g.prim.1,g.prim.2.1.onSeg _ _⟩
  by_contra! bad
  have bp := g.bp
  have k := cutoff_ge B M
  suffices aux : ∀ n : ℕ, ∀ x (Q t : ℤ), Q ≤ n → m ≤ Q → Observed w x Q →
      Circle x Q B M → Hard x t m → False from
    aux Q.toNat x Q t (by omega) sz obs g hard
  intro n
  induction n with
  | zero => intro x Q t le len; omega
  | succ n ih =>
    intro z R u le len seen good h
    have free := f.closed top seen good (by omega)
    obtain ⟨y,r,j,mr,lt,gy,cube,next⟩ := h.descend good free (by omega)
    exact ih y r j (by omega) mr (seen.subsquare f good lt (cube.inside gy.prim.1)) gy next

theorem History.completion (f : History w B M) (top : 3 ≤ M)
    (obs : Observed w x Q) (g : Circle x Q B M) (t : ℤ) (late : cutoff B M < m) :
    ∃ j d, Tail x x t j m ∧ d < m ∧ SqAt x j d := by
  by_contra no
  apply (not_le_of_gt late)
  refine f.hard_bound (t:=t) top obs g ?_
  intro j tail d sq
  exact le_of_not_gt (fun lt => no ⟨j,d,tail,lt,sq⟩)
end Markers
end

section
section HistoryPowers
variable {w : Line} {t j d B M P r p : ℤ}
lemma History.square_fits (f : History w B M) (late : 2*B ≤ t)
    (sq : SqAt w t d) : 2*d ≤ t := by
  have pos := sq.1
  have bp := f.bp
  by_contra! bad
  by_cases far : t ≤ d
  · have eq := sq.2 (t-1-d) (by omega) (by omega)
    rw [show t-1-d+d = t-1 by omega,f.pad _ (by omega)] at eq
    have := (f.law (t-1) (by omega)).bounds
    omega
  have eq := sq.2 (-1) (by omega) (by omega)
  rw [f.pad (-1) (by omega)] at eq
  have := (f.law (-1+d) (by omega)).bounds
  omega
end HistoryPowers
end

section
section Canonical
variable {x y z : Line} {Q P B M a b c m p d i j h R : ℤ}
lemma Block.flip (e : Block x y a b m) : Block y x b a m :=
  fun _ lo hi => (e _ lo hi).symm
lemma Block.sub (e : Block x y a b m) (le : h ≤ m) : Block x y a b h :=
  fun _ lo hi => e _ lo (hi.trans_le le)
lemma Block.trans (e : Block x y a b m) (g : Block y z b c m) : Block x z a c m :=
  fun _ lo hi => (e _ lo hi).trans (g _ lo hi)
lemma Tail.block (e : Tail x y (a+m) (b+m) m) : Block x y a b m := by
  intro i lo hi
  have cmp := e (i-m) (by omega) (by omega)
  rwa [show a+m+(i-m) = a+i by omega,show b+m+(i-m) = b+i by omega] at cmp
lemma Block.cube (e : Block x y a b m) (cu : CuAt x (a+j) p)
    (lo : 3*p ≤ j) (hi : j ≤ m) : CuAt y (b+j) p :=
  (e.sub hi).tail.cube cu lo
end Canonical
end

section
section RepeatedWords
variable {w x y : Line} {B M m a b p t i j Q R : ℤ}
lemma Actual.diverge (A : Actual w B M) (low : m ≤ i) (big : B < m)
    (diff : i < j) (copy : Tail w w i j m) :
    ∃ k, 0 ≤ k ∧ w (i+k) ≠ w (j+k) ∧ Tail w w (i+k) (j+k) (m+k) := by
  classical
  have bp := A.bp
  have ex : ∃ n : ℕ, w (i+n) ≠ w (j+n) := by
    by_contra! all
    have top := A.top
    obtain ⟨z,lo,hi,two⟩ := A.windows (i+3*(j-i)+B) (by omega) 2 le_rfl (by omega)
    have cube : CuAt w z (j-i) := by
      refine ⟨by omega,?_⟩
      intro u left right
      have e := all (u-i).toNat
      rwa [show i+((u-i).toNat:ℤ) = u by omega,
        show j+((u-i).toNat:ℤ) = u+(j-i) by omega] at e
    have := A.force z (j-i) (by omega) (by omega) cube
    omega
  let k : ℤ := Nat.find ex
  refine ⟨k,by dsimp [k]; omega,Nat.find_spec ex,?_⟩
  intro u lo hi
  rw [add_assoc,add_assoc]
  by_cases neg : k+u < 0
  · exact copy _ (by omega) neg
  have eq : k = (Nat.find ex:ℤ) := rfl
  have v := not_not.mp (Nat.find_min ex (show (k+u).toNat < Nat.find ex by omega))
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ k+u)] at v
end RepeatedWords
end

section
section FirstDeparture
variable {w x y : Line} {B M m a b p t i j Q R : ℤ}

private structure Jump (w : Line) (a p : ℤ) : Prop where
  start : 0 ≤ a
  low : w a = 2
  high : w (a+3*p) = 3
  least : LeastCu w (a+3*p) p
end FirstDeparture
end

section
section DepartureBounds
variable {w : Line} {B M a p q : ℤ}
lemma Jump.double (u : Jump w a p) (v : Jump w a q) (lt : p < q) : 2*p < q := by
  by_contra! bad
  have pp := u.least.1.1
  have big := v.least.1.2
  have small := u.least.1.2
  have e := big (a+3*p-q) (by omega) (by omega)
  rw [sub_add_cancel,u.high] at e
  have f := small (a+2*p-q) (by omega) (by omega)
  rw [show a+2*p-q+p = a+3*p-q by omega,e] at f
  have h := big (a+2*p-q) (by omega) (by omega)
  rw [sub_add_cancel,f] at h
  have g := small (a+p) (by omega) (by omega)
  rw [show a+p+p = a+2*p by omega,← h] at g
  have z := small a (by omega) (by omega)
  rw [u.low,g] at z
  omega

theorem Actual.separate (A : Actual w B M) (u : Jump w a p) (v : Jump w a q)
    (large : 2*B ≤ p) (lt : p < q) : ¬ Tail w w (a+p) (a+q) B := by
  intro copy
  have bp := A.bp
  have nn := u.start
  have top := A.top
  have gap := u.double v lt
  obtain ⟨i,lo,hi,low⟩ := A.windows (a+p) (by omega) 2 le_rfl (by omega)
  have big := v.least.1.2
  have small := u.least.1.2
  have mirror : Pat w (i+q-p) (a+q+3*p) p := by
    intro j jl ju
    have right := big (j-q+p) (by omega) (by omega)
    rw [show j-q+p+q = j+p by omega] at right
    rw [← right]
    by_cases left : j < a+q
    · have eq := copy (j-(a+q)) (by omega) (by omega)
      rw [show a+p+(j-(a+q)) = j-q+p by omega,show a+q+(j-(a+q)) = j by omega] at eq
      exact eq.symm
    have eq := big (j-q) (by omega) (by omega)
    rw [sub_add_cancel] at eq
    exact eq.symm.trans (small _ (by omega) (by omega))
  have cu : CuAt w (i+q+2*p) p := ⟨by omega,mirror.sub (by omega) (by omega)⟩
  have force := A.force _ _ (by omega : B ≤ i+q+2*p) (by omega) cu
  have three := big (i+2*p) (by omega) (by omega)
  rw [show i+2*p+q = i+q+2*p by omega] at three
  have eq := (small i (by omega) (by omega)).trans (small (i+p) (by omega) (by omega))
  rw [show i+p+p = i+2*p by omega,three,low] at eq
  omega
lemma unique_bound {α : Type} (r : α → ℤ → Prop) (s : Finset α)
    (un : ∀ x p q, r x p → r x q → p = q) :
    ∃ N : ℤ, ∀ x ∈ s, ∀ p, r x p → p ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨N,bound⟩ := ih
    by_cases yes : ∃ p, r a p
    · obtain ⟨p,hit⟩ := yes
      refine ⟨max N p,?_⟩
      intro x hx q v
      rcases Finset.mem_insert.mp hx with eq|mem
      · subst x
        rw [un _ _ _ v hit]
        exact le_max_right _ _
      exact (bound _ mem q v).trans (le_max_left _ _)
    refine ⟨N,?_⟩
    intro x hx q v
    rcases Finset.mem_insert.mp hx with eq|mem
    · subst x
      exact False.elim (yes ⟨q,v⟩)
    exact bound _ mem q v
lemma Actual.fixed (A : Actual w B M) (a : ℤ) :
    ∃ N : ℤ, ∀ p, Jump w a p → p ≤ N := by
  let digit := Fin B.toNat → Fin (M+1).toNat
  let R (x : digit) (p : ℤ) := Jump w a p ∧ 2*B ≤ p ∧
    ∀ i : Fin B.toNat, w (a+p-B+i.val) = (x i).val
  have same (x : digit) (p q : ℤ) (u : R x p) (v : R x q) : Tail w w (a+p) (a+q) B := by
    intro i lo hi
    let k : Fin B.toNat := ⟨(B+i).toNat,by omega⟩
    have eq := (u.2.2 k).trans (v.2.2 k).symm
    have val : (k.val:ℤ) = B+i := by dsimp [k]; omega
    rwa [show a+p-B+k.val = a+p+i by omega,show a+q-B+k.val = a+q+i by omega] at eq
  have unique (x : digit) (p q : ℤ) (u : R x p) (v : R x q) : p = q := by
    rcases lt_trichotomy p q with lt|eq|gt
    · exact False.elim (A.separate u.1 v.1 u.2.1 lt (same x p q u v))
    · exact eq
    exact False.elim (A.separate v.1 u.1 v.2.1 gt (same x q p v u))
  obtain ⟨N,all⟩ := unique_bound R Finset.univ unique
  refine ⟨max N (2*B),?_⟩
  intro p jump
  by_cases small : p < 2*B
  · exact small.le.trans (le_max_right _ _)
  have nn := jump.start
  have law (i : Fin B.toNat) := (A.law (a+p-B+i.val) (by omega)).bounds
  let x : digit := fun i => ⟨(w (a+p-B+i.val)).toNat,by have := law i; omega⟩
  refine (all x (Finset.mem_univ x) p ⟨jump,by omega,?_⟩).trans (le_max_left _ _)
  intro i
  dsimp [x]
  have := law i
  omega

theorem Actual.bounded_starts (A : Actual w B M) (n : ℕ) :
    ∃ N : ℤ, ∀ a p : ℤ, a ≤ n → Jump w a p → p ≤ N := by
  induction n with
  | zero =>
    obtain ⟨N,all⟩ := A.fixed 0
    refine ⟨N,?_⟩
    intro a p le h
    have := h.start
    rw [show a = 0 by omega] at h
    exact all p h
  | succ n ih =>
    obtain ⟨L,first⟩ := ih
    obtain ⟨N,all⟩ := A.fixed (n+1:ℕ)
    refine ⟨max L N,?_⟩
    intro a p le h
    by_cases earlier : a ≤ n
    · exact (first _ p earlier h).trans (le_max_left _ _)
    rw [show a = ((n+1:ℕ):ℤ) by omega] at h
    exact (all p h).trans (le_max_right _ _)
end DepartureBounds
end

section
section InternalSupport
variable {w : Line} {B M a p t d : ℤ}
lemma History.cube_fits (f : History w B M) (late : 2*B ≤ t)
    (cu : CuAt w t d) : 3*d ≤ t := by
  have sq := f.square_fits late (cu.square (a:=t) (by have := cu.1; omega) le_rfl)
  by_contra! bad
  have bp := f.bp
  have e := cu.2 (-1) (by omega) (by omega)
  rw [f.pad (-1) (by omega)] at e
  have u := cu.2 (-1+d) (by omega) (by omega)
  have := (f.law (-1+d+d) (by omega)).bounds
  omega
lemma Actual.slide (A : Actual w B M) (nn : 0 ≤ a) (big : 2*B ≤ p)
    (cu : CuAt w (a+3*p) p) : ∃ s, a ≤ s ∧ s < a+B ∧ Jump w s p := by
  classical
  have bp := A.bp
  have top := A.top
  obtain ⟨i,lo,hi,two⟩ := A.windows (a+3*p+B) (by omega) 2 le_rfl (by omega)
  have extend (k : ℤ) (kp : 0 ≤ k)
      (eq : ∀ j, 0 ≤ j → j < k → w (a+2*p+j) = w (a+3*p+j)) :
      CuAt w (a+3*p+k) p := by
    refine ⟨cu.1,?_⟩
    intro j l r
    by_cases early : j+p < a+3*p
    · exact cu.2 j (by omega) early
    have e := eq (j-(a+2*p)) (by omega) (by omega)
    rwa [show a+2*p+(j-(a+2*p)) = j by omega,show a+3*p+(j-(a+2*p)) = j+p by omega] at e
  have ex : ∃ n : ℕ, (n:ℤ) < B ∧ w (a+2*p+n) ≠ w (a+3*p+n) := by
    by_contra! all
    have v : CuAt w i p := by
      have h := extend (i-(a+3*p)) (by omega) (by
        intro j l r
        have e := all j.toNat (by omega)
        rwa [Int.toNat_of_nonneg l] at e)
      rwa [show a+3*p+(i-(a+3*p)) = i by omega] at h
    have := A.force i p (by omega) (by omega) v
    omega
  let k : ℤ := Nat.find ex
  have kn : k = (Nat.find ex:ℤ) := rfl
  obtain ⟨kb,ne⟩ := Nat.find_spec ex
  have v := extend k (by omega) (by
    intro j l r
    have eq : ¬ (w (a+2*p+j.toNat) ≠ w (a+3*p+j.toNat)) :=
      fun bad => Nat.find_min ex (show j.toNat < Nat.find ex by omega) ⟨by omega,bad⟩
    rw [Int.toNat_of_nonneg l] at eq
    exact not_not.mp eq)
  let u := a+3*p+k
  have un : u = a+3*p+k := rfl
  change CuAt w u p at v
  change w (a+2*p+k) ≠ w (a+3*p+k) at ne
  rw [show a+2*p+k = u-p by omega,← un] at ne
  have back := v.2.tail (i:=u-p) (h:=B) (by omega) (by omega)
  rw [sub_add_cancel] at back
  have diff := (A.law (u-p) (by omega)).mismatch (A.law u (by omega)) back ne
  have force := A.force u p (by omega) (by omega) v
  have low : w (u-p) = 2 := by omega
  have least : LeastCu w u p := by
    refine ⟨v,?_⟩
    intro r lt other
    obtain ⟨d,_,small⟩ := v.earlier other lt
    have room := A.cube_fits (by omega : 2*B ≤ u-p) small
    have := A.force _ _ (by omega) room small
    omega
  have start : w (u-3*p) = 2 := by
    rw [v.2 _ (by omega) (by omega),v.2 (u-3*p+p) (by omega) (by omega),
      show u-3*p+p+p = u-p by omega,low]
  exact ⟨u-3*p,by omega,by omega,by omega,start,by rw [sub_add_cancel]; omega,
    by rwa [sub_add_cancel]⟩

theorem Actual.initial_cubes (A : Actual w B M) (n : ℕ) :
    ∃ K : ℤ, 2*B ≤ K ∧ ∀ a p : ℤ, 0 ≤ a → a ≤ n → CuAt w (a+3*p) p → p ≤ K := by
  obtain ⟨L,bound⟩ := A.bounded_starts (n+B.toNat)
  refine ⟨max L (2*B),le_max_right _ _,?_⟩
  intro a p nn le cu
  by_cases small : p < 2*B
  · exact small.le.trans (le_max_right _ _)
  obtain ⟨s,_,hi,jump⟩ := A.slide nn (by omega) cu
  exact (bound s p (by omega) jump).trans (le_max_left _ _)

private structure Internal (w : Line) (a K B : ℤ) : Prop where
  nn : 0 ≤ a
  bound : 2*B ≤ K
  cap : ∀ p, CuAt w (a+3*p) p → p ≤ K
  inside : ∀ j p, 3*K < j → CuAt w (a+j) p → 3*p < j

theorem Actual.internal (A : Actual w B M) (n : ℕ) :
    ∃ K, ∀ a : ℤ, 0 ≤ a → a ≤ n → Internal w a K B := by
  obtain ⟨K,ge,bound⟩ := A.initial_cubes n
  refine ⟨K,?_⟩
  intro a nn le
  refine ⟨nn,ge,fun p => bound a p nn le,?_⟩
  intro j p late cu
  have bp := A.bp
  have room := A.cube_fits (by omega : 2*B ≤ a+j) cu
  by_contra! bad
  have := bound (a+j-3*p) p (by omega) (by omega) (by rwa [sub_add_cancel])
  omega
end InternalSupport
end

section
section TailCoverage
variable {w : Line} {a b t n B M K : ℤ}
lemma Actual.later (A : Actual w B M) (n : ℤ) :
    ∃ N : ℤ, ∀ a, N < a → ∃ b, a < b ∧ Block w w a b n := by
  let Alphabet := Fin n.toNat → Fin (M+1).toNat
  let label (a : ℤ) (ha : B ≤ a) : Alphabet := fun k =>
    ⟨(w (a+k.val)).toNat,by
      have := (A.law (a+k.val) (by omega)).bounds
      omega⟩
  let last (x : Alphabet) (a : ℤ) := (∃ ha, label a ha = x) ∧
    ∀ b, a < b → ¬ Block w w a b n
  have order (x : Alphabet) (i j : ℤ) (l : last x i) (r : last x j) : j ≤ i := by
    by_contra! bad
    obtain ⟨⟨hi,u⟩,none⟩ := l
    obtain ⟨⟨hj,v⟩,_⟩ := r
    apply none _ bad
    intro k lo up
    let d : Fin n.toNat := ⟨k.toNat,by omega⟩
    have eq := congrArg Fin.val (congrFun (u.trans v.symm) d)
    change (w (i+k.toNat)).toNat = (w (j+k.toNat)).toNat at eq
    rw [Int.toNat_of_nonneg lo] at eq
    have := (A.law (i+k) (by omega)).bounds
    have := (A.law (j+k) (by omega)).bounds
    omega
  obtain ⟨L,high⟩ := unique_bound last Finset.univ fun x i j l r =>
    le_antisymm (order x j i r l) (order x i j l r)
  refine ⟨max B L,?_⟩
  intro a late
  have h : B ≤ a := by omega
  by_contra! bad
  have := high (label a h) (Finset.mem_univ _) a ⟨⟨h,rfl⟩,bad⟩
  omega
end TailCoverage
end

section
section LateOccurrences
variable {w x y : Line} {a b h n B M p q t : ℤ}
lemma Block.forward (u : Block w x a b n) (pr : MinCyc x q)
    (room : h+q ≤ n) (t : ℤ) : ∃ c, a ≤ c ∧ c < a+q ∧ Block w x c t h := by
  let z := (t-b)%q
  have low : 0 ≤ z := Int.emod_nonneg _ pr.1.ne'
  have high : z < q := Int.emod_lt_of_pos _ pr.1
  refine ⟨a+z,by omega,by omega,?_⟩
  intro i l r
  rw [add_assoc,u _ (by omega) (by omega)]
  apply pr.2.1.translate
  rw [show t+i-(b+(z+i)) = t-b-z by omega]
  exact Int.dvd_self_sub_emod
private def Repeats (w x : Line) (t h : ℤ) : Prop :=
  ∀ N : ℤ, ∃ a, N ≤ a ∧ Block w x a t h
lemma Actual.late_triple (A : Actual w B M) (N : ℤ) :
    ∃ L : ℤ, ∀ x q, L ≤ q → Circle x q B M → Observed w x q →
      ∃ a b, N ≤ a ∧ Block w x a b (3*q) := by
  obtain ⟨K,_,bound⟩ := A.initial_cubes N.toNat
  refine ⟨K+1,?_⟩
  intro x q big g obs
  obtain ⟨a,b,nn,bl⟩ := obs.promote A.toHistory g
  refine ⟨a,b,?_,bl⟩
  by_contra! bad
  have cu : CuAt x (b+3*q) q := ⟨g.prim.1,g.prim.2.1.onSeg _ _⟩
  have := bound a q nn (by omega) (bl.flip.cube cu le_rfl le_rfl)
  omega
end LateOccurrences
end

section
section Nuclei
private def TwoBefore (x : Line) (i d : ℤ) : Prop :=
  ∃ j, i-d ≤ j ∧ j < i ∧ x j = 2
end Nuclei

section InternalPromotion
variable {x y z : Line} {Q R P B M p q d a b t h i K D : ℤ}
lemma CuAt.meets (cu : CuAt x t p) (lo : t-3*p ≤ a) (hi : a < t) (low : x a = 2) :
    TwoBefore x t p := by
  by_contra bad
  have gap : NoTwo x (t-p) t := fun i l h v => bad ⟨i,l,h,v⟩
  exact gap.extend cu.1 cu.2 le_rfl a lo hi low
end InternalPromotion
end

section
section RootedSearch
variable {w x y : Line} {B M q p D K a i t : ℤ}
lemma Actual.enlarge (A : Actual w B M) (le : B ≤ D) : Actual w D M := by
  have bp := A.bp
  refine ⟨⟨by omega,A.pad,?_,fun i hi => A.support i (by omega),
    fun i p hi => A.force i p (by omega),fun i hi => A.mark i (by omega)⟩,
    A.top,fun i r p hi => A.strong i r p (by omega),?_⟩
  · intro i hi
    have law := A.law i (by omega)
    refine ⟨law.bounds,?_,?_⟩
    · intro high
      obtain ⟨d,pow,fit⟩ := law.high high
      exact ⟨d,pow,fit.trans le⟩
    · exact fun r p high fit => A.strong i r p (by omega) (by omega) (by omega)
  · intro i hi z lo up
    obtain ⟨j,l,h,hz⟩ := A.windows i (by omega) z lo up
    exact ⟨j,by omega,h,hz⟩
end RootedSearch
end

section
section Prediction

private structure Predictor (x : Line) (L : ℤ) (N : ℕ) : Prop where
  low : ∀ i, L ≤ i → 2 ≤ x i
  force : ∀ i p, L ≤ i-3*p → 3*p ≤ (N:ℤ) → CuAt x i p → 3 ≤ x i
  high : ∀ a b i, L ≤ a → L ≤ b → x a = 2 → 0 < i → Block x x a b i →
    4 ≤ x (a+i) → x (a+i) ≤ x (b+i)
variable {x : Line} {L Q a b t B M p i : ℤ} {N m j n : ℕ}
lemma Actual.predict (A : Actual x B M) (large : 2*B ≤ L) (N : ℕ) : Predictor x L N := by
  have bp := A.bp
  refine ⟨fun i _ => (A.law i (by omega)).bounds.1,?_,?_⟩
  · intro i p _ _ cu
    have := cu.1
    exact A.force i p (by omega) (by omega) cu
  intro a b i la lb low pos copy high
  obtain ⟨p,pow,span⟩ := (A.law _ (by omega : B ≤ a+i)).high high
  have pp := pow.1
  have := mul_le_mul_of_nonneg_right high pp.le
  have tail : NoTwo x (a+i-p) (a+i) := by
    intro j lo hi hit
    have cu : CuAt x j p := ⟨pp,pow.2.sub (by omega) hi.le⟩
    have := A.force j p (by omega) (by omega) cu
    omega
  have gap := tail.extend pp pow.2 le_rfl
  have fit : x (a+i)*p ≤ i := by
    by_contra! bad
    exact gap a (by omega) (by omega) low
  exact (A.law (b+i) (by omega)).lower _ p high span
    ⟨pp,copy.tail.pat pp pow.2 fit⟩
lemma Predictor.inGap (g : Predictor x L N) (la : L ≤ a) (lb : L ≤ b)
    (low : x a = 2) (start : x b = 2) (gap : NoTwo x (a+1) (a+i))
    (other : NoTwo x (b+1) (b+i)) : Block x x a b i := by
  suffices h : ∀ j : ℕ, (j:ℤ) ≤ i → Block x x a b j from
    fun k lo hi => h (k+1).toNat (by omega) k lo (by omega)
  intro j
  induction j with
  | zero => intro _ _ _ _; omega
  | succ j ih =>
    intro size k lo hi
    have prev := ih (by omega)
    by_cases early : k < j
    · exact prev _ lo early
    by_cases first : k = 0
    · rw [first,add_zero,add_zero,low,start]
    have eq : k = (j:ℤ) := by omega
    subst k
    have := gap (a+j) (by omega) (by omega)
    have := other (b+j) (by omega) (by omega)
    have := g.low (a+j) (by omega)
    have := g.low (b+j) (by omega)
    have := g.high a b j la lb low (by omega) prev
    have := g.high b a j lb la start (by omega) prev.flip
    omega
end Prediction
end

section
section OrdinaryCuts
open Finset
variable {x : Line} {L a A : ℤ} {B N m k : ℕ}
private def PriorTwo (x : Line) (a : ℤ) (m : ℕ) : Prop :=
  x a = 2 ∧ NoTwo x (a+1) (a+m)
lemma prior_exists (h : ∃ j, a-(B:ℤ) ≤ j ∧ j < a ∧ x j = 2) :
    ∃ d ∈ range B, PriorTwo x (a-↑(d+1)) (d+1) := by
  classical
  obtain ⟨j,l,r,e⟩ := h
  have hit : ∃ d : ℕ, d < B ∧ x (a-↑(d+1)) = 2 := by
    refine ⟨(a-j-1).toNat,by omega,?_⟩
    rwa [show a-↑((a-j-1).toNat+1) = j by omega]
  obtain ⟨lt,low⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit,mem_range.mpr lt,low,?_⟩
  intro i lo hi eq
  apply Nat.find_min hit (show (a-i-1).toNat < Nat.find hit by omega)
  refine ⟨by omega,?_⟩
  rwa [show a-↑((a-i-1).toNat+1) = i by omega]
end OrdinaryCuts

section AlignExits

private structure ExitAt (x : Line) (t p : ℤ) : Prop where
  three : x t = 3
  two : x (t-p) = 2
  least : LeastCu x t p
variable {x : Line} {a b B K M Q t p i : ℤ}
lemma ExitAt.start (h : ExitAt x t p) : x (t-3*p) = 2 := by
  have := h.least.1.1
  rw [h.least.1.2 _ (by omega) (by omega),h.least.1.2 (t-3*p+p) (by omega) (by omega),
    show t-3*p+p+p = t-p by omega,h.two]
private def Aligns (x : Line) (t B p : ℤ) : Prop :=
  ∃ K, t ≤ K ∧ K < t+p ∧ K < t+B ∧ NoTwo x t (K+1) ∧ ExitAt x K p
lemma Actual.matched (g : Actual x B M) (late : 4*B ≤ t)
    (fit : 3*p ≤ t) (cu : CuAt x t p) (two : TwoBefore x t p)
    (ne : x (t-p) ≠ x t) : x (t-p) = 2 ∧ x t = 3 := by
  have bp := g.bp
  have pp := cu.1
  have high := g.force _ _ (by omega) fit cu
  have e := cu.2.tail (i:=t-p) (h:=2*p) (by omega) (by omega)
  rw [sub_add_cancel] at e
  by_cases big : B ≤ p
  · have := (g.law (t-p) (by omega)).mismatch (g.law t (by omega))
      (e.sub (by omega)) ne
    omega
  obtain ⟨j,l,r,low⟩ := two
  have start := cu.2 (j-p) (by omega) (by omega)
  rw [sub_add_cancel,low] at start
  have copy : Block x x (j-p) j (t-j) := by
    intro i lo hi
    have := cu.2 (j-p+i) (by omega) (by omega)
    rwa [show j-p+i+p = j+i by omega] at this
  have pred := g.predict le_rfl 0
  have left := pred.high _ _ _ (by omega) (by omega) start (by omega) copy
  have right := pred.high _ _ _ (by omega) (by omega) low (by omega) copy.flip
  rw [show j-p+(t-j) = t-p by omega,show j+(t-j) = t by omega] at left right
  have := (g.law (t-p) (by omega)).bounds.1
  omega
lemma Actual.align (g : Actual x B M) (late : 4*B ≤ t)
    (fit : 3*p ≤ t) (cu : CuAt x t p) (two : TwoBefore x t p) : Aligns x t B p := by
  classical
  have bp := g.bp
  have pos := cu.1
  have any : ∃ n : ℕ, x (t-p+n) = 2 := by
    obtain ⟨j,l,r,e⟩ := two
    exact ⟨(j-(t-p)).toNat,by rwa [show t-p+↑(j-(t-p)).toNat = j by omega]⟩
  let k : ℤ := Nat.find any
  have ke : k = (Nat.find any:ℤ) := rfl
  have kp : k < p := by
    obtain ⟨j,l,r,e⟩ := two
    have := Nat.find_min' any (m:=(j-(t-p)).toNat)
      (by rwa [show t-p+↑(j-(t-p)).toNat = j by omega])
    omega
  have low : x (t+k-p) = 2 := by
    rw [show t+k-p = t-p+Nat.find any by omega]
    exact Nat.find_spec any
  have extend (n : ℕ) (le : (n:ℤ) ≤ k) : CuAt x (t+n) p := by
    induction n with
    | zero => simpa using cu
    | succ n ih =>
      have v := ih (by omega)
      have same : x (t+n-p) = x (t+n) := by
        by_contra ne
        have meet : TwoBefore x (t+n) p := by
          refine v.meets (a:=t+k-p) (by omega) (by omega) low
        have l := (g.matched (by omega) (by omega) v meet ne).1
        exact Nat.find_min any (show n < Nat.find any by omega)
          (by rwa [show t-p+n = t+n-p by omega])
      simpa only [Nat.cast_succ,← add_assoc] using v.step same
  have last : CuAt x (t+k) p := extend _ le_rfl
  have force := g.force _ _ (by omega) (by omega) last
  have gap : NoTwo x t (t+k+1) := by
    intro i l h eq
    have v := extend (i-t).toNat (by omega)
    rw [show t+↑(i-t).toNat = i by omega] at v
    have := g.force i p (by omega) (by omega) v
    omega
  obtain ⟨j,l,r,e⟩ := g.windows (t+B) (by omega) 2 le_rfl (by have := g.top; omega)
  have kb : k < B := by
    by_contra! bad
    exact gap j (by omega) (by omega) e
  have hit := (g.matched (by omega) (by omega) last
    ⟨t+k-p,le_rfl,by omega,low⟩ (by omega)).2
  refine ⟨t+k,by omega,by omega,by omega,gap,hit,low,last,?_⟩
  intro q lt other
  obtain ⟨d,_,small⟩ := last.earlier other lt
  have room := g.cube_fits (by omega : 2*B ≤ t+k-p) small
  have := g.force _ _ (by omega) room small
  omega
end AlignExits
end

section
section GapLabels
variable {x : Line} {a b p q Q B M t : ℤ} {m n : ℕ}
private def GapAtEnd (x : Line) (t : ℤ) (m : ℕ) : Prop :=
  0 < m ∧ x (t-m) = 2 ∧ NoTwo x (t-m+1) t
lemma gap_label (w : ∃ j, t-B ≤ j ∧ j < t ∧ x j = 2) :
    ∃ m : ℕ, (m:ℤ) ≤ B ∧ GapAtEnd x t m := by
  have w' : ∃ j, t-(B.toNat:ℤ) ≤ j ∧ j < t ∧ x j = 2 := by
    obtain ⟨j,l,r,low⟩ := w
    exact ⟨j,by omega,r,low⟩
  obtain ⟨d,mem,low,gap⟩ := prior_exists w'
  have := Finset.mem_range.mp mem
  rw [sub_add_cancel] at gap
  exact ⟨d+1,by omega,by omega,low,gap⟩
lemma GapAtEnd.short (v : GapAtEnd x t m) (low : x a = 2) (lt : a < t) : a ≤ t-m := by
  by_contra! bad
  exact v.2.2 a (by omega) lt low
lemma GapAtEnd.tail (pred : Predictor x a 0)
    (u : GapAtEnd x (a+p) m) (v : GapAtEnd x (a+q) m)
    (low : x a = 2) (pp : 0 < p) (qp : 0 < q) :
    Tail x x (a+p) (a+q) m := by
  have l := u.short low (by omega)
  have r := v.short low (by omega)
  have e := pred.inGap (i:=m) l r u.2.1 v.2.1
    (by rw [sub_add_cancel]; exact u.2.2) (by rw [sub_add_cancel]; exact v.2.2)
  have h := e.tail
  rwa [sub_add_cancel,sub_add_cancel] at h
lemma ExitAt.baseJump (u : ExitAt x (a+3*p) p) : Jump (offset x a) 0 p := by
  have lo := u.start
  rw [show a+3*p-3*p = a by omega] at lo
  refine ⟨le_rfl,?_,?_,?_⟩
  · simpa only [offset,add_zero] using lo
  · rw [zero_add]
    exact u.three
  rw [zero_add,offset_least]
  exact u.least
lemma ExitAt.distinguish (u : ExitAt x (a+3*p) p) (v : ExitAt x (a+3*q) q)
    (lt : p < q) (pred : Predictor x a 0)
    (ban : ∀ i, a+3*p ≤ i → x i = 2 → ¬ CuAt x i p)
    (small : GapAtEnd x (a+p) m) (large : GapAtEnd x (a+q) m) : False := by
  have pp := u.least.1.1
  have low := u.start
  rw [show a+3*p-3*p = a by omega] at low
  have gap := u.baseJump.double v.baseJump lt
  have same := GapAtEnd.tail pred small large low pp (by omega)
  let i := a+p-m
  have ie : i = a+p-m := rfl
  have lo : a ≤ i := small.short low (by omega)
  have hi : i < a+p := by have := small.1; omega
  have two : x i = 2 := small.2.1
  have big := v.least.1.2
  have little := u.least.1.2
  have mirror : Pat x (i+q-p) (a+q+3*p) p := by
    intro j jl ju
    have right := big (j-q+p) (by omega) (by omega)
    rw [show j-q+p+q = j+p by omega] at right
    rw [← right]
    by_cases left : j < a+q
    · have h := same (j-(a+q)) (by omega) (by omega)
      rw [show a+p+(j-(a+q)) = j-q+p by omega,show a+q+(j-(a+q)) = j by omega] at h
      exact h.symm
    have h := big (j-q) (by omega) (by omega)
    rw [sub_add_cancel] at h
    exact h.symm.trans (little _ (by omega) (by omega))
  have cu : CuAt x (i+q+2*p) p := ⟨pp,mirror.sub (by omega) (by omega)⟩
  apply ban _ (by omega) _ cu
  have three := big (i+2*p) (by omega) (by omega)
  rw [show i+2*p+q = i+q+2*p by omega] at three
  have eq := (little i (by omega) (by omega)).trans (little (i+p) (by omega) (by omega))
  rw [show i+p+p = i+2*p by omega,three,two] at eq
  exact eq.symm
lemma Actual.labels (g : Actual x B M) (late : 2*B ≤ a)
    (u : ExitAt x (a+3*p) p) (v : ExitAt x (a+3*q) q)
    (sl : GapAtEnd x (a+p) m) (sr : GapAtEnd x (a+q) m) : p = q := by
  have bp := g.bp
  have pp := u.least.1.1
  have qp := v.least.1.1
  have ban (r : ℤ) (pos : 0 < r) (i : ℤ) (h : a+3*r ≤ i) (low : x i = 2) (cu : CuAt x i r) :
      False := by
    have := g.force _ _ (by omega) (by omega) cu
    omega
  rcases lt_trichotomy p q with less|equal|gt
  · exact False.elim (u.distinguish v less (g.predict late 0) (ban p pp) sl sr)
  · exact equal
  exact False.elim (v.distinguish u gt (g.predict late 0) (ban q qp) sr sl)
end GapLabels
end

section
section DisjointMarkers

private structure Marker where
  stop : ℤ
  len : ℤ
private def Marker.ends (A : Marker) (z : Line) (t : ℤ) := Tail z z A.stop t A.len

private structure HardEnd (z : Line) (A : Marker) : Prop where
  pos : 0 < A.len
  low : z (A.stop-1) = 2
  hard : Hard z A.stop A.len
private def Apart (z : Line) (A C : Marker) : Prop :=
  ∀ a c, A.ends z a → C.ends z c → a ≤ c-C.len ∨ c ≤ a-A.len

private structure EndPair (z : Line) (A C : Marker) : Prop where
  left : HardEnd z A
  right : HardEnd z C
  apart : Apart z A C
variable {z : Line} {B M a b c d t : ℤ} {A C D E : Marker}
lemma Marker.here (A : Marker) (z : Line) : A.ends z A.stop := Tail.refl _ _ _
lemma Marker.ends.low (v : A.ends z a) (h : HardEnd z A) : z (a-1) = 2 := by
  have eq := v (-1) (by have := h.pos; omega) (by omega)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,h.low] at eq
  exact eq.symm
lemma Marker.ends.transfer (v : A.ends z a) (e : Tail z z a b d) (le : A.len ≤ d) :
    A.ends z b := Tail.trans v (e.sub le)
lemma Marker.ends.square (v : A.ends z a) (h : HardEnd z A) (sq : SqAt z a d) :
    A.len ≤ d ∧ A.ends z (a-d) := by
  have le := h.hard a v d sq
  exact ⟨le,v.transfer sq.tail.flip le⟩
lemma Apart.flip (u : Apart z A C) : Apart z C A := fun _ _ x y => (u _ _ y x).symm
lemma EndPair.flip (u : EndPair z A C) : EndPair z C A := ⟨u.right,u.left,u.apart.flip⟩
lemma two_marker (h : z (t-2) ≠ 2) (l : z (t-1) = 2) : HardEnd z ⟨t,2⟩ := by
  refine ⟨by change (0:ℤ) < 2; decide,l,?_⟩
  change Hard z t 2
  intro j e d sq
  by_contra! bad
  have := sq.1
  have eq : d = 1 := by omega
  subst d
  have f := e.flip.sq sq (by omega)
  have g := f.2 (t-2) (by omega) (by omega)
  rw [show t-2+1 = t-1 by omega,l] at g
  exact h g
end DisjointMarkers
end

section
section PrecedingWords
variable {z : Line} {A C D E : Marker} {a c d B M : ℤ}
private def Clean (z : Line) (A D : Marker) : Prop :=
  A.len ≤ D.len ∧ A.ends z D.stop ∧
    ∀ u t, D.ends z t → A.ends z u → u < t → u ≤ t-D.len
lemma Clean.occurs (k : Clean z A D) (e : D.ends z a) : A.ends z a :=
  k.2.1.transfer e k.1
lemma Clean.hardEnd (k : Clean z A D) (h : HardEnd z A) : HardEnd z D := by
  refine ⟨h.pos.trans_le k.1,k.2.1.low h,?_⟩
  intro t copy d sq
  obtain ⟨_,prior⟩ := (k.occurs copy).square h sq
  have := sq.1
  have := k.2.2 _ _ copy prior (by omega)
  omega
end PrecedingWords
end

section
section MarkerCountdown
variable {z : Line} {A C D E : Marker} {a b c d t u r s m n B M : ℤ}

private structure NextEnd (z : Line) (C : Marker) (a c : ℤ) : Prop where
  later : a < c
  hit : C.ends z c
  first : ∀ b, a < b → C.ends z b → c ≤ b

private structure UntilEnd (z : Line) (A C : Marker) (a c : ℤ) : Prop extends NextEnd z C a c where
  fromA : A.ends z a
lemma UntilEnd.room (v : UntilEnd z A C a c) (g : EndPair z A C) : C.len ≤ c-a := by
  have := g.left.pos
  have := g.apart a c v.fromA v.hit
  have := v.later
  omega
lemma Marker.ends.copy (h : A.ends z a) (e : Tail z z c t m) (l : c-m ≤ a-A.len)
    (r : a ≤ c) : A.ends z (t-(c-a)) := by
  intro i lo hi
  rw [h _ lo hi,show a+i = c+(a-c+i) by omega,e _ (by omega) (by omega)]
  congr 1
  omega
lemma UntilEnd.transfer (u : UntilEnd z A C a c) (g : EndPair z A C)
    (copy : Tail z z c t (c-a+A.len)) : UntilEnd z A C (t-(c-a)) t := by
  have pos := g.left.pos
  have lt := u.later
  have fromA := u.fromA.copy copy (by omega) lt.le
  have span := u.room g
  refine ⟨⟨by omega,u.hit.transfer copy (by omega),?_⟩,fromA⟩
  intro b early h
  by_contra! bad
  have := g.apart _ _ fromA h
  have back := h.copy copy.flip (by omega) bad.le
  have := u.first _ (by omega) back
  omega

theorem UntilEnd.clean (u : UntilEnd z A C a c) (g : EndPair z A C) :
    Clean z C ⟨c,c-a+A.len⟩ := by
  have pos := g.left.pos
  have span := u.room g
  refine ⟨show C.len ≤ c-a+A.len by omega,u.hit,?_⟩
  intro b t copy h lt
  have v := u.transfer g copy
  have := g.apart _ _ v.fromA h
  change b ≤ t-(c-a+A.len)
  by_contra! bad
  have := g.right.pos
  have := v.first _ (by omega) h
  omega
end MarkerCountdown
end

section
section TwoRows

private structure Row where
  text : Line
  len : ℤ
  a : ℤ
  c : ℤ
private def Row.hit (R : Row) (x : Line) (t : ℤ) := Tail R.text x R.a t R.len
private def Row.repeats (R : Row) : Prop :=
  ∃ i, R.a < i ∧ i < R.c ∧ R.hit R.text i
end TwoRows
end

section
section SeedMarkers
variable {w z : Line} {A C : Marker} {B M i j t k a c : ℤ}

/- Two maximal nonoverlapping hard words -/

private def Marker.recurs (A : Marker) (w : Line) : Prop :=
  ∀ N : ℤ, ∃ t, N ≤ t ∧ A.ends w t
lemma Marker.recurs.repeat (u : A.recurs w) : Repeats w w (A.stop-A.len) A.len := by
  intro N
  obtain ⟨a,lo,h⟩ := u (N+A.len)
  refine ⟨a-A.len,by omega,?_⟩
  apply Tail.block
  rw [sub_add_cancel,sub_add_cancel]
  exact Tail.flip h
lemma Marker.recurs.next (v : A.recurs w) (a : ℤ) : ∃ c, NextEnd w A a c := by
  classical
  obtain ⟨b,l,e⟩ := v (a+1)
  have ex : ∃ n : ℕ, 0 < n ∧ A.ends w (a+n) :=
    ⟨(b-a).toNat,by omega,by rwa [show a+↑(b-a).toNat = b by omega]⟩
  obtain ⟨lo,h⟩ := Nat.find_spec ex
  refine ⟨_,⟨by omega,h,?_⟩⟩
  intro t hi atT
  have := Nat.find_min' ex (m:=(t-a).toNat)
    ⟨by omega,by rwa [show a+↑(t-a).toNat = t by omega]⟩
  omega
lemma Marker.recurs.bounds (u : A.recurs w) (v : History w B M)
    (l : A.stop-A.len ≤ i) (r : i < A.stop) : 2 ≤ w i ∧ w i ≤ M := by
  obtain ⟨c,hi,e⟩ := u (B+A.len)
  rw [show i = A.stop+(i-A.stop) by omega,e _ (by omega) (by omega)]
  exact (v.law _ (by omega)).bounds

theorem History.first_end (v : History w B M) (h : HardEnd w A) :
    ∃ t, 1 ≤ t ∧ t < B ∧ A.ends w t := by
  classical
  have nn (i : ℤ) (f : A.ends w i) : 1 ≤ i := by
    by_contra! bad
    have e := f.low h
    rw [v.pad _ (by omega)] at e
    omega
  have hi := nn _ (A.here w)
  have ex : ∃ n : ℕ, A.ends w n :=
    ⟨A.stop.toNat,by rw [Int.toNat_of_nonneg (by omega)]; exact A.here w⟩
  have e := Nat.find_spec ex
  refine ⟨_,nn _ e,?_,e⟩
  by_contra! late
  obtain ⟨d,sq⟩ := v.support _ late
  obtain ⟨_,prior⟩ := e.square h sq
  have := nn _ prior
  have := sq.1
  have := Nat.find_min' ex (m:=((Nat.find ex:ℤ)-d).toNat)
    (by rwa [Int.toNat_of_nonneg (by omega : 0 ≤ (Nat.find ex:ℤ)-d)])
  omega
lemma History.seed_end (v : History w B M) (h : HardEnd w A)
    (real : w (A.stop-A.len) ≠ 0) :
    ∃ t, A.len ≤ t ∧ t < B ∧ A.ends w t := by
  obtain ⟨t,_,lt,e⟩ := v.first_end h
  refine ⟨t,?_,lt,e⟩
  by_contra! bad
  apply real
  have p := h.pos
  rw [sub_eq_add_neg,e _ le_rfl (by omega),v.pad _ (by omega)]
lemma Marker.recurs.nonzero (u : A.recurs w) (v : History w B M) (pos : 0 < A.len) :
    w (A.stop-A.len) ≠ 0 := by
  have := u.bounds v le_rfl (by omega)
  omega
lemma Marker.recurs.short (u : A.recurs w) (v : History w B M) (h : HardEnd w A) :
    A.len < B := by
  obtain ⟨_,l,r,_⟩ := v.seed_end h (u.nonzero v h.pos)
  omega

theorem UntilEnd.seed (e : UntilEnd w A C a c) (v : History w B M)
    (g : EndPair w A C) (r : A.recurs w) :
    ∃ t, c-a+A.len ≤ t ∧ t < B ∧ Tail w w c t (c-a+A.len) := by
  apply v.seed_end ((e.clean g).hardEnd g.right)
  change w (c-(c-a+A.len)) ≠ 0
  have pos := g.left.pos
  have h := e.fromA (-A.len) le_rfl (by omega)
  rw [show c-(c-a+A.len) = a+ -A.len by omega,← h,← sub_eq_add_neg]
  exact r.nonzero v pos

theorem UntilEnd.short (e : UntilEnd w A C a c) (v : History w B M)
    (g : EndPair w A C) (r : A.recurs w) : c-a+A.len < B := by
  obtain ⟨_,lo,hi,_⟩ := e.seed v g r
  omega
end SeedMarkers

section PairsOnHistory
variable {w z : Line} {B M D a t u : ℤ} {A C : Marker}
lemma Actual.recurrent_tail (v : Actual w B M) (D : ℤ) :
    ∃ L, ∀ t, L ≤ t → ∀ d, d ≤ D → (Marker.mk t d).recurs w := by
  obtain ⟨N,later⟩ := v.later D
  refine ⟨N+D+1,?_⟩
  intro t late d le
  have aux (n : ℕ) : ∃ b, t+(n:ℤ) ≤ b ∧ Tail w w t b D := by
    induction n with
    | zero => exact ⟨t,by omega,Tail.refl _ _ _⟩
    | succ n ih =>
      obtain ⟨b,h,e⟩ := ih
      obtain ⟨c,lt,bl⟩ := later (b-D) (by omega)
      have f := bl.tail
      rw [sub_add_cancel] at f
      exact ⟨c+D,by omega,e.trans f⟩
  intro K
  obtain ⟨b,l,h⟩ := aux (K-t).toNat
  exact ⟨b,by omega,h.sub le⟩

private structure LivePair (w : Line) (A C : Marker) : Prop extends EndPair w A C where
  oftenA : A.recurs w
  oftenC : C.recurs w

private structure BestPair (w : Line) (A C : Marker) : Prop extends LivePair w A C where
  largest : ∀ D E, LivePair w D E → D.len+E.len ≤ A.len+C.len
lemma LivePair.flip (u : LivePair w A C) : LivePair w C A :=
  ⟨u.toEndPair.flip,u.oftenC,u.oftenA⟩
lemma BestPair.flip (u : BestPair w A C) : BestPair w C A := by
  refine ⟨u.toLivePair.flip,?_⟩
  intro D E h
  have := u.largest D E h
  omega
end PairsOnHistory
end

section
section RowsOnHistory
variable {w : Line} {A C : Marker} {B M a b t c d L : ℤ} {R S : Row}
private def LiveSpan (w : Line) (A C : Marker) (a c : ℤ) : Prop :=
  UntilEnd w A C a c ∧ (Marker.mk c (c-a+A.len)).recurs w
private def LiveRow (w : Line) (A C : Marker) (R : Row) : Prop :=
  ∃ a c, LiveSpan w A C a c ∧ (∀ b d, LiveSpan w A C b d → d-b ≤ c-a) ∧
    R=⟨w,A.len,a,c⟩
lemma LivePair.span_after (u : LivePair w A C) (v : Actual w B M)
    (late : ∀ t, L ≤ t → ∀ d, d ≤ B → (Marker.mk t d).recurs w)
    (atA : A.ends w a) (l : L ≤ a) : ∃ c, LiveSpan w A C a c := by
  obtain ⟨c,h⟩ := u.oftenC.next a
  have e : UntilEnd w A C a c := ⟨h,atA⟩
  exact ⟨c,e,late c (l.trans h.later.le) _ (e.short v.toHistory u.toEndPair u.oftenA).le⟩

theorem LivePair.row (u : LivePair w A C) (v : Actual w B M) : ∃ R, LiveRow w A C R := by
  classical
  have bound (a c : ℤ) (e : LiveSpan w A C a c) : c-a < B := by
    have := e.1.short v.toHistory u.toEndPair u.oftenA
    have := u.left.pos
    omega
  obtain ⟨L,late⟩ := v.recurrent_tail B
  obtain ⟨a,l,h⟩ := u.oftenA L
  obtain ⟨c,e⟩ := u.span_after v late h l
  have ex : ∃ n : ℕ, ∃ b d, LiveSpan w A C b d ∧ d-b = B-n :=
    ⟨(B-(c-a)).toNat,a,c,e,by have := bound _ _ e; omega⟩
  obtain ⟨b,d,f,eq⟩ := Nat.find_spec ex
  refine ⟨_,b,d,f,?_,rfl⟩
  intro i j g
  have := bound _ _ g
  have := Nat.find_min' ex (m:=(B-(j-i)).toNat) ⟨i,j,g,by omega⟩
  omega
end RowsOnHistory
end

section
section DiscardingPrefixes
variable {w x z : Line} {B M t d p i a h n k r b : ℤ}
private def repad (w : Line) (a : ℤ) : Line := fun i => if i < 0 then 0 else w (a+i)
lemma repad_at (nn : 0 ≤ i) : repad w a i = w (a+i) := if_neg (by omega)
lemma repad_power (fit : r*p ≤ i) : Power (repad w a) i r p ↔ Power w (a+i) r p := by
  have e : Same (repad w a) (offset w a) (i-r*p) i :=
    fun _ l _ => repad_at (by omega)
  rw [← offset_power (a:=a)]
  exact ⟨fun u => ⟨u.1,e.move u.1 u.2⟩,fun u => ⟨u.1,e.flip.move u.1 u.2⟩⟩
lemma repad_copy (nn : 0 ≤ b) :
    Block (repad w a) z b t n ↔ Block w z (a+b) t n := by
  constructor
  · intro f i l h
    rw [add_assoc,← repad_at (w:=w) (a:=a) (by omega : 0 ≤ b+i)]
    exact f i l h
  · intro f i l h
    rw [repad_at (by omega),← add_assoc]
    exact f i l h
lemma repad_repeats :
    Repeats (repad w a) z t n ↔ Repeats w z t n := by
  constructor
  · intro h N
    obtain ⟨b,l,e⟩ := h (max 0 (N-a))
    exact ⟨a+b,by omega,(repad_copy (by omega)).mp e⟩
  intro h N
  obtain ⟨b,l,e⟩ := h (max a (a+N))
  exact ⟨b-a,by omega,(repad_copy (by omega)).mpr
    (by rwa [show a+(b-a) = b by omega])⟩
end DiscardingPrefixes
end

section
section StableOrigin
private def Stable (w : Line) (K : ℤ) : Prop :=
  ∀ t n, 0 ≤ t → n ≤ 2*K → Repeats w w t n
private def EventuallyHard (w : Line) (A : Marker) : Prop :=
  ∃ N : ℤ, ∀ t, N ≤ t → A.ends w t → ∀ d, SqAt w t d → A.len ≤ d
private def EventuallyApart (w : Line) (A C : Marker) : Prop :=
  ∃ N : ℤ, ∀ a c, N ≤ a → N ≤ c → A.ends w a → C.ends w c →
    a ≤ c-C.len ∨ c ≤ a-A.len
end StableOrigin
end

section
section EventualMaximality
variable {w : Line} {A C : Marker} {B M K t i a c : ℤ}
lemma Marker.recurs.real (u : A.recurs w) (v : History w B M) (e : A.ends w t)
    (l : t-A.len ≤ i) (r : i < t) : 2 ≤ w i := by
  rw [show i = t+(i-t) by omega,← e _ (by omega) (by omega)]
  exact (u.bounds v (by omega) (by omega)).1
lemma Marker.recurs.in_history (u : A.recurs w) (v : History w B M)
    (e : A.ends w t) (pos : 0 < A.len) : A.len ≤ t := by
  by_contra! bad
  have := u.real v e (i:=t-A.len) le_rfl (by omega)
  rw [v.pad _ (by omega)] at this
  omega

theorem Stable.hard (f : Stable w K) (v : History w B M)
    (u : A.recurs w) (pos : 0 < A.len) (le : A.len ≤ K)
    (h : EventuallyHard w A) : Hard w A.stop A.len := by
  obtain ⟨N,late⟩ := h
  intro t atT d sq
  by_contra! bad
  have room := u.in_history v atT pos
  have pp := sq.1
  have full : 2*d ≤ t := by
    by_contra! early
    have eq := sq.2 (-1) (by omega) (by omega)
    have := u.real v atT (i:= -1+d) (by omega) (by omega)
    rw [v.pad _ (by omega)] at eq
    omega
  let l := max A.len (2*d)
  have el : l = max A.len (2*d) := rfl
  obtain ⟨b,high,copy⟩ := f (t-l) l (by omega) (by omega) N
  have r := copy.tail.flip
  rw [sub_add_cancel] at r
  exact (not_le_of_gt bad) (late (b+l) (by omega)
    (Marker.ends.transfer (A:=A) atT r (by omega)) d (r.sq sq (by omega)))

theorem Stable.apart (f : Stable w K) (v : History w B M)
    (u : A.recurs w) (r : C.recurs w) (pa : 0 < A.len) (pc : 0 < C.len)
    (ha : A.len ≤ K) (hc : C.len ≤ K) (h : EventuallyApart w A C) : Apart w A C := by
  obtain ⟨N,late⟩ := h
  intro a c e g
  by_contra! bad
  have := u.in_history v e pa
  have := r.in_history v g pc
  let l := min (a-A.len) (c-C.len)
  let m := max a c
  have el : l = min (a-A.len) (c-C.len) := rfl
  have em : m = max a c := rfl
  obtain ⟨b,lo,copy⟩ := f l (m-l) (by omega) (by omega) N
  have p := copy.tail.flip
  rw [show l+(m-l) = m by omega] at p
  have := late _ _ (by omega) (by omega) (e.copy p (by omega) (by omega))
    (g.copy p (by omega) (by omega))
  omega

private structure LatePair (w : Line) (A C : Marker) : Prop where
  freqA : A.recurs w
  freqC : C.recurs w
  posA : 0 < A.len
  posC : 0 < C.len
  endA : w (A.stop-1) = 2
  endC : w (C.stop-1) = 2
  hardA : EventuallyHard w A
  hardC : EventuallyHard w C
  apart : EventuallyApart w A C
lemma Stable.upgrade (f : Stable w K) (v : History w B M)
    (u : LatePair w A C) (ha : A.len ≤ K) (hc : C.len ≤ K) : LivePair w A C :=
  ⟨⟨⟨u.posA,u.endA,f.hard v u.freqA u.posA ha u.hardA⟩,
    ⟨u.posC,u.endC,f.hard v u.freqC u.posC hc u.hardC⟩,
    f.apart v u.freqA u.freqC u.posA u.posC ha hc u.apart⟩,u.freqA,u.freqC⟩

private structure StrongPair (w : Line) (A C : Marker) : Prop extends BestPair w A C where
  late : ∀ D E, LatePair w D E → D.len+E.len ≤ A.len+C.len
end EventualMaximality
end

namespace F1
section FiniteWidth

private structure Flow (f : ℕ → ℕ) (N : ℕ) : Prop where
  backstep : ∀ t ≥ N, f t ≤ t
  unique : ∀ t ≥ N, ∀ u ≥ N, f t = f u → t = u
lemma cut_bound {f : ℕ → ℕ} {N a : ℕ} (hf : Flow f N) (ha : N ≤ a)
    (g : ℕ → ℕ) (ge : ∀ i ≤ N, a ≤ g i) (lt : ∀ i ≤ N, f (g i) < a)
    (distinct : ∀ i ≤ N, ∀ j ≤ N, g i = g j → i = j) : False := by
  let h (i : ℕ) := if i ≤ N then g i else i-1
  have large (i : ℕ) (hi : i ≤ a) : N ≤ h i := by
    unfold h
    split
    · exact ha.trans (ge _ (by omega))
    · omega
  have small (i : ℕ) (hi : i ≤ a) : f (h i) < a := by
    unfold h
    split
    · exact lt _ (by omega)
    · have := hf.backstep (i-1) (by omega)
      omega
  let F : Fin (a+1) → Fin a := fun i => ⟨f (h i.val),small i.val (by omega)⟩
  have inj : Function.Injective F := by
    intro i j eq
    have val : f (h i.val) = f (h j.val) := congrArg Fin.val eq
    have same := hf.unique _ (large _ (by omega : i.val ≤ a))
      _ (large _ (by omega : j.val ≤ a)) val
    apply Fin.ext
    by_cases bi : i.val ≤ N
    · by_cases bj : j.val ≤ N
      · rw [show h i.val = g i.val from if_pos bi,
          show h j.val = g j.val from if_pos bj] at same
        exact distinct _ bi _ bj same
      · rw [show h i.val = g i.val from if_pos bi,
          show h j.val = j.val-1 from if_neg bj] at same
        have := ge _ bi
        omega
    · by_cases bj : j.val ≤ N
      · rw [show h i.val = i.val-1 from if_neg bi,
          show h j.val = g j.val from if_pos bj] at same
        have := ge _ bj
        omega
      · rw [show h i.val = i.val-1 from if_neg bi,
          show h j.val = j.val-1 from if_neg bj] at same
        omega
  have bad := Fintype.card_le_of_injective F inj
  simp at bad
private def LongLinks (f : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ d : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ a ≥ N, ∃ t, a ≤ t ∧ t < a+M ∧ f t+d < t
lemma internal_link {f : ℕ → ℕ} {N : ℕ} (hf : Flow f N)
    (long : LongLinks f N) (d : ℕ) :
    ∃ L, ∀ a ≥ N, ∃ t, a ≤ f t ∧ f t+d < t ∧ t < a+L := by
  classical
  obtain ⟨M,pos,hit⟩ := long d
  refine ⟨(N+1)*M,?_⟩
  intro a ha
  have find (i : ℕ) : ∃ t, a+i*M ≤ t ∧ t < a+(i+1)*M ∧ f t+d < t := by
    obtain ⟨t,x,y,z⟩ := hit (a+i*M) (by omega)
    exact ⟨t,x,by rw [Nat.succ_mul]; omega,z⟩
  choose g hg using find
  by_contra! no
  have before (i : ℕ) (hi : i ≤ N) : f (g i) < a := by
    have ord := Nat.mul_le_mul_right M (show i+1 ≤ N+1 by omega)
    obtain ⟨_,y,z⟩ := hg i
    by_contra! ge
    have := no (g i) ge z
    omega
  have strict (i j : ℕ) (ij : i < j) : g i < g j := by
    have ord := Nat.mul_le_mul_right M (show i+1 ≤ j by omega)
    have h := (hg i).2.1
    have k := (hg j).1
    omega
  refine cut_bound hf ha g (fun i _ => by have := (hg i).1; omega) before ?_
  intro i _ j _ same
  rcases lt_trichotomy i j with h | h | h
  · have := strict i j h
    omega
  · exact h
  · have := strict j i h
    omega
lemma enclosing {f : ℕ → ℕ} {N : ℕ} (hf : Flow f N)
    (long : LongLinks f N) (k d : ℕ) :
    ∃ a ≥ N, ∃ g : ℕ → ℕ, (∀ i < k, f (g i) < a) ∧
      (∀ i < k, a+d ≤ g i) ∧
      ∀ i < k, ∀ j < k, g i = g j → i = j := by
  induction k generalizing d with
  | zero =>
    exact ⟨N,le_rfl,id,by intros; omega,by intros; omega,by intros; omega⟩
  | succ k ih =>
    obtain ⟨L,test⟩ := internal_link hf long d
    obtain ⟨a,ha,g,before,after_,distinct⟩ := ih L
    obtain ⟨t,ht,span,stop⟩ := test a ha
    let v := fun i => if i < k then g i else t
    refine ⟨f t+1,by omega,v,?_,?_,?_⟩
    · intro i hi
      unfold v
      split
      · have := before i (by omega)
        omega
      · omega
    · intro i hi
      unfold v
      split
      · have := after_ i (by omega)
        omega
      · omega
    · intro i hi j hj eq
      unfold v at eq
      by_cases l : i < k
      · rw [if_pos l] at eq
        by_cases r : j < k
        · rw [if_pos r] at eq
          exact distinct i l j r eq
        · rw [if_neg r] at eq
          have := after_ i l
          omega
      · rw [if_neg l] at eq
        by_cases r : j < k
        · rw [if_pos r] at eq
          have := after_ j r
          omega
        · omega

theorem finite_width {f : ℕ → ℕ} {N : ℕ} (hf : Flow f N)
    (long : LongLinks f N) : False := by
  obtain ⟨a,ha,g,before,after_,distinct⟩ := enclosing hf long (N+1) 0
  exact cut_bound hf ha g (fun i hi => after_ i (by omega))
    (fun i hi => before i (by omega))
    (fun i hi j hj => distinct i (by omega) j (by omega))
end FiniteWidth

lemma finite_repeat (α : Type) [Fintype α] (g : ℕ → α) :
    ∃ i j, i < j ∧ j ≤ Fintype.card α ∧ g i = g j := by
  classical
  let G : Fin (Fintype.card α+1) → α := fun i => g i.val
  have fail : ¬ Function.Injective G := by
    intro hi
    have le := Fintype.card_le_of_injective G hi
    rw [Fintype.card_fin] at le
    omega
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨i,j,eq,ne⟩ := fail
  have neq : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne neq with h | h
  · exact ⟨i.val,j.val,h,by omega,eq⟩
  · exact ⟨j.val,i.val,h,by omega,eq.symm⟩
end F1

section
section FiniteMemoryCuts
open F1
variable {w : Line} {B M t a b k p q L lag : ℤ} {m : ℕ}

theorem Actual.forgets (v : Actual w B M) (big : B < k) :
    ∃ H : ℤ, 0 < H ∧ ∀ a, 2*B ≤ a →
      ∃ i j, a ≤ i ∧ i < j ∧ j < a+H ∧ Tail w w i j k ∧ w i ≠ w j := by
  let D := Fintype.card (Fin k.toNat → Fin M.toNat)
  have bp := v.bp
  refine ⟨k+4*D+B,by omega,?_⟩
  intro a l
  let code (n : ℕ) (r : Fin k.toNat) : Fin M.toNat :=
    ⟨(w (a+n+r.val)-2).toNat,by have := (v.law (a+n+r.val) (by omega)).bounds; omega⟩
  obtain ⟨u,h,lt,hi,eq⟩ := finite_repeat _ code
  change h ≤ D at hi
  have block : Block w w (a+u) (a+h) k := by
    intro r lo hr
    have e := congrArg Fin.val (congrFun eq (⟨r.toNat,by omega⟩ : Fin k.toNat))
    change (w (a+u+r.toNat)-2).toNat = (w (a+h+r.toNat)-2).toNat at e
    rw [Int.toNat_of_nonneg lo] at e
    have := (v.law (a+u+r) (by omega)).bounds
    have := (v.law (a+h+r) (by omega)).bounds
    omega
  obtain ⟨d,nn,diff,same⟩ := v.diverge (by omega) big (by omega) block.tail
  refine ⟨_,_,by omega,by omega,?_,same.sub (by omega),diff⟩
  by_contra! far
  let z := a+u
  let P : ℤ := h-u
  have ze : z = a+u := rfl
  have pe : P = (h:ℤ)-u := rfl
  obtain ⟨b,lo,up,two⟩ := v.windows (z+3*P+B) (by omega) 2 le_rfl (by have := v.top; omega)
  have cu : CuAt w b P := by
    refine ⟨by omega,?_⟩
    intro i lb ub
    have e := same (i-(a+u+k+d)) (by omega) (by omega)
    rwa [show a+u+k+d+(i-(a+u+k+d)) = i by omega,
      show a+h+k+d+(i-(a+u+k+d)) = i+P by omega] at e
  have := v.force _ _ (by omega) (by omega) cu
  omega

theorem Actual.no_local_flow (v : Actual w B M) {N : ℕ} {f : ℕ → ℕ}
    (large : 2*B ≤ N) (moves : Flow f N)
    (determined : ∀ d : ℕ, ∃ k : ℤ, B < k ∧ ∀ a b : ℕ, N ≤ a → N ≤ b →
      a ≤ f a+d → b ≤ f b+d → Tail w w a b k → w a = w b) : False := by
  apply finite_width moves
  intro d
  obtain ⟨k,big,rule⟩ := determined d
  obtain ⟨H,hp,dup⟩ := v.forgets big
  refine ⟨H.toNat,by omega,?_⟩
  intro a late
  obtain ⟨i,j,l,lt,r,h,ne⟩ := dup a (by omega)
  by_contra! bad
  have i0 : (i.toNat:ℤ) = i := by omega
  have j0 : (j.toNat:ℤ) = j := by omega
  apply ne
  have := rule i.toNat j.toNat (by omega) (by omega)
    (bad _ (by omega) (by omega)) (bad _ (by omega) (by omega)) (by rwa [i0,j0])
  rwa [i0,j0] at this
lemma ExitAt.gapBack (e : ExitAt w t p) (h : GapAtEnd w t m) :
    GapAtEnd w (t-2*p) m := by
  have pp := e.least.1.1
  have start := h.short e.two (by omega)
  have zero := h.1
  have cp (i : ℤ) (lo : t-2*p-m ≤ i) (hi : i < t-2*p) : w i = w (i+2*p) := by
    rw [e.least.1.2 i (by omega) (by omega),e.least.1.2 (i+p) (by omega) (by omega)]
    congr 1
    omega
  refine ⟨zero,?_,?_⟩
  · rw [cp _ le_rfl (by omega),show t-2*p-m+2*p = t-m by omega,h.2.1]
  intro i lo hi low
  rw [cp _ (by omega) hi] at low
  exact h.2.2 _ (by omega) (by omega) low
end FiniteMemoryCuts
end

section
section ChargeTheCuts
variable {w : Line} {B M t a b k p q L lag c : ℤ} {m : ℕ} {S : ℤ → Prop}

private structure Debit (w : Line) (B lag : ℤ) (m : ℕ) (S : ℤ → Prop) (t c : ℤ) : Prop where
  prev : 0 ≤ c
  step : c ≤ t
  live : S c
  due : ∃ p, ExitAt w t p ∧ 2*B ≤ t-3*p ∧ c = t-3*p+lag ∧ GapAtEnd w t m
lemma ExitAt.same_charge (v : Actual w B M) (u : ExitAt w a p) (z : ExitAt w b q)
    (late : 2*B ≤ a-3*p) (eq : a-3*p = b-3*q)
    (h : GapAtEnd w a m) (g : GapAtEnd w b m) : a = b := by
  have e : p = q := by
    apply v.labels late
    · rwa [show a-3*p+3*p = a by omega]
    · rwa [show a-3*p+3*q = b by omega]
    · rw [show a-3*p+p = a-2*p by omega]
      exact u.gapBack h
    rw [show a-3*p+q = b-2*q by omega]
    exact z.gapBack g
  omega
lemma Debit.unique (f : Debit w B lag m S a c) (g : Debit w B lag m S b c)
    (v : Actual w B M) : a = b := by
  obtain ⟨p,u,late,e,h⟩ := f.due
  obtain ⟨q,z,_,eq,two⟩ := g.due
  exact ExitAt.same_charge v u z late (by omega) h two
private def PaidAt (w : Line) (B lag : ℤ) (m : ℕ) (S : ℤ → Prop) (t c : ℤ) :=
  (S t ∧ Debit w B lag m S t c) ∨ (¬ S t ∧ t = c)
lemma PaidAt.unique (f : PaidAt w B lag m S a c) (g : PaidAt w B lag m S b c)
    (v : Actual w B M) : a = b := by
  rcases f with ⟨_,u⟩|⟨bad,rfl⟩ <;> rcases g with ⟨_,h⟩|⟨off,eq⟩
  · exact u.unique h v
  · exact (off (eq.symm ▸ u.live)).elim
  · exact (bad h.live).elim
  exact eq.symm
lemma PaidAt.different (f : PaidAt w B lag m S a c) (v : Actual w B M)
    (la : 2*B ≤ b) (low : w b = 2) (same : Tail w w a b k)
    (on : S a) (le : a+lag ≤ c+k) : False := by
  rcases f with ⟨_,u⟩|⟨off,_⟩
  · obtain ⟨p,e,_,h,_⟩ := u.due
    have cu := same.cube e.least.1 (by omega)
    have := v.bp
    have := v.force _ _ (by omega) (v.cube_fits la cu) cu
    omega
  exact off on

theorem Actual.no_debits (v : Actual w B M) (big : 2*B ≤ L)
    (detect : ∀ i j, L ≤ i → L ≤ j → Tail w w i j L → w i = 3 → w j = 2 → S i)
    (source : ∀ t, L ≤ t → S t → ∃ c, Debit w B lag m S t c) : False := by
  classical
  have bp := v.bp
  let N := L.toNat
  have ndef : (N:ℤ) = L := by dsimp [N]; omega
  have ex (n : ℕ) (late : N ≤ n) : ∃ c : ℕ, PaidAt w B lag m S n c := by
    by_cases he : S n
    · obtain ⟨t,d⟩ := source n (by omega) he
      exact ⟨t.toNat,Or.inl ⟨he,by rwa [Int.toNat_of_nonneg d.prev]⟩⟩
    exact ⟨n,Or.inr ⟨he,rfl⟩⟩
  choose! f hf using ex
  have moves : F1.Flow f N := by
    constructor
    · intro n hi
      rcases hf _ hi with ⟨_,u⟩|⟨_,eq⟩
      · have := u.step
        omega
      omega
    intro i il j jl eq
    have u := hf i il
    rw [eq] at u
    have := u.unique (hf j jl) v
    omega
  apply v.no_local_flow (by omega : 2*B ≤ N) moves
  intro d
  let k : ℤ := max L (d+lag)
  have kl : L ≤ k := le_max_left _ _
  have kd : d+lag ≤ k := le_max_right _ _
  refine ⟨k,by omega,?_⟩
  intro i j il jl is js same
  by_contra ne
  rcases (v.law i (by omega)).mismatch (v.law j (by omega))
      (same.sub (by omega)) ne with ⟨a,b⟩|⟨a,b⟩
  · exact (hf i il).different v (by omega) b same
      (detect _ _ (by omega) (by omega) (same.sub kl) a b) (by omega)
  exact (hf j jl).different v (by omega) a same.flip
    (detect _ _ (by omega) (by omega) (same.flip.sub kl) b a) (by omega)
end ChargeTheCuts
end

section
section NoBackwardExtension
variable {w : Line} {A : Marker} {a b j p s f B M t : ℤ}
lemma CuAt.extendLeft (cu : CuAt w t p) {d : ℤ} (nn : 0 ≤ d)
    (same : Tail w w (t-3*p) (t-2*p) d) : CuAt w (t-d) p := by
  refine ⟨cu.1,?_⟩
  intro i lo hi
  by_cases late : t-3*p ≤ i
  · exact cu.2 _ late (by omega)
  have h := same (i-(t-3*p)) (by omega) (by omega)
  rwa [show t-3*p+(i-(t-3*p)) = i by omega,
    show t-2*p+(i-(t-3*p)) = i+p by omega] at h
end NoBackwardExtension
end

section
section ForcedDouble
variable {w : Line} {B M t p : ℤ}
lemma CuAt.earlier_non_two (cu : CuAt w t p) (v : Actual w B M)
    (late : B < t) (fit : 3*p < t) (low : w (t-1) = 2) : w (t-3*p-1) ≠ 2 := by
  intro prev
  have pp := cu.1
  have eq : Tail w w (t-3*p) (t-2*p) 1 := by
    intro i l r
    rw [show i= -1 by omega,← sub_eq_add_neg,← sub_eq_add_neg,prev,
      cu.2 _ (by omega) (by omega),cu.2 (t-2*p-1+p) (by omega) (by omega),
      show t-2*p-1+p+p = t-1 by omega,low]
  have := v.force _ _ (by omega) (by omega) (cu.extendLeft (by omega) eq)
  omega

theorem Actual.double_three (v : Actual w B 3) (N : ℤ) :
    ∃ t, N ≤ t ∧ w t = 3 ∧ w (t+1) = 3 := by
  by_contra! isolated
  have bp := v.bp
  obtain ⟨K,big,hi⟩ := v.initial_cubes (2*B).toNat
  let L := max (N+1) (2*B+3*K+1)
  have le : N+1 ≤ L := le_max_left _ _
  have far : 2*B+3*K+1 ≤ L := le_max_right _ _
  apply v.no_debits (lag:= -1) (m:=1) (S:=fun i => w i = 3) (L:=L) (by omega)
  · exact fun _ _ _ _ _ h _ => h
  intro t l hit
  change w t = 3 at hit
  obtain ⟨p,fit,cu⟩ := v.least (by omega) hit
  have pp := cu.1.1
  have start : 2*B < t-3*p := by
    by_contra! small
    have := hi (t-3*p) p (by omega) (by omega) (by rw [sub_add_cancel]; exact cu.1)
    omega
  have low : w (t-1) = 2 := by
    have := (v.law (t-1) (by omega)).bounds
    by_contra ne
    have e := isolated (t-1) (by omega) (by omega)
    rw [sub_add_cancel] at e
    exact e hit
  have after : w (t+1) = 2 := by
    have := (v.law (t+1) (by omega)).bounds
    have := isolated t (by omega) hit
    omega
  obtain ⟨u,h,_,_,gap,exit⟩ := v.align (by omega) fit cu.1
    ⟨t-1,by omega,by omega,low⟩
  have eq : u = t := by
    by_contra ne
    exact gap _ (by omega) (by omega) after
  subst u
  have above := cu.1.earlier_non_two v (by omega) (by omega) low
  have := (v.law (t-3*p-1) (by omega)).bounds
  refine ⟨t-3*p-1,by omega,by omega,?_,p,exit,by omega,by omega,
    by decide,by simpa using low,?_⟩
  · omega
  intro i l r
  omega
end ForcedDouble
end

section
namespace Duo

/- Finding a pair of markers over the binary alphabet -/

private abbrev Past := ℕ → ℤ
private def Tile (x : Past) (a p : ℕ) : Prop :=
  0 < p ∧ ∀ i < 2*p, x (a+i) = x (a+i+p)
private def digit : List ℤ → ℕ → ℤ
  | [], _ => 0
  | z :: _, 0 => z
  | _ :: zs, i+1 => digit zs i
lemma dig_left (A B : List ℤ) (i : ℕ) (hi : i < A.length) :
    digit (A ++ B) i = digit A i := by
  induction A generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.length_cons] at hi
      exact ih i (by omega)
lemma dig_right (A B : List ℤ) (i : ℕ) :
    digit (A ++ B) (i + A.length) = digit B i := by
  induction A with
  | nil => rfl
  | cons z zs ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    exact ih
lemma shift_right {x : Past} {a p : ℕ} (h : Tile x a p)
    (eq : x a = x (a+3*p)) : Tile x (a+1) p := by
  have pos := h.1
  refine ⟨pos,?_⟩
  intro i hi
  by_cases e : i+1 < 2*p
  · rw [show a+1+i = a+(i+1) by omega]
    exact h.2 _ e
  · have u := h.2 0 (by omega)
    have v := h.2 p (by omega)
    rw [show a+1+i = a+p+p by omega,show a+p+p+p = a+3*p by omega]
    exact (u.trans v).symm.trans eq
private def End332 (x : Past) (t : ℕ) : Prop :=
  3 ≤ t ∧ x (t-2) = 3 ∧ x (t-1) = 3 ∧ x t = 2
private def Occurs (x : Past) (i : ℕ) (V : List ℤ) : Prop :=
  ∀ u < V.length, x (i+u) = digit V u

private structure Data where
  x : Past
  length : ℕ
private abbrev letter (L : Data) := L.x
private def Bits (L : Data) := ∀ t, 0 < t → letter L t = 2 ∨ letter L t = 3
private def Witness (L : Data) := ∀ t, L.length < t → letter L t = 3 →
  ∃ a p, t = a+3*p+1 ∧ Tile (letter L) (a+1) p

private structure outputs (L : Data) : Prop where
  force : ∀ a p, L.length ≤ a+3*p → Tile (letter L) (a+1) p → letter L (a+3*p+1) = 3
  ban : ∀ t, L.length < t → letter L t = 3 → letter L (t+1) = 3 → letter L (t+2) = 3 → False
lemma letter_binary {L : Data} (h : Bits L) : Bits L := h
lemma forward_witness {L : Data} (h : Witness L) : Witness L := h
private abbrev forward_force {L : Data} (h : outputs L) := h.force
private abbrev no_three_letters {L : Data} (h : outputs L) := h.ban
lemma square332 {L : Data} {t r : ℕ}
    (pos : 0 < r) (fit : 2*r ≤ t)
    (sq : ∀ z, t < z+r → z ≤ t → letter L z = letter L (z-r))
    (h : End332 (letter L) t) :
    3 ≤ r ∧ End332 (letter L) (t-r) := by
  obtain ⟨_,a,b,c⟩ := h
  have bound : 3 ≤ r := by
    have e := sq t (by omega) le_rfl
    by_contra! small
    rcases show t-r = t-1 ∨ t-r = t-2 by omega with q|q <;>
      rw [q] at e <;> omega
  refine ⟨bound,by omega,?_,?_,(sq t (by omega) le_rfl).symm.trans c⟩
  · rw [show t-r-2 = t-2-r by omega,← sq (t-2) (by omega) (by omega),a]
  · rw [show t-r-1 = t-1-r by omega,← sq (t-1) (by omega) (by omega),b]
section RecurrentPrefixes
private def RecurrentFactor (x : Past) (V : List ℤ) : Prop :=
  ∀ N, ∃ i ≥ N, ∀ j < V.length, x (i+j) = digit V j
lemma occ_snoc {x : Past} {i : ℕ} {V : List ℤ} {c : ℤ}
    (h : Occurs x i V) (e : x (i+V.length) = c) : Occurs x i (V++[c]) := by
  intro j hj
  by_cases w : j < V.length
  · rw [dig_left _ _ _ w]
    exact h j w
  · simp only [List.length_append,List.length_cons,List.length_nil] at hj
    rw [show j = V.length by omega,e]
    have d := dig_right V [c] 0
    rw [Nat.zero_add] at d
    exact d.symm
private def NoPartial (V : List ℤ) : Prop :=
  ∀ p : Fin V.length, 0 < p.val → 2*p.val < V.length →
    ∃ i : Fin V.length, V.length ≤ i.val+3*p.val ∧ i.val+p.val < V.length ∧
      digit V i.val ≠ digit V (i.val+p.val)
private instance (V : List ℤ) : Decidable (NoPartial V) := by
  unfold NoPartial
  infer_instance
lemma partial_bound {x : Past} {V : List ℤ} {i a p : ℕ}
    (none : NoPartial V) (occ : Occurs x i V)
    (line : i+V.length = a+3*p+1) (h : Tile x (a+1) p) :
    V.length ≤ 2*p := by
  by_contra! small
  obtain ⟨j,ge,lt,ne⟩ := none ⟨p,by omega⟩ h.1 small
  dsimp only at ge lt ne
  apply ne
  rw [← occ j.val j.isLt,← occ (j.val+p) lt,← Nat.add_assoc]
  have u := h.2 (i+j.val-(a+1)) (by omega)
  rwa [show a+1+(i+j.val-(a+1)) = i+j.val by omega] at u
lemma two_copies {x : Past} {a p : ℕ}
    (h : Tile x a p) : x a = x (a+p+p) := by
  have pos := h.1
  exact (h.2 0 (by omega)).trans (h.2 p (by omega))
lemma earlier_alternative {L : Data} (hn : Witness L)
    (out : outputs L) {V : List ℤ} (none : NoPartial V)
    {N : ℕ} (late : L.length < N) (size : V.length ≤ N)
    (always : ∀ i ≥ N, Occurs (letter L) i V → letter L (i+V.length) = 3)
    (i : ℕ) (big : 2*N ≤ i) (occ : Occurs (letter L) i V) :
    letter L (i+V.length+1) = 3 ∧
    ∃ j, 3*j+N ≥ 2*i ∧ N ≤ j ∧ Occurs (letter L) j V ∧
      letter L (j+V.length+1) ≠ 3 := by
  have three := always i (by omega) occ
  obtain ⟨a,p,line,h⟩ := forward_witness hn (i+V.length) (by omega) three
  have lim := partial_bound none occ line h
  let j := i-p
  have ge : N ≤ j := by omega
  have prev : Occurs (letter L) j V := by
    intro b hb
    have u := h.2 (j+b-(a+1)) (by omega)
    rw [show a+1+(j+b-(a+1)) = j+b by omega,
        show j+b+p = i+b by omega] at u
    exact u.trans (occ b hb)
  have eq := two_copies h
  rw [show a+1+p+p = j+V.length by omega,always j ge prev] at eq
  have h' := shift_right h (by rw [show a+1+3*p = i+V.length by omega,eq,three])
  have next3 := forward_force out (a+1) p (by omega) h'
  rw [show a+1+3*p+1 = i+V.length+1 by omega] at next3
  refine ⟨next3,j,by omega,ge,prev,?_⟩
  intro nextPrev
  have e := two_copies h'
  rw [show a+1+1+p+p = j+V.length+1 by omega,nextPrev] at e
  have h'' := shift_right h' (by rw [show a+1+1+3*p = i+V.length+1 by omega,e,next3])
  have bad := forward_force out (a+1+1) p (by omega) h''
  rw [show a+1+1+3*p+1 = i+V.length+2 by omega] at bad
  exact no_three_letters out (i+V.length) (by omega) three next3 bad
lemma recurring_two {L : Data} (hn : Witness L)
    (out : outputs L) (inv : Bits L)
    {V : List ℤ} (recV : RecurrentFactor (letter L) V) (none : NoPartial V) :
    RecurrentFactor (letter L) (V++[2]) := by
  intro b
  by_contra h
  let N := b+L.length+V.length+1
  have always (i : ℕ) (hi : N ≤ i) (o : Occurs (letter L) i V) :
      letter L (i+V.length) = 3 := by
    rcases letter_binary inv (i+V.length) (by omega) with two|three
    · exact (h ⟨i,by omega,occ_snoc o two⟩).elim
    · exact three
  have move := earlier_alternative hn out none (N := N) (by omega) (by omega) always
  obtain ⟨i,big,occ⟩ := recV (4*N)
  obtain ⟨_,j,ge,_,prev,not3⟩ := move i (by omega) occ
  exact not3 (move j (by omega) prev).1
end RecurrentPrefixes

section DoubleReturn
private def FullTriple (V : List ℤ) (p : ℕ) : Prop :=
  0 < p ∧ 3*p ≤ V.length ∧ ∀ j : Fin (2*p),
    digit V (V.length-3*p+j.val) = digit V (V.length-3*p+j.val+p)
private instance (V : List ℤ) (p : ℕ) : Decidable (FullTriple V p) := by
  unfold FullTriple
  infer_instance
lemma recurring_three {L : Data} (out : outputs L)
    {V : List ℤ} (recV : RecurrentFactor (letter L) V) {p : ℕ}
    (test : FullTriple V p) : RecurrentFactor (letter L) (V++[3]) := by
  intro b
  obtain ⟨i,hi,occ⟩ := recV (b+L.length+1)
  obtain ⟨pos,lim,ag⟩ := test
  let a := i+V.length-3*p-1
  have tile : Tile (letter L) (a+1) p := by
    refine ⟨pos,?_⟩
    intro j hj
    have e := ag ⟨j,hj⟩
    change digit V (V.length-3*p+j) = digit V (V.length-3*p+j+p) at e
    rw [show a+1+j = i+(V.length-3*p+j) by omega, Nat.add_assoc i,
      occ _ (by omega),occ _ (by omega)]
    exact e
  have val := forward_force out a p (by omega) tile
  rw [show a+3*p+1 = i+V.length by omega] at val
  exact ⟨i,by omega,occ_snoc occ val⟩
private def transitionCheck (V : List ℤ) : ℕ → Bool
  | 0 => decide (NoPartial V)
  | p+1 => decide (FullTriple V (p+1))
private def emits : ℕ → ℤ
  | 0 => 2
  | _+1 => 3
private def checkedSteps : List ℤ → List ℕ → Bool
  | _, [] => true
  | V, p::ps => transitionCheck V p && checkedSteps (V++[emits p]) ps
lemma follow_checked {L : Data} (hn : Witness L)
    (out : outputs L) (inv : Bits L)
    {V : List ℤ} (recV : RecurrentFactor (letter L) V)
    (ps : List ℕ) (ok : checkedSteps V ps = true) :
    RecurrentFactor (letter L) (V++ps.map emits) := by
  induction ps generalizing V with
  | nil => simpa using recV
  | cons p ps ih =>
    rw [checkedSteps,Bool.and_eq_true] at ok
    have stepV : RecurrentFactor (letter L) (V++[emits p]) := by
      cases p with
      | zero =>
        exact recurring_two hn out inv recV (of_decide_eq_true ok.1)
      | succ p =>
        exact recurring_three out recV (p := p+1) (of_decide_eq_true ok.1)
    simpa only [List.map_cons,List.append_assoc,List.singleton_append] using ih stepV ok.2
private def gapSteps : List ℕ := [0,0,0,1,0,0,0,1,0,0,0,1,4]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma two_steps_checked :
    checkedSteps [3,3] (gapSteps++gapSteps) = true := by
  decide +kernel
private def BasicGap : List ℤ := [2,2,2,3,2,2,2,3,2,2,2,3,3]
end DoubleReturn
end Duo
end

section
namespace Duo
namespace BinaryPair
variable {X : Past} {W U V : List ℤ} {i j n g : ℕ}
private def EndSquare (X : Past) (t r : ℕ) : Prop :=
  0 < r ∧ 2*r ≤ t ∧ ∀ z, t < z+r → z ≤ t → X z = X (z-r)
private def Stiff (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, Occurs X i W → ∀ r, EndSquare X (i+W.length-1) r → W.length ≤ r
private def Apart (X : Past) (U V : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, ∀ j ≥ N, Occurs X i U → Occurs X j V →
    i+U.length ≤ j ∨ j+V.length ≤ i
private def Marker (X : Past) (W : List ℤ) : Prop :=
  0 < W.length ∧ W.length ≤ 12 ∧ digit W (W.length-1) = 2 ∧
  RecurrentFactor X W ∧ Stiff X W
private def Pair (X : Past) : Prop :=
  ∃ U V, Marker X U ∧ Marker X V ∧ Apart X U V
private def Inside (U V : List ℤ) (n : ℕ) : Prop :=
  n+V.length ≤ U.length ∧ ∀ j : Fin V.length, digit U (n+j.val) = digit V j.val
private instance (U V : List ℤ) (n : ℕ) : Decidable (Inside U V n) := by
  unfold Inside
  infer_instance
lemma from_inside (h : Occurs X i U) (part : Inside U V n) :
    Occurs X (i+n) V := by
  intro k hk
  have lim := part.1
  rw [Nat.add_assoc,h _ (by omega)]
  exact part.2 ⟨k,hk⟩
lemma again (h : RecurrentFactor X U) (part : Inside U V n) :
    RecurrentFactor X V := by
  intro N
  obtain ⟨a,ha,occ⟩ := h N
  exact ⟨a+n,by omega,from_inside occ part⟩
private def Anchor (W : List ℤ) : Prop :=
  0 < W.length ∧ W.length ≤ 12 ∧ digit W (W.length-1) = 2 ∧
  ∀ d : Fin W.length, 0 < d.val →
    ∃ u : Fin W.length, u.val+d.val < W.length ∧ W.length ≤ u.val+2*d.val ∧
      digit W u.val ≠ digit W (u.val+d.val)
private def Incompatible (U V : List ℤ) : Prop :=
  ∀ a : Fin U.length, ∃ b : Fin V.length,
    a.val+b.val < U.length ∧ digit U (a.val+b.val) ≠ digit V b.val
private instance (W : List ℤ) : Decidable (Anchor W) := by
  unfold Anchor
  infer_instance
private instance (U V : List ℤ) : Decidable (Incompatible U V) := by
  unfold Incompatible
  infer_instance

theorem anchor_mark (recW : RecurrentFactor X W) (test : Anchor W) :
    Marker X W := by
  obtain ⟨pos,lim,last,ex⟩ := test
  refine ⟨pos,lim,last,recW,1,?_⟩
  intro a ha occ d sq
  obtain ⟨dp,_,same⟩ := sq
  by_contra! dh
  obtain ⟨u,lo,hi,ne⟩ := ex ⟨d,dh⟩ dp
  change u.val+d < W.length at lo
  change W.length ≤ u.val+2*d at hi
  change digit W u.val ≠ digit W (u.val+d) at ne
  have h := same (a+(u.val+d)) (by omega) (by omega)
  rw [show a+(u.val+d)-d = a+u.val by omega,occ _ lo,occ _ u.isLt] at h
  exact ne h.symm

theorem no_meet (test : Incompatible U V) (hu : Occurs X i U)
    (hv : Occurs X j V) (low : i ≤ j) : i+U.length ≤ j := by
  by_contra! bad
  obtain ⟨v,lt,ne⟩ := test ⟨j-i,by omega⟩
  change j-i+v.val < U.length at lt
  change digit U (j-i+v.val) ≠ digit V v.val at ne
  apply ne
  rw [← hu _ lt,show i+(j-i+v.val) = j+v.val by omega,hv _ v.isLt]

theorem by_anchors (ru : RecurrentFactor X U) (rv : RecurrentFactor X V)
    (tests : Anchor U ∧ Anchor V ∧ Incompatible U V ∧ Incompatible V U) :
    Pair X := by
  obtain ⟨au,av,uv,vu⟩ := tests
  refine ⟨U,V,anchor_mark ru au,anchor_mark rv av,0,?_⟩
  intro a _ b _ o u
  rcases le_total a b with ab | ba
  · exact Or.inl (no_meet uv o u ab)
  · exact Or.inr (no_meet vu u o ba)
private def Guard (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, X i = 3 → X (i+1) = 3 → Occurs X i W
private def Sealed (W : List ℤ) : Prop :=
  3 ≤ W.length ∧ W.length ≤ 12 ∧ digit W (W.length-3) = 3 ∧
    digit W (W.length-2) = 3 ∧ digit W (W.length-1) = 2 ∧
    ∀ j : Fin W.length, j.val+3 < W.length →
      (2 ≤ j.val → digit W (j.val-2) = 3) →
      (1 ≤ j.val → digit W (j.val-1) = 3) →
      digit W j.val = 2 → digit W (j.val+1) = 2 → digit W (j.val+2) = 2 → False
private instance (W : List ℤ) : Decidable (Sealed W) := by
  unfold Sealed
  infer_instance
private def Different (U V : List ℤ) : Prop :=
  ∃ j : Fin U.length, j.val < V.length ∧
    digit U (U.length-1-j.val) ≠ digit V (V.length-1-j.val)
private instance (U V : List ℤ) : Decidable (Different U V) := by
  unfold Different
  infer_instance
private def Alone (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, Occurs X i W →
    End332 X (i+W.length-1) ∧ ∀ s, i ≤ s → s < i+W.length-1 → ¬ End332 X s

theorem only_last (guard : Guard X [3,3,2,2,2]) (test : Sealed W) :
    Alone X W := by
  obtain ⟨N,force⟩ := guard
  obtain ⟨size,_,u,v,w,miss⟩ := test
  refine ⟨N+3,?_⟩
  intro a ha h
  refine ⟨⟨by omega,?_,?_,?_⟩,?_⟩
  · rw [show a+W.length-1-2 = a+(W.length-3) by omega,h _ (by omega),u]
  · rw [show a+W.length-1-1 = a+(W.length-2) by omega,h _ (by omega),v]
  · rw [show a+W.length-1 = a+(W.length-1) by omega,h _ (by omega),w]
  intro s lo hi e
  obtain ⟨_,s₁,s₂,s₃⟩ := e
  have gap : s+3 ≤ a+W.length-1 := by
    by_contra! short
    rcases show s = a+(W.length-3) ∨ s = a+(W.length-2) by omega with hs | hs
    · rw [hs,h _ (by omega),u] at s₃
      omega
    · rw [hs,h _ (by omega),v] at s₃
      omega
  have more := force (s-2) (by omega) s₁ (by rwa [show s-2+1 = s-1 by omega])
  have l₁ := more 3 (by decide)
  have l₂ := more 4 (by decide)
  change X (s-2+3) = 2 at l₁
  change X (s-2+4) = 2 at l₂
  apply miss ⟨s-a,by omega⟩ (by change s-a+3 < W.length; omega)
  · change 2 ≤ s-a → digit W (s-a-2) = 3
    intro le
    rw [← h (s-a-2) (by omega),show a+(s-a-2) = s-2 by omega,s₁]
  · change 1 ≤ s-a → digit W (s-a-1) = 3
    intro le
    rw [← h (s-a-1) (by omega),show a+(s-a-1) = s-1 by omega,s₂]
  · change digit W (s-a) = 2
    rw [← h (s-a) (by omega),show a+(s-a) = s by omega,s₃]
  · change digit W (s-a+1) = 2
    rw [← h (s-a+1) (by omega),show a+(s-a+1) = s-2+3 by omega,l₁]
  · change digit W (s-a+2) = 2
    rw [← h (s-a+2) (by omega),show a+(s-a+2) = s-2+4 by omega,l₂]

theorem alone_stiff {L : Data} (only : Alone (letter L) W) :
    Stiff (letter L) W := by
  obtain ⟨N,rule⟩ := only
  refine ⟨N+1,?_⟩
  intro a ha h d sq
  obtain ⟨e,absent⟩ := rule a (by omega) h
  have back := (square332 sq.1 sq.2.1 sq.2.2 e).2
  have dp := sq.1
  by_contra! lt
  exact absent _ (by omega) (by omega) back

theorem both_alone (one : Alone X U) (other : Alone X V)
    (diff : Different U V) : Apart X U V := by
  obtain ⟨N,fst⟩ := one
  obtain ⟨M,snd⟩ := other
  refine ⟨N+M+1,?_⟩
  intro a ha b hb u v
  obtain ⟨x₁,x₂⟩ := fst a (by omega) u
  obtain ⟨y₁,y₂⟩ := snd b (by omega) v
  by_contra! meet
  rcases lt_trichotomy (a+U.length-1) (b+V.length-1) with lt | eq | gt
  · exact y₂ _ (by omega) lt x₁
  · obtain ⟨s,lo,ne⟩ := diff
    have su := s.isLt
    apply ne
    rw [← u (U.length-1-s.val) (by omega),← v (V.length-1-s.val) (by omega),
        show a+(U.length-1-s.val) = b+(V.length-1-s.val) by omega]
  · exact x₂ _ (by omega) gt y₁

theorem by_seals {L : Data} (guard : Guard (letter L) [3,3,2,2,2])
    (ru : RecurrentFactor (letter L) U) (rv : RecurrentFactor (letter L) V)
    (tests : Sealed U ∧ Sealed V ∧ Different U V) :
    Pair (letter L) := by
  obtain ⟨au,av,ne⟩ := tests
  have su := only_last guard au
  have sv := only_last guard av
  obtain ⟨ul,uh,_,_,ue,_⟩ := au
  obtain ⟨vl,vh,_,_,ve,_⟩ := av
  exact ⟨U,V,⟨by omega,uh,ue,ru,alone_stiff su⟩,
    ⟨by omega,vh,ve,rv,alone_stiff sv⟩,both_alone su sv ne⟩
private def missing (W : List ℤ) (p : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => decide (W.length ≤ k+3*p ∧ digit W k ≠ digit W (k+p)) || missing W p k
private def blockedBelow (W : List ℤ) : ℕ → Bool
  | 0 => true
  | p+1 => missing W (p+1) (W.length-(p+1)) && blockedBelow W p
private def certify : List ℤ → List ℕ → Bool
  | _, [] => true
  | W, 0::ps => blockedBelow W ((W.length-1)/2) && certify (W++[2]) ps
  | W, (p+1)::ps => decide (FullTriple W (p+1)) && certify (W++[3]) ps
lemma missing_ok {p k : ℕ} (h : missing W p k = true) :
    ∃ j < k, W.length ≤ j+3*p ∧ digit W j ≠ digit W (j+p) := by
  induction k with
  | zero => simp [missing] at h
  | succ k ih =>
    rw [missing,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨k,by omega,of_decide_eq_true h⟩
    · obtain ⟨j,lt,bad⟩ := ih h
      exact ⟨j,by omega,bad⟩
lemma blocked_ok {p k : ℕ} (h : blockedBelow W k = true)
    (pos : 0 < p) (lim : p ≤ k) :
    missing W p (W.length-p) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [blockedBelow,Bool.and_eq_true] at h
    by_cases eq : p = k+1
    · rw [eq]
      exact h.1
    · exact ih h.2 (by omega)
lemma small_ok (h : blockedBelow W ((W.length-1)/2) = true) :
    NoPartial W := by
  intro p pos low
  obtain ⟨j,lt,ge,bad⟩ := missing_ok (blocked_ok h pos (by omega))
  exact ⟨⟨j,by omega⟩,ge,by change j+p.val < W.length; omega,bad⟩
lemma certify_ok {ps : List ℕ} (test : certify W ps = true) :
    checkedSteps W ps = true := by
  induction ps generalizing W with
  | nil => rfl
  | cons p ps ih =>
    rw [checkedSteps,Bool.and_eq_true]
    cases p with
    | zero =>
      rw [certify,Bool.and_eq_true] at test
      exact ⟨decide_eq_true (small_ok test.1),ih test.2⟩
    | succ p =>
      rw [certify,Bool.and_eq_true] at test
      exact ⟨test.1,ih test.2⟩
variable {L : Data}

theorem force_suffix (hn : Witness L) (out : outputs L)
    (inv : Bits L) (h : RecurrentFactor (letter L) W)
    (ps : List ℕ) (pos : ℕ)
    (ok : certify W ps = true) (part : Inside (W++ps.map emits) V pos) :
    RecurrentFactor (letter L) V :=
  again (follow_checked hn out inv h ps (certify_ok ok)) part
private def Excluded (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, ¬ Occurs X i W
lemma eventually_omit (h : ¬ RecurrentFactor X W) : Excluded X W := by
  by_contra bad
  apply h
  intro N
  by_contra no
  exact bad ⟨N,fun i hi occ => no ⟨i,hi,occ⟩⟩
lemma force_two (inv : Bits L)
    (h : Guard (letter L) W) (bad : Excluded (letter L) (W++[3])) :
    Guard (letter L) (W++[2]) := by
  obtain ⟨N,f⟩ := h
  obtain ⟨M,g⟩ := bad
  refine ⟨N+M+1,?_⟩
  intro a ha u v
  have occ := f a (by omega) u v
  rcases letter_binary inv (a+W.length) (by omega) with two | three
  · exact occ_snoc occ two
  · exact (g a (by omega) (occ_snoc occ three)).elim
lemma start_guard (out : outputs L) (inv : Bits L) :
    Guard (letter L) [3,3,2] := by
  refine ⟨L.length+1,?_⟩
  intro a ha u v
  have two : letter L (a+2) = 2 := by
    rcases letter_binary inv (a+2) (by omega) with two | three
    · exact two
    · exact (no_three_letters out a (by omega) u v three).elim
  intro k hk
  change k < 3 at hk
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
  · exact u
  · exact v
  · exact two
end BinaryPair
end Duo
end

section
namespace Duo.BinaryPair
variable {L : Data} {X : Past} {W U V : List ℤ} {i j n g : ℕ}
private def firstMark : List ℤ := [3,3,2,2,2,3,2]
private def lastMark : List ℤ := [2,3,2,2,2,3,2,2,2,3,3,2]
private def alt1 : List ℤ := [3,3,2,3]
private def target1 : List ℤ := [3,3,2,3,2,2,2,3,2]
private def cert1 : List ℕ := [0,0,0,1,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified1 : certify alt1 cert1 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut1 : Inside (alt1++cert1.map emits) target1 0 := by
  decide +kernel

theorem omit1 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) firstMark)
    (np : ¬ Pair (letter L)) : Excluded (letter L) alt1 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert1 0 verified1 cut1
  exact np (by_anchors ru tr (by decide +kernel))
private def alt2 : List ℤ := [3,3,2,2,3]
private def target2 : List ℤ := [3,3,2,2,3,2]
private def cert2 : List ℕ := [0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified2 : certify alt2 cert2 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut2 : Inside (alt2++cert2.map emits) target2 0 := by
  decide +kernel

theorem omit2 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) firstMark)
    (np : ¬ Pair (letter L)) : Excluded (letter L) alt2 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert2 0 verified2 cut2
  exact np (by_anchors ru tr (by decide +kernel))
private def alt5 : List ℤ := [3,3,2,2,2,3,2,3]
private def target5 : List ℤ := [3,2,2,3,2,2,2,3,3,2]
private def cert5 : List ℕ := [0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified5 : certify alt5 cert5 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut5 : Inside (alt5++cert5.map emits) target5 57 := by
  decide +kernel

theorem omit5 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt5 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert5 57 verified5 cut5
  exact np (by_seals guard ru tr (by decide +kernel))
private def alt6 : List ℤ := [3,3,2,2,2,3,2,2,3]
private def target6 : List ℤ := [3,2,3,2,2,2,3,3,2]
private def cert6 : List ℕ := [0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified6 : certify alt6 cert6 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut6 : Inside (alt6++cert6.map emits) target6 58 := by
  decide +kernel

theorem omit6 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt6 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert6 58 verified6 cut6
  exact np (by_seals guard ru tr (by decide +kernel))
private def alt9 : List ℤ := [3,3,2,2,2,3,2,2,2,3,2,3]
private def target9 : List ℤ := [3,2,2,3,3,2]
private def cert9 : List ℕ := [0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified9 : certify alt9 cert9 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut9 : Inside (alt9++cert9.map emits) target9 61 := by
  decide +kernel

theorem omit9 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt9 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert9 61 verified9 cut9
  exact np (by_seals guard ru tr (by decide +kernel))
private def alt10 : List ℤ := [3,3,2,2,2,3,2,2,2,3,2,2,3]
private def target10 : List ℤ := [3,2,3,3,2]
private def cert10 : List ℕ := [0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified10 : certify alt10 cert10 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut10 : Inside (alt10++cert10.map emits) target10 62 := by
  decide +kernel

theorem omit10 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt10 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert10 62 verified10 cut10
  exact np (by_seals guard ru tr (by decide +kernel))
private def shortGap : List ℤ := [2,2,2,3,3]
private def midGap : List ℤ := [2,2,2,3,2,2,2,3,3]
private def headGap : List ℤ := [2,2,2,3]
private def initial : List ℤ := [3,3]++BasicGap++BasicGap
lemma visible (out : outputs L) (late : L.length < i)
    (h : Occurs (letter L) i W) (p : ℕ) (hit : FullTriple W p) :
    Occurs (letter L) i (W++[3]) := by
  apply occ_snoc h
  obtain ⟨pos,lim,ag⟩ := hit
  let a := i+W.length-3*p-1
  have tile : Tile (letter L) (a+1) p := by
    refine ⟨pos,?_⟩
    intro k hk
    have e := ag ⟨k,hk⟩
    change digit W (W.length-3*p+k) = digit W (W.length-3*p+k+p) at e
    rw [show a+1+k = i+(W.length-3*p+k) by omega,Nat.add_assoc i,
      h (W.length-3*p+k) (by omega),h (W.length-3*p+k+p) (by omega)]
    exact e
  have val := forward_force out a p (by omega) tile
  rwa [show a+3*p+1 = i+W.length by omega] at val
lemma avoid (inv : Bits L) (hi : 0 < i)
    (h : Occurs (letter L) i W) (no : ¬ Occurs (letter L) i (W++[3])) :
    Occurs (letter L) i (W++[2]) := by
  rcases letter_binary inv (i+W.length) (by omega) with bit | bit
  · exact occ_snoc h bit
  · exact (no (occ_snoc h bit)).elim
private def Choices (X : Past) (N : ℕ) : Prop :=
  ∀ i ≥ N, X i = 3 → X (i+1) = 3 →
    Occurs X (i+2) shortGap ∨ Occurs X (i+2) midGap ∨ Occurs X (i+2) BasicGap

theorem choices (out : outputs L) (inv : Bits L)
    (guard : Guard (letter L) [3,3,2,2,2])
    (not5 : Excluded (letter L) alt5) (not6 : Excluded (letter L) alt6)
    (not9 : Excluded (letter L) alt9) (not10 : Excluded (letter L) alt10) :
    ∃ N, Choices (letter L) N := by
  obtain ⟨a,f⟩ := guard
  obtain ⟨b,f5⟩ := not5
  obtain ⟨c,f6⟩ := not6
  obtain ⟨d,f9⟩ := not9
  obtain ⟨e,f10⟩ := not10
  refine ⟨a+b+c+d+e+L.length+1,?_⟩
  intro t ht u v
  have late : L.length < t := by omega
  have pos : 0 < t := by omega
  have s := visible out late (f t (by omega) u v) 1 (by decide +kernel)
  rcases letter_binary inv (t+6) (by omega) with z | z
  · have s₁ := occ_snoc s (c := 2) z
    have s₂ := avoid inv pos s₁ (f5 t (by omega))
    have s₃ := avoid inv pos s₂ (f6 t (by omega))
    have r := visible out late s₃ 1 (by decide +kernel)
    rcases letter_binary inv (t+10) (by omega) with y | y
    · have r₁ := occ_snoc r (c := 2) y
      have r₂ := avoid inv pos r₁ (f9 t (by omega))
      have r₃ := avoid inv pos r₂ (f10 t (by omega))
      have r₄ := visible out late r₃ 1 (by decide +kernel)
      have r₅ := visible out late r₄ 4 (by decide +kernel)
      exact Or.inr (Or.inr (from_inside r₅ (by decide +kernel)))
    · have m := occ_snoc r (c := 3) y
      exact Or.inr (Or.inl (from_inside m (by decide +kernel)))
  · have l := occ_snoc s (c := 3) z
    exact Or.inl (from_inside l (by decide +kernel))
private def Ready (W : List ℤ) : Prop :=
  2 ≤ W.length ∧ digit W (W.length-2) = 3 ∧ digit W (W.length-1) = 3
private instance (W : List ℤ) : Decidable (Ready W) := by
  unfold Ready
  infer_instance
lemma add_right (a : Occurs X i U) (b : Occurs X (i+U.length) V) :
    Occurs X i (U++V) := by
  intro u hu
  by_cases hi : u < U.length
  · rw [dig_left _ _ _ hi]
    exact a u hi
  rw [List.length_append] at hu
  let k := u-U.length
  have eq : u = k+U.length := by dsimp [k]; omega
  rw [eq,dig_right,show i+(k+U.length) = i+U.length+k by omega]
  exact b k (by omega)
lemma continue_gap (choicesAt : Choices X n) (ge : n ≤ i)
    (h : Occurs X i W) (ready : Ready W) :
    Occurs X i (W++shortGap) ∨ Occurs X i (W++midGap) ∨
    Occurs X i (W++BasicGap) := by
  obtain ⟨size,a,b⟩ := ready
  have u : X (i+W.length-2) = 3 := by
    rw [show i+W.length-2 = i+(W.length-2) by omega,h (W.length-2) (by omega),a]
  have v : X (i+W.length-2+1) = 3 := by
    rw [show i+W.length-2+1 = i+(W.length-1) by omega,h (W.length-1) (by omega),b]
  have next := choicesAt (i+W.length-2) (by omega) u v
  rw [show i+W.length-2+2 = i+W.length by omega] at next
  rcases next with next | next | next
  · exact Or.inl (add_right h next)
  · exact Or.inr (Or.inl (add_right h next))
  · exact Or.inr (Or.inr (add_right h next))
lemma continue_first (choicesAt : Choices X n) (ge : n ≤ i)
    (h : Occurs X i W) (ready : Ready W) : Occurs X i (W++headGap) := by
  obtain ⟨size,a,b⟩ := ready
  apply add_right h
  have u : X (i+W.length-2) = 3 := by
    rw [show i+W.length-2 = i+(W.length-2) by omega,h (W.length-2) (by omega),a]
  have v : X (i+W.length-2+1) = 3 := by
    rw [show i+W.length-2+1 = i+(W.length-1) by omega,h (W.length-1) (by omega),b]
  have next := choicesAt (i+W.length-2) (by omega) u v
  rw [show i+W.length-2+2 = i+W.length by omega] at next
  rcases next with next | next | next
  · exact from_inside (n := 0) next (by decide +kernel)
  · exact from_inside (n := 0) next (by decide +kernel)
  · exact from_inside (n := 0) next (by decide +kernel)
private def Trap (W : List ℤ) (a p : ℕ) : Prop :=
  0 < p ∧ a+3*p ≤ W.length ∧ digit W a = 3 ∧ digit W (a+3*p-1) = 3 ∧
    ∀ u : Fin (2*p), digit W (a+u.val) = digit W (a+u.val+p)
private instance (W : List ℤ) (a p : ℕ) : Decidable (Trap W a p) := by
  unfold Trap
  infer_instance

theorem no_trap (out : outputs L) (late : L.length < i)
    (h : Occurs (letter L) i W) (a p : ℕ) (test : Trap W a p) : False := by
  obtain ⟨pos,fit,begin3,end3,same⟩ := test
  let b := i+a-1
  have eq : b+1 = i+a := by dsimp [b]; omega
  have tile : Tile (letter L) (b+1) p := by
    refine ⟨pos,?_⟩
    intro k hk
    rw [eq,Nat.add_assoc i a k,Nat.add_assoc i,h (a+k) (by omega),
        h (a+k+p) (by omega)]
    exact same ⟨k,hk⟩
  have first : letter L (b+1) = 3 := by
    rw [eq,h a (by omega),begin3]
  have last : letter L (b+3*p) = 3 := by
    rw [show b+3*p = i+(a+3*p-1) by omega,h (a+3*p-1) (by omega),end3]
  have next := forward_force out b p (by omega) tile
  have run := shift_right tile (by rw [show b+1+3*p = b+3*p+1 by omega,first,next])
  have extra := forward_force out (b+1) p (by omega) run
  rw [show b+1+3*p+1 = b+3*p+2 by omega] at extra
  exact no_three_letters out (b+3*p) (by omega) last next extra
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem dead (out : outputs L) (choice : Choices (letter L) n)
    (seed : RecurrentFactor (letter L) initial) : False := by
  obtain ⟨a,ha,start⟩ := seed (n+L.length+1)
  have late : L.length < a := by omega
  have ge : n ≤ a := by omega
  have h : Occurs (letter L) a initial := start
  rcases continue_gap choice ge h (by decide +kernel) with f | f | f
  · have r := continue_first choice ge f (by decide +kernel)
    exact no_trap out late r 22 5 (by decide +kernel)
  · rcases continue_gap choice ge f (by decide +kernel) with g | g | g
    · have r := continue_first choice ge g (by decide +kernel)
      exact no_trap out late r 31 5 (by decide +kernel)
    · have r := continue_first choice ge g (by decide +kernel)
      exact no_trap out late r 18 9 (by decide +kernel)
    · exact no_trap out late g 18 9 (by decide +kernel)
  · have r := continue_first choice ge f (by decide +kernel)
    exact no_trap out late r 1 13 (by decide +kernel)

theorem exists_pair (L : Data) (hn : Witness L) (inv : Bits L) (out : outputs L)
    (start : RecurrentFactor (letter L) [3,3]) : Pair (letter L) := by
  have seed : RecurrentFactor (letter L) initial :=
    follow_checked hn out inv start (gapSteps++gapSteps) two_steps_checked
  have ru : RecurrentFactor (letter L) firstMark :=
    again seed (n := 0) (by decide +kernel)
  have rv : RecurrentFactor (letter L) lastMark :=
    again seed (n := 4) (by decide +kernel)
  by_contra np
  have a := omit1 hn out inv ru np
  have b := omit2 hn out inv ru np
  have g : Guard (letter L) [3,3,2,2,2] :=
    force_two inv (force_two inv (start_guard out inv) a) b
  obtain ⟨N,step⟩ := choices out inv g (omit5 hn out inv rv g np)
    (omit6 hn out inv rv g np) (omit9 hn out inv rv g np) (omit10 hn out inv rv g np)
  exact dead out step seed
end Duo.BinaryPair
end

section
namespace Duo
variable {w : Line} {B t p K : ℤ}
private def input (w : Line) (B : ℤ) : Data := ⟨fun i => w (i-1 : ℤ),B.toNat⟩
lemma index (w : Line) (B : ℤ) (i : ℕ) : letter (input w B) i = w (i-1 : ℤ) := rfl
lemma bits (v : Actual w B 3) (stable : Stable w K) (pos : 0 < K) : Bits (input w B) := by
  intro t h
  obtain ⟨j,l,e⟩ := stable (t-1) 1 (by omega) (by omega) B
  have := (v.law j l).bounds
  have match0 := e 0 le_rfl (by decide)
  rw [add_zero,add_zero] at match0
  rw [index]
  omega
lemma witness (v : Actual w B 3) : Witness (input w B) := by
  intro t late hit
  change B.toNat < t at late
  rw [index] at hit
  obtain ⟨d,fit,cu⟩ := v.mark (t-1) (by omega) hit
  have dp := cu.1
  let a := (t-1-3*d : ℤ).toNat
  have ae : (a:ℤ) = t-1-3*d := by dsimp [a]; omega
  refine ⟨a,d.toNat,by omega,by omega,?_⟩
  intro i lo
  rw [index,index,show (↑(a+1+i:ℕ):ℤ)-1 = a+(i:ℤ) by omega,
    show (↑(a+1+i+d.toNat:ℕ):ℤ)-1 = a+(i:ℤ)+d by omega]
  exact cu.2 _ (by omega) (by omega)
lemma three (v : Actual w B 3) (late : B ≤ t) (fit : 3*p ≤ t) (cu : CuAt w t p) :
    w t = 3 := by
  have := (v.law t late).bounds
  have := v.force t p late fit cu
  omega
lemma ban (v : Actual w B 3) (late : B ≤ t)
    (a : w t = 3) (b : w (t+1) = 3) (c : w (t+2) = 3) : False := by
  have bp := v.bp
  have cu : CuAt w (t+3) 1 := by
    refine ⟨by decide,?_⟩
    intro i l r
    rcases (show i = t ∨ i = t+1 by omega) with eq|eq
    · rw [eq,a,b]
    rw [eq,b,show t+1+1 = t+2 by omega,c]
  have d := three v (by omega) (by omega) cu
  have pow : Power w (t+4) 4 1 := by
    refine ⟨by decide,?_⟩
    intro i l r
    rcases (show i = t ∨ i = t+1 ∨ i = t+2 by omega) with eq|eq|eq
    · rw [eq,a,b]
    · rw [eq,b,show t+1+1 = t+2 by omega,c]
    rw [eq,c,show t+2+1 = t+3 by omega,d]
  have := v.strong (t+4) 4 1 (by omega) (by decide) (by omega) pow
  have := (v.law (t+4) (by omega)).bounds
  omega
lemma rules (v : Actual w B 3) : outputs (input w B) := by
  constructor
  · intro a p late tile
    change B.toNat ≤ a+3*p at late
    have pp := tile.1
    rw [index,show (↑(a+3*p+1:ℕ):ℤ)-1 = a+3*(p:ℤ) by omega]
    apply three v (p:=p) (by omega) (by omega)
    refine ⟨by omega,?_⟩
    intro i lo hi
    have h := tile.2 (i-a).toNat (by omega)
    rw [index,index,show (↑(a+1+(i-a).toNat:ℕ):ℤ)-1 = i by omega,
      show (↑(a+1+(i-a).toNat+p:ℕ):ℤ)-1 = i+p by omega] at h
    exact h
  intro t l a b c
  change B.toNat < t at l
  rw [index] at a b c
  exact ban v (t:=t-1) (by omega) a (by rwa [show (t:ℤ)-1+1 = (↑(t+1:ℕ):ℤ)-1 by omega])
    (by rwa [show (t:ℤ)-1+2 = (↑(t+2:ℕ):ℤ)-1 by omega])

theorem pair (v : Actual w B 3) (stable : Stable w K) (pos : 0 < K) :
    BinaryPair.Pair (letter (input w B)) := by
  apply BinaryPair.exists_pair _ (witness v) (bits v stable pos) (rules v)
  intro N
  obtain ⟨t,hi,a,b⟩ := v.double_three N
  refine ⟨t.toNat+1,by omega,?_⟩
  intro j hj
  change j < 2 at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [index,show (↑(t.toNat+1+0:ℕ):ℤ)-1 = t by omega]
    exact a
  rw [index,show (↑(t.toNat+1+1:ℕ):ℤ)-1 = t+1 by omega]
  exact b
end Duo
end

section
namespace Duo
variable {w : Line} {A C : Marker} {W U V : List ℤ} {B M t d u K : ℤ} {i : ℕ}
private def Spells (w : Line) (W : List ℤ) (t : ℤ) : Prop :=
  ∀ r : ℕ, r < W.length → w (t-W.length+r) = digit W r
lemma spelling (e : (i:ℤ)+W.length-1 = t) :
    Occurs (letter (input w B)) i W ↔ Spells w W t := by
  unfold Occurs Spells
  simp only [index]
  have h (r : ℕ) : (↑(i+r:ℕ):ℤ)-1 = t-W.length+r := by omega
  simp only [h]
lemma Spells.tail (x : Spells w W t) (y : Spells w W u) : Tail w w t u W.length := by
  intro r lo hi
  let i := (W.length+r : ℤ).toNat
  have eq : (i:ℤ) = W.length+r := by dsimp [i]; omega
  rw [show t+r = t-W.length+i by omega,show u+r = u-W.length+i by omega,
    x i (by omega),y i (by omega)]
lemma Spells.transfer (x : Spells w W t) (e : Tail w w t u W.length) :
    Spells w W u := by
  intro i hi
  have g := e ((i:ℤ)-W.length) (by omega) (by omega)
  rw [show t+(i-W.length) = t-W.length+i by omega,
      show u+(i-W.length) = u-W.length+i by omega,x i hi] at g
  exact g.symm

private structure Represents (w : Line) (W : List ℤ) (A : Marker) : Prop where
  length : A.len = W.length
  text : Spells w W A.stop
lemma Represents.readAt (h : Represents w W A) (u : A.ends w t)
    (e : (i:ℤ)+W.length-1 = t) (B : ℤ) : Occurs (letter (input w B)) i W := by
  apply (spelling e).mpr
  apply h.text.transfer
  rwa [← h.length]
lemma as_marker (v : Actual w B M) (h : BinaryPair.Marker (letter (input w B)) W) :
    ∃ A, Represents w W A ∧ A.recurs w ∧ 0 < A.len ∧ w (A.stop-1) = 2 ∧
      EventuallyHard w A := by
  obtain ⟨pos,_,last,freq,N,stiff⟩ := h
  obtain ⟨s,_,atS⟩ := freq 1
  let A := Marker.mk ((s:ℤ)+W.length-1) W.length
  have len : A.len = W.length := rfl
  have g : Represents w W A := ⟨len,(spelling (B:=B) (i:=s) rfl).mp atS⟩
  refine ⟨A,g,?_,by omega,?_,?_⟩
  · intro L
    obtain ⟨j,l,e⟩ := freq (L.toNat+1)
    exact ⟨(j:ℤ)+W.length-1,by omega,
      g.text.tail ((spelling (B:=B) (i:=j) rfl).mp e)⟩
  · rw [show A.stop-1 = A.stop-W.length+(↑(W.length-1:ℕ):ℤ) by omega,
      g.text _ (by omega),last]
  have bp := v.bp
  refine ⟨2*B+N+W.length,?_⟩
  intro a late hit p sq
  let j := (a+1-W.length).toNat
  have je : (j:ℤ)+W.length-1 = a := by dsimp [j]; omega
  have fit := v.square_fits (by omega) sq
  have pp := sq.1
  have cut : BinaryPair.EndSquare (letter (input w B)) (j+W.length-1) p.toNat := by
    refine ⟨by omega,by omega,?_⟩
    intro k lo hi
    have rep := sq.2 ((k:ℤ)-1-p) (by omega) (by omega)
    rw [index,index,show (↑(k-p.toNat:ℕ):ℤ)-1 = k-1-p by omega,rep,sub_add_cancel]
  have := stiff j (by omega) (g.readAt hit je B) p.toNat cut
  omega

theorem two_markers (v : Actual w B 3) (f : Stable w K) (pos : 0 < K) :
    ∃ A C, LatePair w A C := by
  obtain ⟨U,V,hu,hv,N,apart⟩ := pair v f pos
  obtain ⟨A,r,x,s,b,p⟩ := as_marker v hu
  obtain ⟨C,q,y,l,a,t⟩ := as_marker v hv
  refine ⟨A,C,x,y,s,l,b,a,p,t,N+A.len+C.len,?_⟩
  intro i j il jl u z
  have := r.length
  have := q.length
  let n := (i+1-U.length).toNat
  let m := (j+1-V.length).toNat
  have ne : (n:ℤ)+U.length-1 = i := by dsimp [n]; omega
  have me : (m:ℤ)+V.length-1 = j := by dsimp [m]; omega
  have := apart n (by omega) m (by omega) (r.readAt u ne B) (q.readAt z me B)
  omega
end Duo
end

section
section SharedEndgame
variable {w : Line} {M B : ℤ} {A C : Marker}

theorem LivePair.maximize (p : LivePair w A C) (v : Actual w B M) :
    ∃ P Q, BestPair w P Q := by
  classical
  have bound (F G : Marker) (z : LivePair w F G) : F.len+G.len ≤ 2*B := by
    have := z.oftenA.short v.toHistory z.left
    have := z.oftenC.short v.toHistory z.right
    omega
  have ex : ∃ n : ℕ, ∃ D E, LivePair w D E ∧ D.len+E.len = 2*B-n :=
    ⟨(2*B-(A.len+C.len)).toNat,A,C,p,by have := bound _ _ p; omega⟩
  obtain ⟨D,E,h,eq⟩ := Nat.find_spec ex
  refine ⟨D,E,h,?_⟩
  intro F G q
  have := bound _ _ q
  have := Nat.find_min' ex (m:=(2*B-(F.len+G.len)).toNat) ⟨F,G,q,by omega⟩
  omega
lemma StrongPair.swap (u : StrongPair w A C) : StrongPair w C A := by
  refine ⟨u.toBestPair.flip,?_⟩
  intro P Q z
  have := u.late _ _ z
  omega
end SharedEndgame
end

section
open Arxiv.«0912.2382»
namespace Orbit
section Helpers

/- From a hypothetical infinite orbit to the recurrence on a tail -/

-- Source: @para1lel, PR #222059
theorem crop (P T : List ℤ) (c : ℤ) (hlen : P.length + 1 ≤ T.length)
    (hc : c ∉ T) : k (P ++ [c] ++ T) = k T :=
  Restart.crop P T c hlen hc

theorem shift (L : List ℤ) (j m : ℕ) : S (S L j) m = S L (j + m) :=
  Restart.shift L j m

theorem split_last_bad (A : ℤ → Prop) [DecidablePred A] (W : List ℤ)
    (hW : ¬ ∀ x ∈ W, A x) :
    ∃ P T c, W = P ++ [c] ++ T ∧ (¬ A c) ∧
      (∀ x ∈ T, A x) := by
  induction W using List.reverseRecOn with
  | nil => simp at hW
  | append_singleton W a ih =>
    by_cases ha : A a
    · have hW' : ¬ ∀ x ∈ W, A x := by
        intro hw
        apply hW
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hw x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
      obtain ⟨P, T, c, he, hc, ht⟩ := ih hW'
      refine ⟨P, T ++ [a], c, ?_, hc, ?_⟩
      · rw [he, List.append_assoc]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ht x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
    · exact ⟨W, [], a, by simp, by simpa using ha, by simp⟩

theorem restart (A : ℤ → Prop) [DecidablePred A] (L : List ℤ) (hL : L ≠ []) (N : ℕ)
    (hb : ∀ n ≥ N, A (k (S L n) : ℤ)) :
    ∃ j T, N ≤ j ∧ T ≠ [] ∧ (∀ x ∈ T, A x) ∧
      ∀ m, k (S T m) = k (S L (j + m)) := by
  by_cases hgood : ∀ x ∈ S L N, A x
  · exact ⟨N, S L N, le_rfl, S_ne_nil hL N, hgood,
      fun m => congrArg k (shift L N m)⟩
  obtain ⟨P, Q, c, he, hc, hQ⟩ := split_last_bad A (S L N) hgood
  have grow (n : ℕ) : ∃ T, S L (N + n) = P ++ [c] ++ T ∧ n ≤ T.length ∧
      (∀ x ∈ T, A x) := by
    induction n with
    | zero => exact ⟨Q, he, Nat.zero_le _, hQ⟩
    | succ n ih =>
      obtain ⟨T, ht, hn, hT⟩ := ih
      refine ⟨T ++ [(k (S L (N + n)) : ℤ)], ?_, ?_, ?_⟩
      · calc
          S L (N + (n + 1)) = S L (N + n) ++ [Int.ofNat (k (S L (N + n)))] := by
            rw [show N + (n + 1) = N + n + 1 by omega, Arxiv.«0912.2382».S.eq_def]
          _ = P ++ [c] ++ (T ++ [Int.ofNat (k (S L (N + n)))]) := by rw [ht, List.append_assoc]
          _ = P ++ [c] ++ (T ++ [(k (S L (N + n)) : ℤ)]) := by rfl
      · simpa using Nat.succ_le_succ hn
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hT x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hb (N + n) (by omega)
  obtain ⟨T, ht, hlen, hT⟩ := grow (P.length + 1)
  let j := N + (P.length + 1)
  have inv (m : ℕ) : S L (j + m) = P ++ [c] ++ S T m ∧
      (∀ x ∈ S T m, A x) := by
    induction m with
    | zero => exact ⟨ht, hT⟩
    | succ m ih =>
      have hnot : c ∉ S T m := by
        intro hm
        exact hc (ih.2 c hm)
      have same : k (S L (j + m)) = k (S T m) := by
        rw [ih.1]
        exact crop P (S T m) c (by rw [S_length]; omega) hnot
      constructor
      · calc
          S L (j + (m + 1)) = S L (j + m) ++ [Int.ofNat (k (S L (j + m)))] := by
            rw [show j + (m + 1) = j + m + 1 by omega, Arxiv.«0912.2382».S.eq_def]
          _ = P ++ [c] ++ (S T m ++ [Int.ofNat (k (S T m))]) := by
            rw [same, ih.1, List.append_assoc]
          _ = P ++ [c] ++ S T (m + 1) := by simp [S]
      · have hg := hb (j + m) (by dsimp [j]; omega)
        rw [same] at hg
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih.2 x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hg
  refine ⟨j, T, by dsimp [j]; omega, ?_, hT, ?_⟩
  · intro hz
    simp [hz] at hlen
  · intro m
    rw [(inv m).1]
    exact (crop P (S T m) c (by rw [S_length]; omega) (by
      intro hm
      exact hc ((inv m).2 c hm))).symm
private noncomputable def seq (L : List ℤ) (i : ℕ) : ℤ :=
  if h : i < L.length then L[i] else (k (S L (i - L.length)) : ℤ)

theorem out (L : List ℤ) (n : ℕ) :
    seq L (L.length + n) = (k (S L n) : ℤ) := by
  rw [seq, dif_neg (by omega), Nat.add_sub_cancel_left]

theorem seq_eq_getElem (L : List ℤ) (n i : ℕ) (hi : i < (S L n).length) :
    (S L n)[i] = seq L i := by
  induction n with
  | zero =>
    change i < L.length at hi
    change L[i] = _
    rw [seq, dif_pos hi]
  | succ n ih =>
    have e := S_length L n
    have d := S_length L (n+1)
    change i < ((S L n) ++ [Int.ofNat (k (S L n))]).length at hi
    change ((S L n) ++ [Int.ofNat (k (S L n))])[i]'hi = _
    by_cases h : i < (S L n).length
    · rw [List.getElem_append_left h, ih h]
    · have eq : i = L.length + n := by simp [List.length_append] at hi; omega
      subst i
      rw [List.getElem_append_right (by omega), out]
      simp [S_length]
private def Per (f : ℕ → ℤ) (N s p : ℕ) : Prop :=
  s ≤ N ∧ ∀ i, N ≤ i + s → i + p < N → f i = f (i+p)
private def SuffixPow (L : List ℤ) (n r p : ℕ) : Prop :=
  Per (seq L) (L.length+n) (r*p) p

theorem repLen (r : ℕ) (Y : List ℤ) :
    (List.replicate r Y).flatten.length = r * Y.length := by
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate_nat]

theorem readAt {W X Y Z : List ℤ} (e : W = X ++ Y ++ Z)
    (j : ℕ) (hj : j < Y.length) : seq W (X.length+j) = Y[j] := by
  subst W
  rw [seq, dif_pos (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by omega)]
  simp

theorem block {W X Y : List ℤ} {r : ℕ}
    (e : W = X ++ (List.replicate r Y).flatten) (hr : 1 ≤ r) :
    Per (seq W) W.length (r*Y.length) Y.length := by
  cases r with
  | zero => omega
  | succ r =>
    let R := (List.replicate r Y).flatten
    have a : W = X ++ R ++ Y := by
      rw [e, List.replicate_succ', List.flatten_append, List.flatten_singleton,
        List.append_assoc]
    have b : W = X ++ Y ++ R := by
      rw [e, List.replicate_succ, List.flatten_cons, List.append_assoc]
    have d : W.length = X.length + R.length + Y.length := by
      rw [a, List.length_append, List.length_append]
    have l : R.length = r * Y.length := repLen _ _
    rw [Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    intro i hi hj
    have h : i-X.length < R.length := by omega
    have u := readAt a _ h
    have v := readAt (W := W) (X := X ++ Y) (Y := R) (Z := [])
      (by rw [List.append_nil, b]) _ h
    rw [List.length_append, show X.length + Y.length + (i-X.length) = i+Y.length by omega] at v
    rw [show X.length + (i-X.length) = i by omega] at u
    exact u.trans v.symm

theorem realize (W : List ℤ) (r p : ℕ) (hp : 0 < p) (hr : 1 ≤ r)
    (h : Per (seq W) W.length (r*p) p) :
    ∃ X Y : List ℤ, Y.length = p ∧ W = X ++ (List.replicate r Y).flatten := by
  have hs := h.1
  have ht : p ≤ r*p := by simpa using Nat.mul_le_mul_right p hr
  let X := W.take (W.length-r*p)
  let Y := W.drop (W.length-p)
  let V := X ++ (List.replicate r Y).flatten
  have lx : X.length = W.length-r*p := by
    unfold X
    rw [List.length_take, min_eq_left (by omega)]
  have ly : Y.length = p := by
    unfold Y
    rw [List.length_drop]
    omega
  have lv : V.length = W.length := by
    dsimp [V]
    rw [List.length_append, lx, repLen, ly]
    omega
  have hv := block (W := V) (X := X) (Y := Y) (r := r) rfl hr
  rw [lv, ly] at hv
  have eq (i : ℕ) (hi : i < W.length) : seq W i = seq V i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases a : i < X.length
      · have b : i < V.length := by omega
        rw [seq, dif_pos hi, seq, dif_pos b]
        unfold V
        rw [List.getElem_append_left a]
        simp only [X, List.getElem_take]
      by_cases b : i < X.length + p
      · have c : i-X.length < Y.length := by omega
        have u := readAt (W := V) (X := X) (Y := Y)
          (Z := (List.replicate (r-1) Y).flatten) (by
            have head : List.replicate r Y = Y :: List.replicate (r-1) Y := by
              cases r with
              | zero => omega
              | succ r => rfl
            unfold V
            rw [head, List.flatten_cons, List.append_assoc]) _ c
        rw [show X.length + (i-X.length) = i by omega] at u
        rw [u]
        have step (m : ℕ) (hm : i + m*p < W.length) :
            seq W i = seq W (i+m*p) := by
          induction m with
          | zero => simp
          | succ m ih' =>
            rw [Nat.succ_mul, ← Nat.add_assoc] at hm ⊢
            exact (ih' (by omega)).trans (h.2 _ (by omega) hm)
        have d : i+(r-1)*p = W.length-p+(i-X.length) := by
          rw [Nat.sub_mul, one_mul]
          omega
        have u' := step (r-1) (by omega)
        rw [d] at u'
        rw [u', seq, dif_pos (by omega)]
        simp only [Y, List.getElem_drop]
      have u := h.2 (i-p) (by omega) (by omega)
      have v := hv.2 (i-p) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at u v
      exact u.symm.trans ((ih (i-p) (by omega) (by omega)).trans v)
  refine ⟨X, Y, ly, List.ext_getElem lv.symm ?_⟩
  intro i hi hj
  change W[i]'hi = V[i]'hj
  simpa only [seq, dif_pos hi, dif_pos (show i < V.length from hj)] using eq i hi

theorem agree (L : List ℤ) (n i : ℕ) (hi : i < L.length+n) :
    seq (S L n) i = seq L i := by
  have h : i < (S L n).length := by rwa [S_length]
  rw [seq, dif_pos h, seq_eq_getElem]

theorem hasPower_iff_periodic (L : List ℤ) (n r p : ℕ) (hp : 0 < p) (hr : 1 ≤ r) :
    (∃ X Y : List ℤ, Y.length = p ∧ S L n = X ++ (List.replicate r Y).flatten) ↔
      SuffixPow L n r p := by
  constructor
  · rintro ⟨X,Y,rfl,e⟩
    have b := block e hr
    rw [S_length] at b
    refine ⟨b.1, fun i a c => ?_⟩
    rw [← agree L n i (by omega), ← agree L n (i+Y.length) c]
    exact b.2 i a c
  · intro h
    apply realize _ _ _ hp hr
    rw [S_length]
    refine ⟨h.1, fun i a c => ?_⟩
    rw [agree L n i (by omega), agree L n _ c]
    exact h.2 i a c
variable {L : List ℤ} {n r p q M : ℕ}

theorem lower (hp : 0 < p) (hr : 1 ≤ r) (h : SuffixPow L n r p) :
    r ≤ k (S L n) := by
  obtain ⟨X,Y,l,e⟩ := (hasPower_iff_periodic L n r p hp hr).mpr h
  exact le_csSup (bddAbove_exponents (S L n)) ⟨X,Y,List.length_pos_iff.mp (by omega),e⟩

theorem witness (hL : L ≠ []) (_hr : 1 ≤ r) (h : r ≤ k (S L n)) :
    ∃ p, 0 < p ∧ SuffixPow L n r p := by
  obtain ⟨X,Y,y,e⟩ := k_attained (S_ne_nil hL n)
  have hp := List.length_pos_iff.mpr y
  have b := (hasPower_iff_periodic L n _ _ hp (one_le_k (S_ne_nil hL n))).mp ⟨X,Y,rfl,e⟩
  have d := Nat.mul_le_mul_right Y.length h
  exact ⟨_,hp,le_trans d b.1,fun i a c => b.2 i (by omega) c⟩

theorem descent (a : SuffixPow L n 3 p) (pn : p ≤ n)
    (b : SuffixPow L (n-p) 3 q) (lt : q < p) : SuffixPow L n 3 q := by
  have s := a.1
  refine ⟨by omega, ?_⟩
  intro i hi hj
  by_cases c : i+q < L.length+(n-p)
  · exact b.2 i (by omega) c
  have u := a.2 (i-p) (by omega) (by omega)
  have v := a.2 (i-p+q) (by omega) (by omega)
  have w := b.2 (i-p) (by omega) (by omega)
  rw [show i-p+p = i by omega] at u
  rw [show i-p+q+p = i+q by omega] at v
  exact u.symm.trans (w.trans v)
private def Often (f : ℕ → ℕ) (a : ℕ) : Prop := ∀ N, ∃ i ≥ N, f i = a

theorem peak (f : ℕ → ℕ) (B : ℕ) (bound : ∀ i, f i ≤ B) :
    ∃ d N, Often f d ∧ ∀ i ≥ N, Often f (f i) ∧ f i ≤ d := by
  classical
  have cut (b : ℕ) : ∃ N, ∀ i ≥ N, f i ≤ b → Often f (f i) := by
    induction b with
    | zero =>
      by_cases h : Often f 0
      · exact ⟨0, fun i _ hi => by rwa [show f i = 0 by omega]⟩
      unfold Often at h
      push Not at h
      obtain ⟨N,hN⟩ := h
      exact ⟨N, fun i hi h' => False.elim (hN i hi (by omega))⟩
    | succ b ih =>
      obtain ⟨N,hN⟩ := ih
      by_cases h : Often f (b+1)
      · refine ⟨N, fun i hi h' => ?_⟩
        by_cases e : f i = b+1
        · rwa [e]
        exact hN i hi (by omega)
      unfold Often at h
      push Not at h
      obtain ⟨K,hK⟩ := h
      refine ⟨N+K, fun i hi h' => hN i (by omega) ?_⟩
      have := hK i (by omega)
      omega
  obtain ⟨N,hN⟩ := cut B
  let A := (Finset.range (B+1)).filter (Often f)
  have mem (i : ℕ) (hi : N ≤ i) : f i ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound i)), hN i hi (bound i)⟩
  have ne : A.Nonempty := ⟨_,mem N le_rfl⟩
  exact ⟨A.max' ne,N,(Finset.mem_filter.mp (A.max'_mem ne)).2,
    fun i hi => ⟨hN i hi (bound i), A.le_max' _ (mem i hi)⟩⟩
private noncomputable def val (T : List ℤ) (i : ℕ) := k (S T i)

theorem two (hL : L ≠ []) (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ M) :
    Often (val L) 2 := by
  classical
  by_contra bad
  unfold Often at bad
  push Not at bad
  obtain ⟨K,hK⟩ := bad
  have ex (i : ℕ) : ∃ p, 0 < p ∧ SuffixPow L (K+i) 3 p := by
    apply witness (n := K+i) (r := 3) hL (by decide)
    change 3 ≤ val L (K+i)
    have miss := hK (K+i) (by omega)
    have low := (bounds (K+i)).1
    omega
  let f := fun i => Nat.find (ex i)
  have spec (i : ℕ) : 0 < f i ∧ SuffixPow L (K+i) 3 (f i) := Nat.find_spec (ex i)
  have back (i : ℕ) (hi : f i ≤ i) : f i ≤ f (i-f i) := by
    by_contra! lt
    have b := (spec (i-f i)).2
    rw [show K+(i-f i) = K+i-f i by omega] at b
    exact Nat.find_min (ex i) lt ⟨(spec _).1, descent (spec i).2 (by omega) b lt⟩
  have small (i : ℕ) : f i ≤ L.length+K := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have pos := (spec i).1
      have len := (spec i).2.1
      by_cases le : f i ≤ i
      · exact (back i le).trans (ih _ (by omega : i-f i < i))
      omega
  obtain ⟨d,N,hd,hN⟩ := peak f _ small
  have grow (m i : ℕ) (hi : N+m*d ≤ i) (e : f i = d) :
      SuffixPow L (K+i) (m+3) d := by
    induction m generalizing i with
    | zero =>
      rw [← e]
      exact (spec i).2
    | succ m ih =>
      rw [Nat.succ_mul] at hi
      have b := back i (by omega)
      rw [e] at b
      have u := (hN (i-d) (by omega)).2
      have a := ih (i-d) (by omega) (by omega)
      have c := (spec i).2
      rw [e] at c
      have s := a.1
      unfold SuffixPow
      rw [show m.succ+3 = (m+3).succ by omega, Nat.succ_mul]
      refine ⟨by omega, ?_⟩
      intro j hj hk
      by_cases t : j+d < L.length+(K+(i-d))
      · exact a.2 j (by omega) t
      exact c.2 j (by omega) hk
  obtain ⟨i,hi,e⟩ := hd (N+M*d)
  have pos : 0 < d := by rw [← e]; exact (spec i).1
  have lo := lower pos (by omega : 1 ≤ M+3) (grow M i hi e)
  have up := (bounds (K+i)).2
  unfold val at up
  omega

theorem gap (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i)
    (i g : ℕ) (hg : g ≤ i)
    (free : ∀ t, i ≤ t+g → t < i → seq L t ≠ seq L i) : g < L.length := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases a : i < L.length
    · omega
    obtain ⟨p,hp,b⟩ := witness (n := i-L.length+1) hL (by decide : 1 ≤ 2) (lo _)
    have d := b.1
    have e := b.2 (i-p) (by omega) (by omega)
    rw [show i-p+p = i by omega] at e
    have gp : g < p := by
      by_contra! h
      exact free (i-p) (by omega) (by omega) e
    apply ih (i-p) (by omega) (by omega)
    intro t ht hu eq
    have u := b.2 t (by omega) (by omega)
    exact free (t+p) (by omega) (by omega) (u.symm.trans (eq.trans e))

theorem support (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i) (i : ℕ) :
    seq L i ∈ L := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases a : i < L.length
    · rw [seq, dif_pos a]
      exact List.getElem_mem _
    obtain ⟨p,hp,b⟩ := witness (n := i-L.length+1) hL (by decide : 1 ≤ 2) (lo _)
    have d := b.1
    have e := b.2 (i-p) (by omega) (by omega)
    rw [show i-p+p = i by omega] at e
    rw [← e]
    exact ih _ (by omega)
private def Windows (T : List ℤ) (m : ℕ) : Prop :=
  ∀ n a : ℕ, 2 ≤ a → a ≤ m →
    ∃ j, n ≤ j ∧ j < n + T.length ∧ k (S T j) = a

theorem rise (i : ℕ) : val L (i+1) ≤ val L i + 1 := by
  by_contra! bad
  have ne : S L (i+1) ≠ [] := by
    have := S_length L (i+1)
    exact List.length_pos_iff.mp (by omega)
  obtain ⟨X,Y,y,e⟩ := k_attained ne
  have hp := List.length_pos_iff.mpr y
  have b := (hasPower_iff_periodic L (i+1) _ _ hp (one_le_k ne)).mp ⟨X,Y,rfl,e⟩
  have d := b.1
  unfold val at bad
  have u := Nat.mul_le_mul_right Y.length
    (show (k (S L i)+1).succ ≤ k (S L (i+1)) from bad)
  rw [Nat.succ_mul] at u
  have a : SuffixPow L i (k (S L i)+1) Y.length :=
    ⟨by omega, fun j hj hk => b.2 j (by omega) (by omega)⟩
  exact Nat.not_succ_le_self _ (lower hp (by omega) a)

theorem windows (hL : L ≠ []) (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ M)
    (high : Often (val L) M) : Windows L M := by
  classical
  intro n a ha am
  obtain ⟨i,hi,ei⟩ := two hL bounds n
  obtain ⟨m,hm,em⟩ := high i
  have reach (t : ℕ) (ht : i ≤ t) (hu : a ≤ val L t) : ∃ j ≥ n, val L j = a := by
    induction t with
    | zero =>
      have e : i = 0 := by omega
      subst i
      exact ⟨0,hi,by omega⟩
    | succ t ih =>
      by_cases e : val L (t+1) = a
      · exact ⟨t+1,by omega,e⟩
      have := rise (L := L) t
      apply ih
      · by_contra! h
        rw [show i = t+1 by omega] at ei
        omega
      omega
  have ex := reach m hm (by omega)
  let j := Nat.find ex
  have hj : n ≤ j ∧ val L j = a := Nat.find_spec ex
  have g := gap hL (fun t => (bounds t).1) (L.length+j) (j-n) (by omega)
  have small : j-n < L.length := by
    apply g
    intro t ht hu e
    rw [show t = L.length+(t-L.length) by omega, out, out] at e
    apply Nat.find_min ex (show t-L.length < j by omega)
    refine ⟨by omega, ?_⟩
    have u := hj.2
    unfold val at u ⊢
    omega
  exact ⟨j,hj.1,by omega,hj.2⟩
private def Short (T : List ℤ) : Prop :=
  ∀ n, 4 ≤ k (S T n) → ∀ X Y : List ℤ, Y ≠ [] →
    S T n = X ++ (List.replicate (k (S T n)) Y).flatten →
    k (S T n) * Y.length < T.length

theorem barrier {j : ℕ} (hj : j < n) (ej : k (S L j) = 2)
    (last : ∀ i, j < i → i < n → k (S L i) ≠ 2)
    (hr : 4 ≤ r) (hp : 0 < p) (h : SuffixPow L n r p) : r*p < n-j := by
  have d := h.1
  by_cases a : j+p < n
  · by_contra! bad
    have e := h.2 (L.length+j) (by omega) (by omega)
    rw [Nat.add_assoc, out, out, ej] at e
    exact last (j+p) (by omega) a (by omega)
  have u := Nat.mul_le_mul_right p hr
  have b : SuffixPow L j 3 p := ⟨by omega, fun i hi hu => h.2 i (by omega) (by omega)⟩
  have := lower hp (by decide : 1 ≤ 3) b
  omega

theorem shortAfter (win : Windows L M) (hm : 4 ≤ M)
    (z : ℕ) (ez : k (S L z) = 2) : Short (S L (z+1)) := by
  intro n hn X Y y e
  rw [shift] at hn e ⊢
  have last (t : ℕ) : ∃ j, z ≤ j ∧ j < z+1+t ∧ k (S L j) = 2 ∧
      ∀ i, j < i → i < z+1+t → k (S L i) ≠ 2 := by
    induction t with
    | zero => exact ⟨z,le_rfl,by omega,ez,fun i a b => by omega⟩
    | succ t ih =>
      by_cases c : k (S L (z+1+t)) = 2
      · exact ⟨z+1+t,by omega,by omega,c,fun i a b => by omega⟩
      obtain ⟨j,a,b,d,f⟩ := ih
      refine ⟨j,a,by omega,d,fun i hi hu => ?_⟩
      by_cases u : i = z+1+t
      · rwa [u]
      exact f i hi (by omega)
  obtain ⟨j,a,b,d,f⟩ := last n
  have hp := List.length_pos_iff.mpr y
  have h := (hasPower_iff_periodic L (z+1+n) _ _ hp (by omega : 1 ≤ k (S L (z+1+n)))).mp
    ⟨X,Y,rfl,e⟩
  have s := barrier b d f hn hp h
  rw [S_length]
  by_cases u : z+1+n-j ≤ L.length
  · omega
  obtain ⟨i,hi,hu,ei⟩ := win (j+1) 2 le_rfl (by omega)
  exact False.elim (f i (by omega) (by omega) ei)

theorem highCube (hL : L ≠ []) (sh : Short L) (hn : 4 ≤ k (S L n)) :
    ∃ p, 0 < p ∧ SuffixPow L n (k (S L n)) p ∧ k (S L n)*p < L.length := by
  obtain ⟨X,Y,hy,e⟩ := k_attained (S_ne_nil hL n)
  have hp := List.length_pos_iff.mpr hy
  exact ⟨_,hp,(hasPower_iff_periodic L n _ _ hp (one_le_k (S_ne_nil hL n))).mp
    ⟨X,Y,rfl,e⟩, sh n hn X Y hy e⟩

theorem boundSeed (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i) :
    ∃ B, ∀ i, val L i ≤ B := by
  let A := (L.map Int.toNat).toFinset
  have mem (i : ℕ) : val L i ∈ A := by
    have h := support hL lo (L.length+i)
    rw [out] at h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,by simp [val]⟩)
  have ne : A.Nonempty := ⟨_,mem 0⟩
  exact ⟨A.max' ne, fun i => A.le_max' _ (mem i)⟩

theorem transfer {T : List ℤ} {j : ℕ}
    (same : ∀ m, k (S T m) = k (S L (j+m))) (h : Often (val L) M) :
    Often (val T) M := by
  intro N
  obtain ⟨i,hi,e⟩ := h (j+N)
  refine ⟨i-j,by omega,?_⟩
  unfold val
  rw [same,show j+(i-j) = i by omega]
  exact e
end Helpers
end Orbit
open Arxiv.«0912.2382»
namespace Orbit
variable {T L : List ℤ} {M : ℕ} {t p r : ℤ}

private structure Cropped (T : List ℤ) (M : ℕ) : Prop where
  ne : T ≠ []
  top : 3 ≤ M
  seed : ∀ x ∈ T, 2 ≤ x ∧ x ≤ (M:ℤ)
  bounds : ∀ n, 2 ≤ val T n ∧ val T n ≤ M
  win : Windows T M
  sh : Short T
private noncomputable def tape (T : List ℤ) : Line := fun i =>
  if i < 0 then 0 else seq T i.toNat
lemma tape_out (T : List ℤ) (n : ℕ) :
    tape T (T.length+n : ℤ) = (k (S T n) : ℤ) := by
  simp only [tape,if_neg (by omega : ¬ (T.length+n : ℤ) < 0)]
  rw [show (T.length+n : ℤ).toNat = T.length+n by omega,out]
lemma pos_time (ht : T.length ≤ t) : ∃ n : ℕ, t = (T.length+n : ℤ) :=
  ⟨(t-T.length).toNat,by omega⟩
lemma as_int {n r p : ℕ} (pos : 0 < p) (v : SuffixPow T n r p) :
    (r:ℤ)*p ≤ (T.length+n:ℤ) ∧ Power (tape T) (T.length+n : ℤ) r p := by
  have cast : (r:ℤ)*p = (↑(r*p:ℕ) : ℤ) := (Int.natCast_mul r p).symm
  have len := v.1
  refine ⟨by omega,by omega,?_⟩
  intro i lo hi
  have nn : 0 ≤ i := by omega
  have e := v.2 i.toNat (by omega) (by omega)
  simp only [tape,if_neg (by omega : ¬ i < 0),if_neg (by omega : ¬ i+(p:ℤ) < 0)]
  rwa [show (i+(p:ℤ)).toNat = i.toNat+p by omega]
lemma as_nat {n : ℕ} (pos : 0 < r) (len : r*p ≤ (T.length+n:ℤ))
    (w : Power (tape T) (T.length+n : ℤ) r p) : SuffixPow T n r.toNat p.toNat := by
  have pp := w.1
  have cast : (↑(r.toNat*p.toNat:ℕ) : ℤ) = r*p := by
    rw [Int.natCast_mul,Int.toNat_of_nonneg pos.le,Int.toNat_of_nonneg pp.le]
  refine ⟨by omega,?_⟩
  intro i lo hi
  have e := w.2 i (by omega) (by omega)
  simp only [tape,if_neg (by omega : ¬ (i:ℤ) < 0),
    if_neg (by omega : ¬ (i:ℤ)+p < 0),Int.toNat_natCast] at e
  rwa [show ((i:ℤ)+p).toNat = i+p.toNat by omega] at e
lemma Cropped.force (_g : Cropped T M) (ht : T.length ≤ t) (pos : 0 < r)
    (fit : r*p ≤ t) (pow : Power (tape T) t r p) : r ≤ tape T t := by
  obtain ⟨n,rfl⟩ := pos_time ht
  have pp := pow.1
  have le := lower (by omega) (by omega) (as_nat pos fit pow)
  rw [tape_out]
  omega
lemma Cropped.localRule (g : Cropped T M) (ht : T.length ≤ t) :
    LocalRule (tape T) t T.length M := by
  refine ⟨?_,?_,fun r p hr le pow => g.force ht (by omega) (le.trans ht) pow⟩
  · obtain ⟨n,rfl⟩ := pos_time ht
    have b := g.bounds n
    unfold val at b
    rw [tape_out]
    omega
  · obtain ⟨n,rfl⟩ := pos_time ht
    rw [tape_out]
    intro hi
    obtain ⟨p,pos,w,len⟩ := highCube (n:=n) g.ne g.sh (by omega)
    refine ⟨p,(as_int pos w).2,?_⟩
    rw [← Int.natCast_mul]
    omega
lemma Cropped.history (g : Cropped T M) : History (tape T) T.length M := by
  have len := List.length_pos_iff.mpr g.ne
  refine ⟨by omega,fun i neg => by simp [tape,neg],fun _ ht => g.localRule ht,
    ?_,fun i p ht fit cu => g.force ht (by omega) fit cu,?_⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := pos_time hi
    obtain ⟨p,pos,w⟩ := witness g.ne (by decide : 1 ≤ 2) (g.bounds n).1
    exact ⟨p,(as_int pos w).2⟩
  · intro i hi hit
    obtain ⟨n,rfl⟩ := pos_time hi
    rw [tape_out] at hit
    obtain ⟨p,pos,w⟩ := witness (n:=n) g.ne (by decide : 1 ≤ 3) (by omega)
    exact ⟨p,as_int pos w⟩
lemma Cropped.window (g : Cropped T M) (late : 2*(T.length:ℤ) ≤ t) :
    Window (tape T) t T.length M := by
  intro z lo hi
  obtain ⟨j,l,u,e⟩ := g.win (t-2*T.length).toNat z.toNat (by omega) (by omega)
  refine ⟨T.length+j,by omega,by omega,?_⟩
  rw [tape_out,e]
  omega
end Orbit

section CroppedOrbits
variable {T : List ℤ} {M : ℕ}

theorem Orbit.Cropped.actual (g : Orbit.Cropped T M) :
    Actual (Orbit.tape T) T.length M := by
  have top := g.top
  exact ⟨g.history,by omega,fun _ _ _ late hr len pow =>
    g.force late (by omega) len pow,fun _ late => g.window late⟩
end CroppedOrbits

namespace Orbit

theorem binary_orbit (L : List ℤ) (hL : L ≠ []) (binary : ∀ x ∈ L, x = 2 ∨ x = 3)
    (never : ∀ n, k (S L n) ≠ 1) : Cropped L 3 := by
  have lo (n : ℕ) : 2 ≤ val L n := by
    have := one_le_k (S_ne_nil hL n)
    have := never n
    unfold val
    omega
  have bounds (n : ℕ) : 2 ≤ val L n ∧ val L n ≤ 3 := by
    have e := support hL lo (L.length+n)
    rw [out] at e
    have := binary _ e
    exact ⟨lo n,by unfold val; omega⟩
  have high : Often (val L) 3 := by
    intro N
    by_contra! bad
    have two (i : ℕ) (l : L.length+N ≤ i) : seq L i = 2 := by
      have e := bad (i-L.length) (by omega)
      have b := bounds (i-L.length)
      unfold val at b e
      rw [show i = L.length+(i-L.length) by omega,out]
      omega
    have triple : SuffixPow L (N+3) 3 1 := by
      refine ⟨by omega,?_⟩
      intro i l r
      rw [two i (by omega),two (i+1) (by omega)]
    have := lower (by decide) (by decide) triple
    have a := bad (N+3) (by omega)
    have b := bounds (N+3)
    unfold val at a b
    omega
  refine ⟨hL,le_rfl,fun x hx => by have := binary x hx; omega,
    bounds,windows hL bounds high,?_⟩
  intro n big
  have := bounds n
  unfold val at this
  omega
end Orbit

namespace Orbit

theorem cropWitness (L : List ℤ) (hL : L ≠ []) (never : ∀ i, k (S L i) ≠ 1)
    (bad : ¬ ∃ N : ℕ, ∀ i ≥ N, k (S L i) ≤ 3) :
    ∃ M T j, 4 ≤ M ∧ Cropped T M ∧ ∀ i, k (S T i) = k (S L (j+i)) := by
  classical
  have lo (i : ℕ) : 2 ≤ val L i := by
    have := one_le_k (S_ne_nil hL i)
    have h := never i
    unfold val
    omega
  obtain ⟨B,hB⟩ := boundSeed hL lo
  obtain ⟨M,N,high,tail⟩ := peak (val L) B hB
  have hm : 4 ≤ M := by
    by_contra! h
    apply bad
    exact ⟨N,fun i hi => (tail i hi).2.trans (by omega)⟩
  let A := fun x : ℤ => 2 ≤ x ∧ x ≤ (M : ℤ)
  have good (i : ℕ) (hi : N ≤ i) : A (k (S L i) : ℤ) := by
    have u := lo i
    have v := (tail i hi).2
    unfold val at u v
    dsimp [A]
    omega
  obtain ⟨j,U,hj,hU,alphabet,same⟩ := restart A L hL N good
  have bounds (i : ℕ) : 2 ≤ val U i ∧ val U i ≤ M := by
    unfold val
    rw [same]
    exact ⟨lo _,(tail _ (by omega : N ≤ j+i)).2⟩
  have top := transfer same high
  obtain ⟨z,_,ez⟩ := two hU bounds 0
  let T := S U (z+1)
  have ht : T ≠ [] := S_ne_nil hU _
  have eq (i : ℕ) : k (S T i) = k (S U (z+1+i)) := congrArg k (shift U _ _)
  have bt (i : ℕ) : 2 ≤ val T i ∧ val T i ≤ M := by
    unfold val
    rw [eq]
    exact bounds _
  have atT (x : ℤ) (hx : x ∈ T) : A x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    change A ((S U (z+1))[i]'hi)
    rw [seq_eq_getElem]
    exact alphabet _ (support hU (fun t => (bounds t).1) i)
  have win := windows ht bt (transfer eq top)
  have sh : Short T := shortAfter (windows hU bounds top) hm z ez
  refine ⟨M,T,j+(z+1),hm,⟨ht,by omega,atT,bt,win,sh⟩,?_⟩
  intro i
  rw [eq,same,Nat.add_assoc j (z+1) i]
end Orbit

theorem finish_binary (ban : ∀ w B, Actual w B 3 → False) :
    Restart.Binary := by
  intro L ne binary
  by_contra! live
  exact ban _ _ (Orbit.binary_orbit L ne binary live).actual

theorem finish_upper (ban : ∀ w B M, 4 ≤ M → Actual w B M → False) :
    Restart.TailBound := by
  intro L ne never
  by_contra bad
  obtain ⟨M,T,_,hm,g,_⟩ := Orbit.cropWitness L ne never bad
  exact ban _ _ _ (by omega) g.actual
end

section
section DiscardingPrefixes
variable {w x z : Line} {B M t d p i a h n k r b : ℤ}

/- Bounding the hard words and fixing the two longest rows -/

lemma Actual.square_inside (v : Actual w B M) (h : Internal w a k B)
    (s : Short w t d) (late : 2*a+6*k < t) : a+2*d ≤ t := by
  have := v.bp
  have := h.nn
  have := h.bound
  have fit := v.square_fits (by omega) s.1
  by_contra! bad
  obtain ⟨j,nj,_,ne,pat⟩ := v.mismatch s.1 fit (by omega)
  have avoid (i p : ℤ) (c : CuAt w i p) (l : a+3*k < i) : a+3*p < i := by
    have := h.inside (i-a) p (by omega) (by rwa [show a+(i-a) = i by omega])
    omega
  by_cases e : d ≤ j
  · have := avoid (t+d) d ⟨s.1.1,pat.sub (by omega) (by omega)⟩ (by omega)
    omega
  obtain ⟨i,p,side,_,_,cu,long⟩ := v.expose
    (pat.tail (i:=t-d+j) (h:=d+j) (by omega) le_rfl)
    (by omega) (by omega) (by omega) ne
  have := avoid i p cu.1 (by omega)
  have eq : i = t+j := by omega
  by_cases u : j ≤ p
  · exact s.2 p (by omega) (cu.1.square (by omega) (by omega))
  exact cu.forbidAbove (by omega : p < d) (by omega) (pat.sub
    (show t-2*d ≤ t-d by omega) le_rfl) (by omega) (by omega) (by omega)

theorem Actual.recropDirect (v : Actual w B M) (nn : 0 ≤ a) :
    ∃ D : ℤ, B ≤ D ∧ Actual (repad w a) D M := by
  obtain ⟨K,inK⟩ := v.internal a.toNat
  have h := inK a nn (by omega)
  have bound := h.bound
  let D := a+6*K+1
  have de : D = a+6*K+1 := rfl
  have bp := v.bp
  have f := v.enlarge (show B ≤ D by omega)
  have strong (i r p : ℤ) (hi : D ≤ i) (hr : 3 ≤ r) (fit : r*p ≤ i)
      (pow : Power (repad w a) i r p) : r ≤ repad w a i := by
    rw [repad_at (by omega)]
    exact v.strong _ r p (by omega) hr (by omega) ((repad_power fit).mp pow)
  refine ⟨D,by omega,⟨⟨by omega,fun _ h => if_pos h,?_,?_,?_,?_⟩,v.top,strong,?_⟩⟩
  · intro i hi
    have g := f.law (a+i) (by omega)
    refine ⟨by rw [repad_at (by omega)]; exact g.bounds,?_,?_⟩
    · rw [repad_at (by omega)]
      intro high
      obtain ⟨p,u,l⟩ := g.high high
      exact ⟨p,(repad_power (l.trans hi)).mpr u,l⟩
    exact fun r p hr le => strong i r p hi (by omega) (le.trans hi)
  · intro i hi
    obtain ⟨_,s⟩ := v.support (a+i) (by omega)
    obtain ⟨d,_,sq⟩ := leastSquare s
    have := v.square_inside h sq (by omega)
    have e : Same (offset w a) (repad w a) (i-2*d) i :=
      fun _ l _ => (repad_at (by omega)).symm
    have h : SqAt (offset w a) i d := offset_square.mpr sq.1
    exact ⟨d,h.1,e.move h.1 h.2⟩
  · exact fun i p hi le => strong i 3 p hi le_rfl le
  · intro i hi hit
    rw [repad_at (by omega)] at hit
    obtain ⟨p,fit,u⟩ := v.mark _ (by omega) hit
    have le := (h.inside i p (by omega) u).le
    exact ⟨p,le,(repad_power (r:=3) le).mpr u⟩
  intro i hi k l h
  obtain ⟨j,lo,r,g⟩ := v.windows (a+i) (by omega) k l h
  exact ⟨j-a,by omega,by omega,by rw [repad_at (by omega),show a+(j-a) = j by omega,g]⟩
end DiscardingPrefixes

section StableOrigin
variable {w z x : Line} {A C : Marker} {B M K t m a b : ℤ}

theorem Actual.late_completion (v : Actual w B M) (r : Repeats w z (t-m) m)
    (big : cutoff B M < m) (N : ℤ) :
    ∃ c d, N ≤ c ∧ Tail z w t c m ∧ d < m ∧ SqAt w c d := by
  have := cutoff_ge B M
  have := v.bp
  obtain ⟨L,late⟩ := v.late_triple N
  let K := max m L
  have k : K = max m L := rfl
  obtain ⟨E,after⟩ := v.later (3*K)
  obtain ⟨a,lo,u⟩ := r (max E 0+3*K+1)
  have u' := u.tail.flip
  rw [sub_add_cancel] at u'
  let c := a+m
  have eq : c = a+m := rfl
  obtain ⟨b,hi,bl⟩ := after (c-3*K) (by omega)
  have e := bl.tail
  rw [sub_add_cancel] at e
  obtain ⟨h,pos,ne,tail⟩ := v.diverge (by omega) (by omega) (by omega) e
  obtain ⟨s,p,side,hit,fit,cu,long⟩ := v.expose tail (by omega) (by omega) (by omega) ne
  have part : Tail w w c (s-h) K := by
    rcases side with f|f
    · rw [show s-h = c by omega]
      exact Tail.refl _ _ _
    rw [show s-h = b+3*K by omega]
    exact e.sub (by omega)
  have inC : ContainsWord w c K s p :=
    ⟨hit,cu,fit,by omega,s-h,by omega,by omega,part⟩
  obtain ⟨x,q,_,j,_,_,_,_,size,g,obs,link⟩ := v.lift (by omega) inC
  obtain ⟨i,d,xs,lt,sq⟩ := v.completion v.top obs g j big
  obtain ⟨y,_,nn,raw⟩ := late x q (by omega) g obs
  obtain ⟨b,hi,_,copy⟩ := raw.forward g.prim (h:=2*m) (by omega) (i-2*m)
  have f := copy.tail.flip
  rw [sub_add_cancel] at f
  exact ⟨_,d,by show N ≤ b+2*m; omega,
    ((u'.trans (link.sub (by omega))).trans xs).trans (f.sub (by omega)),lt,
    f.sq sq (by omega)⟩

theorem Actual.eventual_boundDirect (v : Actual w B M)
    (u : A.recurs (repad w a)) (h : EventuallyHard (repad w a) A) :
    A.len ≤ cutoff B M := by
  obtain ⟨L,hard⟩ := h
  by_contra! big
  have := cutoff_ge B M
  have := v.bp
  obtain ⟨c,d,hi,atC,lt,sq⟩ :=
    v.late_completion (repad_repeats.mp u.repeat) big (a+2*A.len+max L 0)
  have tail : Tail w (repad w a) c (c-a) (2*A.len) := by
    intro i l r
    rw [repad_at (by omega),show a+(c-a+i) = c+i by omega]
  exact (not_le_of_gt lt) (hard (c-a) (by omega)
    (atC.trans (tail.sub (by omega))) d (tail.sq sq (by omega)))

theorem Actual.stableDirect (v : Actual w B M) (K : ℤ) :
    ∃ a D, B ≤ a ∧ B ≤ D ∧ Actual (repad w a) D M ∧ Stable (repad w a) K := by
  obtain ⟨L,late⟩ := v.recurrent_tail (2*K)
  let a := max B (L-2*K)
  have ae : a = max B (L-2*K) := rfl
  have := v.bp
  obtain ⟨D,bd,next⟩ := v.recropDirect (a:=a) (by omega)
  refine ⟨a,D,by omega,bd,next,?_⟩
  intro t n nn le
  apply repad_repeats.mpr
  have e := (late (a+t+2*K) (by omega) (2*K) le_rfl).repeat
  change Repeats w w (a+t+2*K-2*K) (2*K) at e
  rw [show a+t+2*K-2*K = a+t by omega] at e
  intro N
  obtain ⟨c,l,h⟩ := e N
  have orig : Block w (repad w a) (a+t) t n :=
    (repad_copy nn).mp (fun _ _ _ => rfl)
  exact ⟨c,l,(h.sub le).trans orig⟩
end StableOrigin

section LateGaps
variable {w : Line} {B M a i t L : ℤ}
lemma Actual.high_after (v : Actual w B M) (late : 2*B ≤ a) (low : w a = 2)
    (lt : a < t) (hi : 4 ≤ w t) : w t < t-a := by
  have := v.bp
  obtain ⟨p,d,_⟩ := (v.law t (by omega)).high hi
  have pp := d.1
  have := mul_le_mul_of_nonneg_right hi pp.le
  have := mul_le_mul_of_nonneg_left (show 1 ≤ p by omega) (show 0 ≤ w t by omega)
  by_contra! bad
  have tail : NoTwo w (t-p) t := by
    intro k l h hit
    have := v.force k p (by omega) (by omega) ⟨pp,d.2.sub (by omega) h.le⟩
    omega
  exact tail.extend pp d.2 le_rfl a (by omega) lt low
lemma Actual.shorten_gap (v : Actual w B M) (ll : 4*B ≤ L)
    (often : ∀ k, L ≤ k → ∀ d, d ≤ B+7 → (Marker.mk k d).recurs w)
    (la : L ≤ a) (low : w a = 2) (pos : 0 < i) (sm : i ≤ 6)
    (gap : NoTwo w (a+1) (a+i))
    (short : ∀ p, CuAt w (a+i) p → i ≤ 3*p) :
    ∃ b, L ≤ b ∧ Block w w a b i ∧ w (b+i) = 2 := by
  classical
  have := v.bp
  have := v.top
  have ex : ∃ n : ℕ, i ≤ n ∧ n < i+B ∧ ∃ b, L ≤ b ∧ Block w w a b i ∧ w (b+n) = 2 := by
    obtain ⟨k,l,h,e⟩ := v.windows (a+i+B) (by omega) 2 le_rfl (by omega)
    exact ⟨(k-a).toNat,by omega,by omega,a,la,fun _ _ _ => rfl,by rwa [show a+↑(k-a).toNat = k by omega]⟩
  let n : ℤ := Nat.find ex
  have en : n = (Nat.find ex:ℤ) := rfl
  obtain ⟨le,up,b,lb,bl,fin⟩ := Nat.find_spec ex
  change i ≤ n at le
  change w (b+n) = 2 at fin
  rcases le.eq_or_lt with eq|lt
  · exact ⟨b,lb,bl,eq.symm ▸ fin⟩
  obtain ⟨c,lc,rep⟩ := (often (b+n+1) (by omega) (n+1) (by omega)).repeat (3*L+12)
  change Block w w c (b+n+1-(n+1)) (n+1) at rep
  rw [show b+n+1-(n+1) = b by omega] at rep
  have same := bl.trans (rep.flip.sub (by omega))
  have first := same 0 le_rfl pos
  rw [add_zero,add_zero,low] at first
  have mid : NoTwo w (c+1) (c+i) := by
    intro k l h hit
    exact gap (a+(k-c)) (by omega) (by omega) (by
      rw [same _ (by omega) (by omega),show c+(k-c) = k by omega,hit])
  have last := (rep n (by omega) (by omega)).trans fin
  have hit : w (c+i) = 3 := by
    have := (v.law (c+i) (by omega)).bounds
    have ne : w (c+i) ≠ 2 := by
      intro e
      have := Nat.find_min' ex (m:=i.toNat)
        ⟨by omega,by omega,c,by omega,same,by rwa [Int.toNat_of_nonneg pos.le]⟩
      omega
    by_contra! bad
    have hi : 4 ≤ w (c+i) := by omega
    obtain ⟨p,pow,_⟩ := (v.law (c+i) (by omega)).high hi
    have pp := pow.1
    have span := mul_le_mul_of_nonneg_right hi pp.le
    have f : w (c+i)*p < i := by
      have tail : NoTwo w (c+i-p) (c+i) := by
        intro k l h e
        have := v.force k p (by omega) (by omega) ⟨pp,pow.2.sub (by omega) h.le⟩
        omega
      by_contra! fail
      exact tail.extend pp pow.2 le_rfl c (by omega) (by omega) first.symm
    have := short p (same.tail.flip.cube (pow.cube (by omega)) (by omega))
    omega
  obtain ⟨p,fit,d⟩ := v.mark _ (by omega : B ≤ c+i) hit
  have pp := d.1
  have inside : i ≤ 3*p := by
    by_contra! bad
    exact (not_le_of_gt bad) (short p (same.tail.flip.cube d bad.le))
  have ge : i ≤ p := by
    by_contra! bad
    exact mid (c+p) (by omega) (by omega)
      ((d.2 c (by omega) (by omega)).symm.trans first.symm)
  have prior : Block w w c (c-p) i := by
    intro k l h
    have e := d.2 (c-p+k) (by omega) (by omega)
    rwa [show c-p+k+p = c+k by omega,eq_comm] at e
  obtain ⟨K,lo,_,_,clear,exit⟩ := v.align (by omega) fit d ⟨c,by omega,by omega,first.symm⟩
  have upper : K < c+n := lt_of_not_ge fun bad => clear _ (by omega) (by omega) last
  have := Nat.find_min' ex (m:=(K-c).toNat)
    ⟨by omega,by omega,c-p,by omega,same.trans prior,
      by rw [show c-p+↑(K-c).toNat = K-p by omega,exit.two]⟩
  omega
end LateGaps

section DirectPair
variable {w : Line} {B M : ℤ}

theorem Actual.wide_pair (v : Actual w B M) (large : 4 ≤ M) :
    ∃ A C, LivePair w A C := by
  have := v.bp
  obtain ⟨U,late⟩ := v.recurrent_tail (B+7)
  let L := max U (4*B)
  have ll : 4*B ≤ L := le_max_right _ _
  have often (k : ℤ) (lk : L ≤ k) := late k ((le_max_left _ _).trans lk)
  obtain ⟨t,lt,_,hit⟩ := v.windows (L+2*B) (by omega) 4 (by omega) large
  obtain ⟨m,le,pos,low,gap⟩ := gap_label (v.windows t (by omega) 2 le_rfl (by omega))
  let a := t-(m:ℤ)
  have ae : a = t-(m:ℤ) := rfl
  have la : L ≤ a := by omega
  have := v.high_after (by omega : 2*B ≤ a) low (by omega) hit.ge
  have h : NoTwo w (a+1) (a+6) := by
    intro i l r
    by_cases lt : i < t
    · exact gap i l lt
    rw [show i = t by omega,hit]
    decide
  have early (k : ℤ) (lo : 1 ≤ k) (hi : k ≤ 4) : w (a+k) = 3 := by
    have := (v.law (a+k) (by omega)).bounds
    have := h (a+k) (by omega) (by omega)
    have := v.high_after (by omega : 2*B ≤ a) low (by omega : a < a+k)
    omega
  have pow : Power w (a+5) 4 1 := by
    refine ⟨by decide,?_⟩
    intro j l r
    rw [show j+1 = a+(j+1-a) by omega,early _ (by omega) (by omega)]
    rw [show j = a+(j-a) by omega,early _ (by omega) (by omega)]
  have high := v.strong _ 4 1 (by omega) (by omega) (by omega) pow
  have := v.high_after (by omega : 2*B ≤ a) low (by omega) high
  have five : w (a+5) = 4 := by omega
  have four := early 4 (by omega) le_rfl
  have last (p : ℤ) (cu : CuAt w (a+6) p) : 6 ≤ 3*p := by
    have := cu.1
    by_contra! small
    have : p = 1 := by omega
    subst p
    have e := cu.2 (a+4) (by omega) (by omega)
    rw [show a+4+1 = a+5 by omega,four,five] at e
    omega
  obtain ⟨x,lx,ex,two⟩ := v.shorten_gap ll often la low (i:=2)
    (by omega) (by omega) (h.sub le_rfl (by omega)) (fun _ d => by have := d.1; omega)
  obtain ⟨y,ly,ey,endp⟩ := v.shorten_gap ll often la low (i:=6)
    (by omega) le_rfl h last
  have hi : w (x+3-2) = 3 := by
    rw [show x+3-2 = x+1 by omega,← ex _ (by omega) (by omega),early _ le_rfl (by omega)]
  have lo : w (x+3-1) = 2 := by rwa [show x+3-1 = x+2 by omega]
  have left : w (y+7-2) = 4 := by
    rw [show y+7-2 = y+5 by omega,← ey _ (by omega) (by omega),five]
  have l : w (y+7-1) = 2 := by rwa [show y+7-1 = y+6 by omega]
  refine ⟨⟨x+3,2⟩,⟨y+7,2⟩,⟨two_marker (by omega) lo,two_marker (by omega) l,?_⟩,
    often _ (by omega) _ (by omega),often _ (by omega) _ (by omega)⟩
  intro b d atB atD
  change Tail w w (x+3) b 2 at atB
  change Tail w w (y+7) d 2 at atD
  have e := atB (-2) le_rfl (by decide)
  have f := atB (-1) (by decide) (by decide)
  have g := atD (-2) le_rfl (by decide)
  have r := atD (-1) (by decide) (by decide)
  change w (x+3-2) = w (b-2) at e
  change w (x+3-1) = w (b-1) at f
  change w (y+7-2) = w (d-2) at g
  change w (y+7-1) = w (d-1) at r
  change b ≤ d-2 ∨ d ≤ b-2
  by_contra! bad
  rcases (show b-2 = d-1 ∨ b = d ∨ d-2 = b-1 by omega) with eq|eq|eq
  · rw [eq] at e
    omega
  · subst b
    omega
  rw [eq] at g
  omega
end DirectPair

section FinalProtocol
variable {w : Line} {B M : ℤ}

theorem Actual.protocol (v : Actual w B M)
    (start : ∀ z D K, Actual z D M → Stable z K → 0 < K →
      (∀ A C, LatePair z A C → LivePair z A C) → ∃ A C, LivePair z A C)
    (isolated : ∀ z D P Q R S, Actual z D M → StrongPair z P Q →
      LiveRow z P Q R → LiveRow z Q P S → ¬ S.repeats → False)
    (both : ∀ z D P Q R S, Actual z D M → StrongPair z P Q →
      LiveRow z P Q R → LiveRow z Q P S → R.repeats → S.repeats → False) : False := by
  have pos := v.bp
  have k := cutoff_ge B M
  obtain ⟨a,D,_,_,g,f⟩ := v.stableDirect (cutoff B M)
  have up (P Q : Marker) (u : LatePair (repad w a) P Q) : LivePair (repad w a) P Q :=
    f.upgrade g.toHistory u (v.eventual_boundDirect u.freqA u.hardA)
      (v.eventual_boundDirect u.freqC u.hardC)
  obtain ⟨A,C,u⟩ := start _ _ _ g f (by omega) up
  obtain ⟨P,Q,h⟩ := u.maximize g
  obtain ⟨R,p⟩ := h.toLivePair.row g
  obtain ⟨S,q⟩ := h.toLivePair.flip.row g
  have best : StrongPair (repad w a) P Q := ⟨h,fun F G y => h.largest _ _ (up F G y)⟩
  by_cases r : R.repeats
  · by_cases s : S.repeats
    · exact both _ _ _ _ _ _ g best p q r s
    exact isolated _ _ _ _ _ _ g best p q s
  exact isolated _ _ _ _ _ _ g best.swap q p r

theorem Actual.binary_start {z : Line} {D K : ℤ} (g : Actual z D 3) (f : Stable z K)
    (pos : 0 < K) (up : ∀ A C, LatePair z A C → LivePair z A C) :
    ∃ A C, LivePair z A C := by
  obtain ⟨A,C,u⟩ := Duo.two_markers g f pos
  exact ⟨A,C,up A C u⟩
end FinalProtocol
end

/- Coordinates for the two return rows.

A marker is specified by its right endpoint and length. All occurrences
are measured by right endpoints. A complete row from one marker to the
other runs to the first hit of the second marker. We take a longest row
whose whole word recurs arbitrarily late. These conditions quantify only
over integers and integer sequences, so they can be used independently
of the record types in the construction above.
-/

private def Admissible (w : ℤ → ℤ) (B M : ℤ) : Prop :=
  0 < B ∧ 3 ≤ M ∧ (∀ i, i < 0 → w i = 0) ∧
  (∀ i, B ≤ i → (2 ≤ w i ∧ w i ≤ M) ∧
    (4 ≤ w i → ∃ p, Power w i (w i) p ∧ w i*p ≤ B) ∧
    (∀ r p, 4 ≤ r → r*p ≤ B → Power w i r p → r ≤ w i)) ∧
  (∀ i, B ≤ i → ∃ d, SqAt w i d) ∧
  (∀ i p, B ≤ i → 3*p ≤ i → CuAt w i p → 3 ≤ w i) ∧
  (∀ i, B ≤ i → w i = 3 → ∃ p, 3*p ≤ i ∧ CuAt w i p) ∧
  (∀ i r p, B ≤ i → 3 ≤ r → r*p ≤ i → Power w i r p → r ≤ w i) ∧
  (∀ i, 2*B ≤ i → Window w i B M)

private def Frequent (w : ℤ → ℤ) (a k : ℤ) : Prop :=
  ∀ N : ℤ, ∃ i, N ≤ i ∧ Tail w w a i k

private def Separated (w : ℤ → ℤ) (a k c l : ℤ) : Prop :=
  (0 < k ∧ w (a-1) = 2 ∧ Hard w a k) ∧
  (0 < l ∧ w (c-1) = 2 ∧ Hard w c l) ∧
  (∀ i j, Tail w w a i k → Tail w w c j l → i ≤ j-l ∨ j ≤ i-k) ∧
  Frequent w a k ∧ Frequent w c l

private def SeparatedLate (w : ℤ → ℤ) (a k c l : ℤ) : Prop :=
  Frequent w a k ∧ Frequent w c l ∧ 0 < k ∧ 0 < l ∧
  w (a-1) = 2 ∧ w (c-1) = 2 ∧
  (∃ N : ℤ, ∀ i, N ≤ i → Tail w w a i k → ∀ d, SqAt w i d → k ≤ d) ∧
  (∃ N : ℤ, ∀ j, N ≤ j → Tail w w c j l → ∀ d, SqAt w j d → l ≤ d) ∧
  (∃ N : ℤ, ∀ i j, N ≤ i → N ≤ j → Tail w w a i k → Tail w w c j l →
    i ≤ j-l ∨ j ≤ i-k)

private def MaximalPair (w : ℤ → ℤ) (a k c l : ℤ) : Prop :=
  Separated w a k c l ∧
  (∀ b d f g, Separated w b d f g → d+g ≤ k+l) ∧
  (∀ b d f g, SeparatedLate w b d f g → d+g ≤ k+l)

private def Passage (w : ℤ → ℤ) (a k c l x y : ℤ) : Prop :=
  x < y ∧ Tail w w c y l ∧ (∀ b, x < b → Tail w w c b l → y ≤ b) ∧
  Tail w w a x k ∧ Frequent w y (y-x+k)

private def Longest (w : ℤ → ℤ) (a k c l x y : ℤ) : Prop :=
  Passage w a k c l x y ∧ ∀ u v, Passage w a k c l u v → v-u ≤ y-x

private def RowInside (w : ℤ → ℤ) (k x y : ℤ) : Prop :=
  ∃ t, x < t ∧ t < y ∧ Tail w w x t k

/-- On the row from the second marker back to the first, the second
marker cannot be isolated. The two directions can be exchanged. -/
def H1 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v : ℤ),
    Admissible w B M → MaximalPair w a k c l →
    Longest w a k c l x y → Longest w c l a k u v →
    ¬ RowInside w l u v → False

/-- It is impossible that each marker occurs again strictly inside its
own longest return row. -/
def H2 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v : ℤ),
    Admissible w B M → MaximalPair w a k c l →
    Longest w a k c l x y → Longest w c l a k u v →
    RowInside w k x y → RowInside w l u v → False

/-- A recurrent marker that is hard from some point on has bounded
length. This coordinate form also applies when the discarded prefix
of the original orbit has already been removed. -/
theorem marker_length {w : ℤ → ℤ} {B M t n : ℤ}
    (orbit : Admissible w B M) (often : Frequent w t n)
    (hard : ∃ N : ℤ, ∀ i, N ≤ i → Tail w w t i n → ∀ d, SqAt w i d → n ≤ d) :
    n ≤ cutoff B M := by
  obtain ⟨p,top,pad,law,support,force,mark,strong,windows⟩ := orbit
  have act : Actual w B M := by
    refine ⟨⟨p,pad,?_,support,force,mark⟩,top,strong,windows⟩
    intro i l
    obtain ⟨a,b,c⟩ := law i l
    exact ⟨a,b,c⟩
  have e : repad w 0 = w := by
    funext i
    unfold repad
    split
    · exact (act.pad i (by omega)).symm
    rw [zero_add]
  apply act.eventual_boundDirect (A := ⟨t,n⟩) (a := 0)
  · rw [e]
    exact often
  rw [e]
  exact hard

section Coordinates
variable {w : Line} {A C : Marker} {R : Row} {B M a k c l x y : ℤ}

lemma Actual.admissible (g : Actual w B M) : Admissible w B M :=
  ⟨g.bp, g.top, g.pad, fun i h => ⟨(g.law i h).bounds, (g.law i h).high,
    (g.law i h).lower⟩, g.support, g.force, g.mark, g.strong, g.windows⟩

lemma live_iff_separated : LivePair w A C ↔ Separated w A.stop A.len C.stop C.len := by
  constructor
  · intro h
    exact ⟨⟨h.left.pos,h.left.low,h.left.hard⟩,⟨h.right.pos,h.right.low,h.right.hard⟩,
      h.apart,h.oftenA,h.oftenC⟩
  rintro ⟨⟨p,q,r⟩,⟨s,t,u⟩,v,f,g⟩
  exact ⟨⟨⟨p,q,r⟩,⟨s,t,u⟩,v⟩,f,g⟩

lemma StrongPair.maximal (g : StrongPair w A C) :
    MaximalPair w A.stop A.len C.stop C.len := by
  refine ⟨live_iff_separated.mp g.toLivePair,?_,?_⟩
  · intro b d f j h
    exact g.largest ⟨b,d⟩ ⟨f,j⟩ (live_iff_separated.mpr h)
  rintro b d f j ⟨p,q,r,s,t,u,v,x,y⟩
  exact g.late ⟨b,d⟩ ⟨f,j⟩ ⟨p,q,r,s,t,u,v,x,y⟩

lemma span_iff_passage : LiveSpan w A C x y ↔ Passage w A.stop A.len C.stop C.len x y := by
  constructor
  · intro h
    exact ⟨h.1.later,h.1.hit,h.1.first,h.1.fromA,h.2⟩
  rintro ⟨p,q,r,s,t⟩
  exact ⟨⟨⟨p,q,r⟩,s⟩,t⟩

lemma LiveRow.longest (p : LiveRow w A C R) :
    Longest w A.stop A.len C.stop C.len R.a R.c ∧
      (R.repeats ↔ RowInside w A.len R.a R.c) := by
  obtain ⟨x,y,h,b,rfl⟩ := p
  exact ⟨⟨span_iff_passage.mp h,fun u v g => b u v (span_iff_passage.mpr g)⟩,Iff.rfl⟩

theorem Actual.excluded (iso : H1) (both : H2) (v : Actual w B M)
    (start : ∀ z D K, Actual z D M → Stable z K → 0 < K →
      (∀ P Q, LatePair z P Q → LivePair z P Q) → ∃ P Q, LivePair z P Q) : False := by
  apply v.protocol start
  · intro z D P Q R S h g p q alone
    exact iso z D M P.stop P.len Q.stop Q.len R.a R.c S.a S.c
      h.admissible g.maximal p.longest.1 q.longest.1 (mt q.longest.2.mpr alone)
  intro z D P Q R S h g p q r s
  exact both z D M P.stop P.len Q.stop Q.len R.a R.c S.a S.c
    h.admissible g.maximal p.longest.1 q.longest.1 (p.longest.2.mp r) (q.longest.2.mp s)
end Coordinates

theorem main : H1 → H2 → type_of% @Arxiv.«0912.2382».curling_number_conjecture := by
  intro iso both
  apply Restart.fromTail
  · exact finish_binary fun _ _ v =>
      Actual.excluded iso both v (fun _ _ _ => Actual.binary_start)
  exact finish_upper fun _ _ _ big v =>
    Actual.excluded iso both v (fun _ _ _ g _ _ _ => g.wide_pair big)

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3
