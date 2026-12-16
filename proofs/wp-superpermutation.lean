import OMAStatements.S_wp_superpermutation
import Mathlib

-- Credit: Sub-Egan superpermutation construction based on Greg Egan's (2018)
-- conjecture/framework, Jay Pantone's (2026) slice-completion-transport method,
-- and Uku Raudvere's (2026) k=7 base decomposition.

namespace OMA.P_wp_superperm_M1

open List

/-- Insert `a` into `l` at index `p`. -/
def qA {α : Type*} (l : List α) (p : ℕ) (a : α) : List α :=
  l.take p ++ a :: l.drop p

@[simp]
theorem insertAt_zero {α : Type*} (l : List α) (a : α) :
    qA l 0 a = a :: l := by
  simp [qA]

theorem insertAt_length_eq {α : Type*} (l : List α) (a : α) :
    qA l l.length a = l ++ [a] := by
  simp [qA]

@[simp]
theorem qD {α : Type*} (l : List α) (p : ℕ) (a : α) :
    (qA l p a).length = l.length + 1 := by
  simp [qA]
  omega

theorem insertAt_perm {α : Type*} (l : List α) (p : ℕ) (a : α) :
    qA l p a ~ a :: l := by
  rw [qA]
  have h := perm_middle (a := a) (l₁ := l.take p) (l₂ := l.drop p)
  rw [List.take_append_drop] at h
  exact h

theorem nodup_insertAt {α : Type*} {l : List α} {p : ℕ} {a : α}
    (hl : l.Nodup) (ha : a ∉ l) : (qA l p a).Nodup :=
  (insertAt_perm l p a).nodup_iff.mpr (nodup_cons.mpr ⟨ha, hl⟩)

@[simp]
theorem mem_insertAt {α : Type*} {l : List α} {p : ℕ} {a x : α} :
    x ∈ qA l p a ↔ x = a ∨ x ∈ l := by
  simpa [mem_cons] using (insertAt_perm l p a).mem_iff (a := x)

theorem zi {α β : Type*} (f : α → β) (l : List α) (p : ℕ) (a : α) :
    (qA l p a).map f = qA (l.map f) p (f a) := by
  simp [qA, List.map_take, List.map_drop]

theorem zs {α : Type*} (l₁ l₂ : List α) {p : ℕ} (hp : p ≤ l₁.length) (a : α) :
    qA (l₁ ++ l₂) p a = qA l₁ p a ++ l₂ := by
  simp [qA, List.take_append_of_le_length hp, List.drop_append_of_le_length hp]

theorem qy {α : Type*} (l₁ l₂ : List α) {p : ℕ} (hp : l₁.length ≤ p) (a : α) :
    qA (l₁ ++ l₂) p a = l₁ ++ qA l₂ (p - l₁.length) a := by
  simp [qA, List.take_append, List.drop_append, List.take_of_length_le hp,
    List.drop_of_length_le hp]

theorem insertAt_take_le {α : Type*} (l : List α) {q k : ℕ} (hqk : q ≤ k) (a : α) :
    (qA l q a).take (k + 1) = qA (l.take k) q a := by
  rw [qA, qA, List.take_append, List.take_take, List.take_take,
    Nat.min_eq_right (by omega : q ≤ k + 1), Nat.min_eq_left hqk]
  rcases le_or_gt q l.length with hql | hql
  · have hlen : (l.take q).length = q := List.length_take_of_le hql
    rw [hlen]
    have hsub : k + 1 - q = (k - q) + 1 := by omega
    rw [hsub, List.take_succ_cons, List.drop_take]
  · have hqk' : l.length ≤ k := by omega
    rw [List.take_of_length_le hql.le, List.take_of_length_le hqk',
      List.drop_of_length_le hql.le, List.take_of_length_le (by simp; omega)]

theorem insertAt_take_ge {α : Type*} (l : List α) {q k : ℕ}
    (hkq : k ≤ q) (hkl : k ≤ l.length) (a : α) :
    (qA l q a).take k = l.take k := by
  rw [qA, List.take_append_of_le_length (by simp; omega), List.take_take,
    Nat.min_eq_left hkq]

theorem insertAt_drop_le {α : Type*} (l : List α) {p q : ℕ}
    (hpq : p ≤ q) (hpl : p ≤ l.length) (a : α) :
    (qA l q a).drop p = qA (l.drop p) (q - p) a := by
  rw [qA, qA, List.drop_append_of_le_length (by simp; omega), List.drop_take,
    List.drop_drop, Nat.add_sub_cancel' hpq]

theorem insertAt_drop_gt {α : Type*} (l : List α) {p q : ℕ}
    (hqp : q < p) (hql : q ≤ l.length) (a : α) :
    (qA l q a).drop p = l.drop (p - 1) := by
  have hlen : (l.take q).length = q := List.length_take_of_le hql
  have hnil : (l.take q).drop p = [] := List.drop_of_length_le (by rw [hlen]; omega)
  have hd : p - q = (p - q - 1) + 1 := by omega
  rw [qA, List.drop_append, hnil, hlen, List.nil_append, hd, List.drop_succ_cons,
    List.drop_drop]
  congr 1
  omega

theorem insertAt_comm_le {α : Type*} (l : List α) {q p : ℕ}
    (hqp : q ≤ p) (hpl : p ≤ l.length) (a b : α) :
    qA (qA l p a) q b = qA (qA l q b) (p + 1) a := by
  have lhs_eq : qA (qA l p a) q b =
      l.take q ++ b :: ((l.drop q).take (p - q) ++ a :: l.drop p) := by
    nth_rw 1 [qA]
    rw [insertAt_take_ge l hqp (hqp.trans hpl) a,
      insertAt_drop_le l hqp (hqp.trans hpl) a, qA, List.drop_drop,
      Nat.add_sub_cancel' hqp]
  have rhs_eq : qA (qA l q b) (p + 1) a =
      (l.take q ++ b :: (l.drop q).take (p - q)) ++ a :: l.drop p := by
    nth_rw 1 [qA]
    rw [insertAt_take_le l hqp b, insertAt_drop_gt l (by omega) (hqp.trans hpl) b,
      Nat.add_sub_cancel, qA, List.take_take, Nat.min_eq_left hqp, List.drop_take]
  rw [lhs_eq, rhs_eq, List.append_assoc, List.cons_append]

theorem insertAt_comm_gt {α : Type*} (l : List α) {p q : ℕ}
    (hpq : p < q) (hql : q ≤ l.length + 1) (a b : α) :
    qA (qA l p a) q b = qA (qA l (q - 1) b) p a := by
  have hpq1 : p ≤ q - 1 := by omega
  have hql1 : q - 1 ≤ l.length := by omega
  symm
  rw [insertAt_comm_le l hpq1 hql1 b a]
  simp [Nat.sub_add_cancel (by omega : 1 ≤ q)]

theorem rotate_infix_self_append {α : Type*} (l : List α) (j : ℕ) :
    l.rotate j <:+: l ++ l := by
  rw [List.rotate_eq_drop_append_take_mod]
  set m := j % l.length
  refine ⟨l.take m, l.drop m, ?_⟩
  simp only [← List.append_assoc]
  rw [List.take_append_drop, List.append_assoc, List.take_append_drop]

theorem insertAt_rotate_exists {α : Type*} {c : List α} {h r q : ℕ}
    (hc : c.length = h) (hh : 1 ≤ h) (hr : r < h) (hq : q ≤ h) (a : α) :
    ∃ i < h, ∃ r' < h + 1, qA (c.rotate r) q a = (qA c i a).rotate r' := by
  rw [List.rotate_eq_drop_append_take (by omega)]
  set A := c.drop r
  set B := c.take r
  have hAlen : A.length = h - r := by simp [A, hc]
  have hBlen : B.length = r := List.length_take_of_le (by omega)
  have hc_split : c = B ++ A := (List.take_append_drop r c).symm
  rcases lt_trichotomy q (h - r) with hq1 | hq1 | hq1
  · refine ⟨r + q, by omega, r, by omega, ?_⟩
    rw [zs A B (by omega) a]
    conv_rhs => rw [hc_split]
    rw [qy B A (by omega) a, hBlen]
    have hrq : r + q - r = q := by omega
    rw [hrq, ← hBlen, List.rotate_append_length_eq]
  · rcases eq_or_lt_of_le hq with hqh_eq | hqh
    · have hr0 : r = 0 := by omega
      subst hr0
      refine ⟨0, by omega, 1, by omega, ?_⟩
      simp [A, B, qA, hqh_eq, List.take_of_length_le hc.le, List.drop_of_length_le hc.le]
    · refine ⟨r + q - h, by omega, r + 1, by omega, ?_⟩
      have hi0 : q - (h - r) = r + q - h := by omega
      rw [qy A B (by omega) a, hAlen, hi0]
      conv_rhs => rw [hc_split]
      rw [zs B A (by omega) a]
      have hBia : (qA B (r + q - h) a).length = r + 1 := by simp [hBlen]
      rw [← hBia, List.rotate_append_length_eq]
  · rcases eq_or_lt_of_le hq with hqh_eq | hqh
    · refine ⟨r, hr, r + 1, by omega, ?_⟩
      rw [qy A B (by omega) a, hAlen, hqh_eq]
      have hhB : h - (h - r) = r := by omega
      rw [hhB, ← hBlen, insertAt_length_eq]
      conv_rhs => rw [hc_split]
      rw [qy B A (by omega) a, hBlen, Nat.sub_self, insertAt_zero]
      have hBa : (B ++ [a]).length = r + 1 := by simp [hBlen]
      calc A ++ (B ++ [a])
        _ = (B ++ [a] ++ A).rotate (B ++ [a]).length := (List.rotate_append_length_eq (B ++ [a]) A).symm
        _ = (B ++ a :: A).rotate (r + 1) := by simp [hBa, List.append_assoc]
    · refine ⟨r + q - h, by omega, r + 1, by omega, ?_⟩
      rw [qy A B (by omega) a, hAlen]
      have hi : q - (h - r) = r + q - h := by omega
      rw [hi]
      conv_rhs => rw [hc_split]
      rw [zs B A (by omega) a]
      have hBia : (qA B (r + q - h) a).length = r + 1 := by simp [hBlen]
      rw [← hBia, List.rotate_append_length_eq]

/-- Directed edge in the endpoint graph on words of length `h`. -/
structure Edge (α : Type*) (h : ℕ) where
  src : List α
  dst : List α
  body : List α
  src_len : src.length = h
  dst_len : dst.length = h
  ends_with : dst <:+ src ++ body

/-- Source vertex of a nonempty edge list (total helper avoiding dependent casts). -/
def headSrc {α : Type*} {h : ℕ} : List (Edge α h) → List α
  | [] => []
  | e :: _ => e.src

/-- Inductive validity of a walk starting at `v`. -/
def qR {α : Type*} {h : ℕ} : List α → List (Edge α h) → Prop
  | _, [] => True
  | v, e :: es => e.src = v ∧ qR e.dst es

/-- End vertex of a walk starting at `v`. -/
def walkEnd {α : Type*} {h : ℕ} (v : List α) : List (Edge α h) → List α
  | [] => v
  | e :: es => walkEnd e.dst es

/-- Total body length of a walk. -/
def qF {α : Type*} {h : ℕ} (w : List (Edge α h)) : ℕ :=
  (w.map (fun e => e.body.length)).sum

/-- Word spelled by a walk starting at `v`. -/
def walkWord {α : Type*} {h : ℕ} (v : List α) (w : List (Edge α h)) : List α :=
  v ++ (w.map (·.body)).flatten

/-- All vertices visited along a walk starting at `v`. -/
def zQ {α : Type*} {h : ℕ} (v : List α) (w : List (Edge α h)) : List (List α) :=
  v :: w.map (·.dst)

theorem qm {α : Type*} {h : ℕ} (w₁ w₂ : List (Edge α h)) :
    qF (w₁ ++ w₂) = qF w₁ + qF w₂ := by
  simp [qF]

theorem walkWord_length {α : Type*} {h : ℕ} (v : List α) (w : List (Edge α h)) :
    (walkWord v w).length = v.length + qF w := by
  simp [walkWord, qF, List.length_flatten, Function.comp_def]

theorem qz {α : Type*} {h : ℕ} (v : List α) (w₁ w₂ : List (Edge α h)) :
    qR v (w₁ ++ w₂) ↔ qR v w₁ ∧ qR (walkEnd v w₁) w₂ := by
  induction w₁ generalizing v with
  | nil => simp [qR, walkEnd]
  | cons e w₁ ih =>
    simp only [List.cons_append, qR, walkEnd, ih]
    tauto

theorem qt {α : Type*} {h : ℕ} (v : List α) (w₁ w₂ : List (Edge α h)) :
    walkEnd v (w₁ ++ w₂) = walkEnd (walkEnd v w₁) w₂ := by
  induction w₁ generalizing v with
  | nil => simp [walkEnd]
  | cons e w₁ ih => simp [walkEnd, ih]

theorem walkWord_ends_with {α : Type*} {h : ℕ} {v : List α} {w : List (Edge α h)}
    (hv : qR v w) : walkEnd v w <:+ walkWord v w := by
  induction w generalizing v with
  | nil => simp [walkEnd, walkWord]
  | cons e es ih =>
    rcases hv with ⟨rfl, hes⟩
    have ihs := ih hes
    rcases e.ends_with with ⟨p, hp⟩
    rw [walkWord, List.map_cons, List.flatten_cons, ← List.append_assoc, ← hp, List.append_assoc]
    exact ihs.trans (List.suffix_append p _)

theorem edge_infix_walkWord {α : Type*} {h : ℕ} {v : List α} {w : List (Edge α h)}
    (hv : qR v w) : ∀ e ∈ w, e.src ++ e.body <:+: walkWord v w := by
  induction w generalizing v with
  | nil => intro e he; cases he
  | cons e₁ es ih =>
    intro e he
    rcases hv with ⟨rfl, hes⟩
    rcases List.mem_cons.mp he with rfl | he_es
    · refine ⟨[], (es.map (·.body)).flatten, ?_⟩
      simp [walkWord, List.append_assoc]
    · have ih_e := ih hes e he_es
      rcases e₁.ends_with with ⟨p, hp⟩
      rw [walkWord, List.map_cons, List.flatten_cons, ← List.append_assoc, ← hp, List.append_assoc]
      exact ih_e.trans (List.suffix_append p _).isInfix

/-- Nonempty closed trail in the endpoint graph. -/
structure ClosedTrail (α : Type*) (h : ℕ) where
  edges : List (Edge α h)
  nonempty : edges ≠ []
  valid : qR (edges.head nonempty).src edges
  closed : walkEnd (edges.head nonempty).src edges = (edges.head nonempty).src

theorem head_eq_headSrc {α : Type*} {h : ℕ} (l : List (Edge α h)) (hne : l ≠ []) :
    (l.head hne).src = headSrc l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons hd tl => rfl

theorem rotateClosedTrail {α : Type*} {h : ℕ} (C : ClosedTrail α h) {u : List α}
    (hu : u ∈ C.edges.map (·.src)) :
    ∃ C' : List (Edge α h), C' ≠ [] ∧ qR u C' ∧ walkEnd u C' = u ∧
      qF C' = qF C.edges ∧ ∀ e ∈ C.edges, e ∈ C' := by
  rcases List.mem_map.mp hu with ⟨a, ha_mem, rfl⟩
  rcases List.append_of_mem ha_mem with ⟨l₁, l₂, hl⟩
  have hvalid : qR (headSrc C.edges) C.edges := by
    rw [← head_eq_headSrc C.edges C.nonempty]; exact C.valid
  have hclosed : walkEnd (headSrc C.edges) C.edges = headSrc C.edges := by
    rw [← head_eq_headSrc C.edges C.nonempty]; exact C.closed
  cases l₁ with
  | nil =>
    simp at hl
    rw [hl] at hvalid hclosed
    exact ⟨a :: l₂, by simp, hvalid, hclosed, by simp [hl], fun _ hx => by rw [← hl]; exact hx⟩
  | cons hd tl =>
    set pre := hd :: tl
    set post := a :: l₂
    rw [hl] at hvalid hclosed
    change qR hd.src (pre ++ post) at hvalid
    change walkEnd hd.src (pre ++ post) = hd.src at hclosed
    rw [qz] at hvalid
    rw [qt] at hclosed
    have hweq : walkEnd hd.src pre = a.src := by
      rcases hvalid.2 with ⟨heq, _⟩
      exact heq.symm
    have hpost_val : qR a.src post := by
      rcases hvalid.2 with ⟨_, htail⟩
      exact ⟨rfl, htail⟩
    rw [hweq] at hclosed
    have hvalid_rot : qR a.src (post ++ pre) := by
      rw [qz]
      exact ⟨hpost_val, by rw [hclosed]; exact hvalid.1⟩
    have hclosed_rot : walkEnd a.src (post ++ pre) = a.src := by
      rw [qt, hclosed, hweq]
    refine ⟨post ++ pre, by simp [post], hvalid_rot, hclosed_rot, ?_, ?_⟩
    · rw [qm, Nat.add_comm (qF post), ← qm, ← hl]
    · intro e he
      rw [hl] at he
      rcases List.mem_append.mp he with h1 | h2
      · exact List.mem_append_right _ h1
      · exact List.mem_append_left _ h2

theorem spliceClosed {α : Type*} {h : ℕ} {v u : List α} {w : List (Edge α h)}
    (hv : qR v w) (hu_w : u ∈ zQ v w)
    (C : ClosedTrail α h) (hu_C : u ∈ C.edges.map (·.src)) :
    ∃ w' : List (Edge α h), qR v w' ∧ walkEnd v w' = walkEnd v w ∧
      (∀ x ∈ zQ v w, x ∈ zQ v w') ∧
      (∀ e ∈ w, e ∈ w') ∧ (∀ e ∈ C.edges, e ∈ w') ∧
      qF w' = qF w + qF C.edges := by
  rcases rotateClosedTrail C hu_C with ⟨C', _, hCv, hCe, hClen, hCmem⟩
  rw [zQ, List.mem_cons] at hu_w
  rcases hu_w with rfl | hu_dst
  · refine ⟨C' ++ w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [qz]; exact ⟨hCv, by rw [hCe]; exact hv⟩
    · rw [qt, hCe]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_dst
      · exact List.mem_cons_self
      · rcases List.mem_map.mp hx_dst with ⟨e, he, rfl⟩
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, List.mem_append_right _ he, rfl⟩)
    · intro e he; exact List.mem_append_right _ he
    · intro e he; exact List.mem_append_left _ (hCmem e he)
    · rw [qm, hClen, Nat.add_comm]
  · rcases List.mem_map.mp hu_dst with ⟨e₀, he₀_mem, rfl⟩
    rcases List.append_of_mem he₀_mem with ⟨w₁, w₂, rfl⟩
    have hv' := hv
    rw [show w₁ ++ e₀ :: w₂ = (w₁ ++ [e₀]) ++ w₂ by simp] at hv'
    rw [qz] at hv'
    have hend_pre : walkEnd v (w₁ ++ [e₀]) = e₀.dst := by
      rw [qt]; rfl
    rw [hend_pre] at hv'
    refine ⟨(w₁ ++ [e₀]) ++ C' ++ w₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [qz, qz]
      refine ⟨⟨hv'.1, ?_⟩, ?_⟩
      · rw [hend_pre]; exact hCv
      · rw [qt, hend_pre, hCe]; exact hv'.2
    · rw [qt, qt, hend_pre, hCe]
      rw [show w₁ ++ e₀ :: w₂ = (w₁ ++ [e₀]) ++ w₂ by simp, qt, hend_pre]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_dst
      · exact List.mem_cons_self
      · rcases List.mem_map.mp hx_dst with ⟨e, he, rfl⟩
        have he' : e ∈ (w₁ ++ [e₀]) ++ C' ++ w₂ := by
          simp at he ⊢
          tauto
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he', rfl⟩)
    · intro e he
      simp at he ⊢
      tauto
    · intro e he
      exact List.mem_append_left _ (List.mem_append_right _ (hCmem e he))
    · rw [qm, qm, hClen]
      have hlen_orig : qF (w₁ ++ e₀ :: w₂) = qF (w₁ ++ [e₀]) + qF w₂ := by
        rw [← qm]; simp
      rw [hlen_orig]
      omega

/-- Build an indexed segment of edges when consecutive edges match. -/
def zY {α : Type*} {h : ℕ} (f : ℕ → Edge α h) : ℕ → ℕ → List (Edge α h)
  | _, 0 => []
  | k, m + 1 => f k :: zY f (k + 1) m

theorem rangeEdges_valid {α : Type*} {h : ℕ} (f : ℕ → Edge α h)
    (hstep : ∀ i, (f i).dst = (f (i + 1)).src) :
    ∀ k m, qR (f k).src (zY f k m)
  | _, 0 => trivial
  | k, m + 1 => ⟨rfl, by rw [hstep k]; exact rangeEdges_valid f hstep (k + 1) m⟩

theorem rangeEdges_length {α : Type*} {h : ℕ} (f : ℕ → Edge α h) :
    ∀ k m, (zY f k m).length = m
  | _, 0 => rfl
  | k, m + 1 => by simp [zY, rangeEdges_length f (k + 1) m]

theorem rangeEdges_bodyLen {α : Type*} {h : ℕ} (f : ℕ → Edge α h) {c : ℕ}
    (hc : ∀ i, (f i).body.length = c) :
    ∀ k m, qF (zY f k m) = m * c
  | _, 0 => by simp [zY, qF]
  | k, m + 1 => by
    simp [zY, qF, hc k]
    have ih := rangeEdges_bodyLen f hc (k + 1) m
    simp [qF] at ih
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm c]

theorem rangeEdges_mem_verts {α : Type*} {h : ℕ} (f : ℕ → Edge α h)
    (hstep : ∀ i, (f i).dst = (f (i + 1)).src) :
    ∀ k m j, j ≤ m → (f (k + j)).src ∈ zQ (f k).src (zY f k m)
  | k, _, 0, _ => by simp [zQ]
  | k, 0, j + 1, hj => by omega
  | k, m + 1, j + 1, hj => by
    have ih := rangeEdges_mem_verts f hstep (k + 1) m j (by omega)
    rw [zQ, zY, List.map_cons, List.mem_cons]
    right
    rw [hstep k]
    have hadd : k + (j + 1) = (k + 1) + j := by omega
    rw [hadd]
    exact ih

/-- Single connector edge rotating `cyc` from step `r` to `r + 1`. -/
def zl {α : Type*} {h : ℕ} (cyc : List α) (hc : cyc.length = h) (hh : 1 ≤ h) (r : ℕ) :
    Edge α h where
  src := cyc.rotate r
  dst := cyc.rotate (r + 1)
  body := [cyc[r % h]'(by rw [hc]; exact Nat.mod_lt r (by omega))]
  src_len := by simp [hc]
  dst_len := by simp [hc]
  ends_with := by
    have hne : cyc.rotate r ≠ [] := by rw [← List.length_pos_iff_ne_nil]; simp [hc]; omega
    have hhead : (cyc.rotate r).head hne = cyc[r % h]'(by rw [hc]; exact Nat.mod_lt r (by omega)) := by
      rw [List.head_eq_getElem_zero, List.getElem_rotate]
      congr 1
      simp [hc]
    have hcons : cyc.rotate r = (cyc[r % h]'(by rw [hc]; exact Nat.mod_lt r (by omega))) :: (cyc.rotate r).tail := by
      conv_lhs => rw [← List.cons_head_tail hne, hhead]
    have hrot1 : cyc.rotate (r + 1) = (cyc.rotate r).tail ++ [cyc[r % h]'(by rw [hc]; exact Nat.mod_lt r (by omega))] := by
      rw [← List.rotate_rotate, hcons]
      simp [List.rotate_cons_succ]
    refine ⟨[cyc[r % h]'(by rw [hc]; exact Nat.mod_lt r (by omega))], ?_⟩
    conv_rhs => rw [hcons]
    rw [List.cons_append, hrot1]
    simp

/-- Open `(h - 1)`-edge connector walk starting at `cyc` and visiting all rotations `r < h`. -/
def zJ {α : Type*} {h : ℕ} (cyc : List α) (hc : cyc.length = h) (hh : 1 ≤ h) :
    List (Edge α h) :=
  zY (zl cyc hc hh) 0 (h - 1)

theorem connectorWalk_valid {α : Type*} {h : ℕ} (cyc : List α) (hc : cyc.length = h) (hh : 1 ≤ h) :
    qR cyc (zJ cyc hc hh) := by
  have hv := rangeEdges_valid (zl cyc hc hh) (fun _ => rfl) 0 (h - 1)
  simpa [zJ, zl] using hv

theorem connectorWalk_bodyLen {α : Type*} {h : ℕ} (cyc : List α) (hc : cyc.length = h) (hh : 1 ≤ h) :
    qF (zJ cyc hc hh) = h - 1 := by
  have hb := rangeEdges_bodyLen (zl cyc hc hh) (fun _ => rfl) 0 (h - 1)
  simpa [zJ] using hb

theorem connectorWalk_mem_verts {α : Type*} {h : ℕ} (cyc : List α) (hc : cyc.length = h) (hh : 1 ≤ h)
    {r : ℕ} (hr : r < h) :
    cyc.rotate r ∈ zQ cyc (zJ cyc hc hh) := by
  have hm := rangeEdges_mem_verts (zl cyc hc hh) (fun _ => rfl) 0 (h - 1) r (by omega)
  simpa [zJ, zl] using hm

/-- Sequentially splice a bucket of closed trails into an open walk. -/
noncomputable def spliceBucket {α : Type*} {h : ℕ} (v : List α) (w : List (Edge α h))
    (hv : qR v w) :
    (bucket : List (ClosedTrail α h)) →
    (∀ C ∈ bucket, ∃ u ∈ zQ v w, u ∈ C.edges.map (·.src)) →
    { w' : List (Edge α h) // qR v w' ∧
        qF w' = qF w + (bucket.map (fun C => qF C.edges)).sum ∧
        (∀ e ∈ w, e ∈ w') ∧
        ∀ C ∈ bucket, ∀ e ∈ C.edges, e ∈ w' }
  | [], _ => ⟨w, hv, by simp, fun _ he => he, fun _ hC => by cases hC⟩
  | C :: Cs, hhit => by
    have hC0 : ∃ u ∈ zQ v w, u ∈ C.edges.map (·.src) := hhit C List.mem_cons_self
    let u := Classical.choose hC0
    have hu := Classical.choose_spec hC0
    let sp := spliceClosed hv hu.1 C hu.2
    let w1 := Classical.choose sp
    have hw1 := Classical.choose_spec sp
    have hhit' : ∀ C' ∈ Cs, ∃ u' ∈ zQ v w1, u' ∈ C'.edges.map (·.src) := by
      intro C' hC'
      rcases hhit C' (List.mem_cons_of_mem C hC') with ⟨u', hu'w, hu'C⟩
      exact ⟨u', hw1.2.2.1 u' hu'w, hu'C⟩
    let rest := spliceBucket v w1 hw1.1 Cs hhit'
    refine ⟨rest.1, rest.2.1, ?_, ?_, ?_⟩
    · rw [rest.2.2.1, hw1.2.2.2.2.2, List.map_cons, List.sum_cons]
      omega
    · intro e he
      exact rest.2.2.2.1 e (hw1.2.2.2.1 e he)
    · intro C' hC' e he
      rcases List.mem_cons.mp hC' with rfl | hCs
      · exact rest.2.2.2.1 e (hw1.2.2.2.2.1 e he)
      · exact rest.2.2.2.2 C' hCs e he

theorem zr {ι : Type*} (l : List ι) (p : ι → Bool) (g : ι → ℕ) :
    ((l.filter p).map g).sum = (l.map (fun x => if p x then g x else 0)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : p x <;> simp [hp, ih]

theorem sum_finset_map_sum {ι κ : Type*} (s : Finset κ) (l : List ι) (f : κ → ι → ℕ) :
    ∑ k ∈ s, (l.map (f k)).sum = (l.map (fun i => ∑ k ∈ s, f k i)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem infix_flatten_of_mem {α : Type*} {p : List α} {L : List (List α)} (hp : p ∈ L) :
    p <:+: L.flatten := by
  rcases List.append_of_mem hp with ⟨l₁, l₂, rfl⟩
  exact ⟨l₁.flatten, l₂.flatten, by simp⟩

theorem qk {α : Type*} (l : List α) (g : α → ℕ) :
    ((List.finRange l.length).map (fun j : Fin l.length => g (l.get j))).sum = (l.map g).sum := by
  have h : (List.finRange l.length).map l.get = l :=
    List.ext_getElem (by simp) (fun i hi _ => by simp)
  conv_rhs => rw [← h, List.map_map]
  rfl

/-- Concatenate spliced connector walks across all connector cycles. -/
theorem assembleFromTrails {α : Type*} {h : ℕ} (hh : 1 ≤ h)
    (trails : List (ClosedTrail α h)) (cycs : List (List α))
    (hcycs : ∀ c ∈ cycs, c.length = h)
    (hhits : ∀ C ∈ trails, ∃ ci : Fin cycs.length, ∃ r : Fin h,
      (cycs[ci]).rotate r.val ∈ C.edges.map (·.src)) :
    ∃ word : List α,
      (∀ C ∈ trails, ∀ e ∈ C.edges, e.src ++ e.body <:+: word) ∧
      word.length = (trails.map (fun C => qF C.edges)).sum + (2 * h - 1) * cycs.length := by
  classical
  let assign : Fin trails.length → Fin cycs.length :=
    fun j => Classical.choose (hhits trails[j] (List.getElem_mem j.isLt))
  have hassign_spec : ∀ j : Fin trails.length, ∃ r : Fin h,
      (cycs[assign j]).rotate r.val ∈ trails[j].edges.map (·.src) :=
    fun j => Classical.choose_spec (hhits trails[j] (List.getElem_mem j.isLt))
  let idxsOf : Fin cycs.length → List (Fin trails.length) :=
    fun ci => (List.finRange trails.length).filter (fun j => decide (assign j = ci))
  let bucket : Fin cycs.length → List (ClosedTrail α h) :=
    fun ci => (idxsOf ci).map (fun j => trails[j])
  have hbucket_hit : ∀ ci : Fin cycs.length, ∀ C ∈ bucket ci,
      ∃ u ∈ zQ cycs[ci] (zJ cycs[ci] (hcycs _ (List.getElem_mem ci.isLt)) hh),
        u ∈ C.edges.map (·.src) := by
    intro ci C hC
    rcases List.mem_map.mp hC with ⟨j, hj, rfl⟩
    have hj_assign : assign j = ci := by
      have hf := (List.mem_filter.mp hj).2
      simpa using hf
    rcases hassign_spec j with ⟨r, hr⟩
    refine ⟨(cycs[ci]).rotate r.val,
      connectorWalk_mem_verts cycs[ci] (hcycs _ (List.getElem_mem ci.isLt)) hh r.isLt, ?_⟩
    simpa [hj_assign] using hr
  let sp : (ci : Fin cycs.length) → { w' : List (Edge α h) // _ } :=
    fun ci => spliceBucket cycs[ci] (zJ cycs[ci] (hcycs _ (List.getElem_mem ci.isLt)) hh)
      (connectorWalk_valid cycs[ci] (hcycs _ (List.getElem_mem ci.isLt)) hh)
      (bucket ci) (hbucket_hit ci)
  let pieceWord : Fin cycs.length → List α :=
    fun ci => walkWord cycs[ci] (sp ci).1
  refine ⟨((List.finRange cycs.length).map pieceWord).flatten, ?_, ?_⟩
  · intro C hC e he
    rcases List.mem_iff_getElem.mp hC with ⟨j, hj_lt, rfl⟩
    let jFin : Fin trails.length := ⟨j, hj_lt⟩
    let ci := assign jFin
    have hj_in_idxs : jFin ∈ idxsOf ci := by
      simp [idxsOf]
      rfl
    have hC_in_bucket : trails[j] ∈ bucket ci :=
      List.mem_map.mpr ⟨jFin, hj_in_idxs, rfl⟩
    have he_in_w : e ∈ (sp ci).1 := (sp ci).2.2.2.2 trails[j] hC_in_bucket e he
    have he_piece : e.src ++ e.body <:+: pieceWord ci :=
      edge_infix_walkWord (sp ci).2.1 e he_in_w
    have hpiece_mem : pieceWord ci ∈ (List.finRange cycs.length).map pieceWord :=
      List.mem_map.mpr ⟨ci, List.mem_finRange ci, rfl⟩
    exact he_piece.trans (infix_flatten_of_mem hpiece_mem)
  · have hsum_pieces : (((List.finRange cycs.length).map pieceWord).flatten).length =
        ∑ ci : Fin cycs.length, (pieceWord ci).length := by
      rw [List.length_flatten, List.map_map, Function.comp_def, Fin.sum_univ_def]
    rw [hsum_pieces]
    have hpiece_len : ∀ ci : Fin cycs.length,
        (pieceWord ci).length =
          (2 * h - 1) + ((List.finRange trails.length).map
            (fun j => if decide (assign j = ci) then qF (trails.get j).edges else 0)).sum := by
      intro ci
      have hc_len : cycs[ci].length = h := hcycs _ (List.getElem_mem ci.isLt)
      rw [show pieceWord ci = walkWord cycs[ci] (sp ci).1 from rfl]
      rw [walkWord_length, hc_len, (sp ci).2.2.1,
        connectorWalk_bodyLen cycs[ci] hc_len hh]
      have hsub_sum : ((bucket ci).map (fun C => qF C.edges)).sum =
          ((List.finRange trails.length).map
            (fun j => if decide (assign j = ci) then qF (trails.get j).edges else 0)).sum := by
        simp [bucket, idxsOf, List.map_map, Function.comp_def, zr]
      rw [hsub_sum]
      omega
    simp_rw [hpiece_len, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, sum_finset_map_sum]
    have h_inner : (fun j : Fin trails.length =>
        ∑ ci : Fin cycs.length, if decide (assign j = ci) then qF (trails.get j).edges else 0) =
        (fun j : Fin trails.length => qF (trails.get j).edges) := by
      funext j
      simp [Finset.mem_univ]
    rw [h_inner, qk trails (fun C => qF C.edges),
      Nat.add_comm, Nat.mul_comm cycs.length]

end OMA.P_wp_superperm_M1

namespace OMA.P_wp_superperm_M2

open List OMA.P_wp_superperm_M1

/-- Indexing into `insertAt l p a`. -/
theorem qJ {α : Type*} (l : List α) {p i : ℕ} {a : α} (hp : p ≤ l.length)
    (hi : i < (qA l p a).length) :
    (qA l p a)[i] =
      if h1 : i < p then l[i]'(by omega)
      else if h2 : i = p then a
      else l[i - 1]'(by simp at hi; omega) := by
  have hi' : i < (l.take p ++ a :: l.drop p).length := by simpa [qA] using hi
  have heq : (qA l p a)[i]'hi = (l.take p ++ a :: l.drop p)[i]'hi' := rfl
  have hlen : (l.take p).length = p := List.length_take_of_le hp
  have hil : i < l.length + 1 := by rw [qD] at hi; exact hi
  rw [heq]
  by_cases h1 : i < p
  · rw [dif_pos h1, List.getElem_append_left (by omega), List.getElem_take]
  · rw [dif_neg h1, List.getElem_append_right (by omega)]
    simp only [hlen]
    by_cases h2 : i = p
    · subst h2; simp
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i - p ≠ 0)
      have hsub1 : (a :: l.drop p)[i - p]'(by simp; omega) =
          (a :: l.drop p)[k + 1]'(by simp; omega) := by simp only [hk]
      simp only [h2, ↓reduceDIte]
      rw [hsub1, List.getElem_cons_succ, List.getElem_drop]
      congr 1
      omega

theorem qL {α : Type*} (l : List α) {p i : ℕ} {a : α}
    (hp : p ≤ l.length) (hi : i < p) :
    (qA l p a)[i]'(by rw [qD]; omega) = l[i]'(by omega) := by
  rw [qJ l hp]; simp [hi]

theorem qS {α : Type*} (l : List α) {p : ℕ} {a : α}
    (hp : p ≤ l.length) :
    (qA l p a)[p]'(by rw [qD]; omega) = a := by
  rw [qJ l hp]; simp

theorem qN {α : Type*} (l : List α) {p i : ℕ} {a : α}
    (hp : p ≤ l.length) (hi1 : p < i) (hi2 : i ≤ l.length) :
    (qA l p a)[i]'(by rw [qD]; omega) = l[i - 1]'(by omega) := by
  rw [qJ l hp]
  have h1 : ¬ i < p := by omega
  have h2 : i ≠ p := by omega
  simp [h1, h2]

private theorem insertAt_rotate_match {α : Type*} (ex : List α) {m j pos_z : ℕ}
    (hex : ex.length = m) (hj : j < m) (hposz : pos_z ≤ m) (a : α) :
    let i := if pos_z = m then j else if j + pos_z < m then j + pos_z else j + pos_z - m
    let t := if pos_z = m then j + 1 else if j + pos_z < m then j else j + 1
    qA (ex.rotate j) pos_z a = (qA ex i a).rotate t := by
  intro i t
  have hi_le : i ≤ m := by dsimp only [i]; split_ifs <;> omega
  have hlen1 : (ex.rotate j).length = m := by simp [hex]
  have hlen2 : (qA ex i a).length = m + 1 := by
    rw [qD]; omega
  have hlen_rot : ((qA ex i a).rotate t).length = m + 1 := by simp [hlen2]
  have hp_r : pos_z ≤ (ex.rotate j).length := by omega
  have hi_ex : i ≤ ex.length := by omega
  refine List.ext_getElem (by rw [qD, hlen1, hlen_rot]) ?_
  intro k hk _
  have hk_m1 : k < m + 1 := by rw [qD, hlen1] at hk; exact hk
  rw [List.getElem_rotate]
  have hrot_idx : ∀ (r : ℕ) (hr : r < m + 1), (k + t) % (m + 1) = r →
      (qA ex i a)[(k + t) % (qA ex i a).length]'(by rw [hlen2]; exact Nat.mod_lt _ (by omega)) =
        (qA ex i a)[r]'(by rw [hlen2]; exact hr) := by
    intro r hr hmod
    have hmod' : (k + t) % (qA ex i a).length = r := by rw [hlen2]; exact hmod
    simp only [hmod']
  by_cases hpm : pos_z = m
  · have hi_eq : i = j := by simp [i, hpm]
    have ht_eq : t = j + 1 := by simp [t, hpm]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_m1) with hk_m | hk_eq
    · rw [qL (ex.rotate j) hp_r (by omega), List.getElem_rotate]
      by_cases hkm : k + j + 1 < m + 1
      · have hmod : (k + t) % (m + 1) = k + j + 1 := by
          rw [ht_eq]; exact Nat.mod_eq_of_lt hkm
        rw [hrot_idx (k + j + 1) (by omega) hmod,
          qN ex hi_ex (by omega : i < k + j + 1) (by omega)]
        congr 1; simp only [hex]; exact Nat.mod_eq_of_lt (by omega)
      · have hmod : (k + t) % (m + 1) = k + j - m := by
          rw [ht_eq, show k + (j + 1) = (m + 1) + (k + j - m) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hrot_idx (k + j - m) (by omega) hmod,
          qL ex hi_ex (by omega : k + j - m < i)]
        congr 1; simp only [hex]
        conv_lhs => rw [show k + j = m + (k + j - m) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hkp : k = pos_z := by omega
      have hkeq : (qA (ex.rotate j) pos_z a)[k]'hk =
          (qA (ex.rotate j) pos_z a)[pos_z]'(by rw [qD]; omega) := by
        simp only [hkp]
      rw [hkeq, qS (ex.rotate j) hp_r]
      have hmod : (k + t) % (m + 1) = i := by
        rw [hk_eq, ht_eq, hi_eq, show m + (j + 1) = (m + 1) + j by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hrot_idx i (by omega) hmod, qS ex hi_ex]
  · by_cases hsum : j + pos_z < m
    · have hi_eq : i = j + pos_z := by simp [i, hpm, hsum]
      have ht_eq : t = j := by simp [t, hpm, hsum]
      rcases lt_trichotomy k pos_z with hkp | rfl | hkp
      · rw [qL (ex.rotate j) hp_r hkp, List.getElem_rotate]
        have hmod : (k + t) % (m + 1) = k + j := by
          rw [ht_eq]; exact Nat.mod_eq_of_lt (by omega)
        rw [hrot_idx (k + j) (by omega) hmod,
          qL ex hi_ex (by omega : k + j < i)]
        congr 1; simp only [hex]; exact Nat.mod_eq_of_lt (by omega)
      · rw [qS (ex.rotate j) hp_r]
        have hmod : (k + t) % (m + 1) = i := by
          rw [ht_eq, hi_eq, Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
        rw [hrot_idx i (by omega) hmod, qS ex hi_ex]
      · rw [qN (ex.rotate j) hp_r hkp (by omega), List.getElem_rotate]
        by_cases hkm : k + j < m + 1
        · have hmod : (k + t) % (m + 1) = k + j := by
            rw [ht_eq]; exact Nat.mod_eq_of_lt hkm
          rw [hrot_idx (k + j) (by omega) hmod,
            qN ex hi_ex (by omega : i < k + j) (by omega)]
          congr 1; simp only [hex]; rw [show k - 1 + j = k + j - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
        · have hmod : (k + t) % (m + 1) = k + j - m - 1 := by
            rw [ht_eq]
            conv_lhs => rw [show k + j = (m + 1) + (k + j - m - 1) by omega, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hrot_idx (k + j - m - 1) (by omega) hmod,
            qL ex hi_ex (by omega : k + j - m - 1 < i)]
          congr 1; simp only [hex]
          conv_lhs => rw [show k - 1 + j = m + (k + j - m - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hi_eq : i = j + pos_z - m := by simp [i, hpm, hsum]
      have ht_eq : t = j + 1 := by simp [t, hpm, hsum]
      rcases lt_trichotomy k pos_z with hkp | rfl | hkp
      · rw [qL (ex.rotate j) hp_r hkp, List.getElem_rotate]
        by_cases hkm : k + (j + 1) < m + 1
        · have hmod : (k + t) % (m + 1) = k + j + 1 := by
            rw [ht_eq]; exact Nat.mod_eq_of_lt hkm
          rw [hrot_idx (k + j + 1) (by omega) hmod,
            qN ex hi_ex (by omega : i < k + j + 1) (by omega)]
          congr 1; simp only [hex]; exact Nat.mod_eq_of_lt (by omega)
        · have hmod : (k + t) % (m + 1) = k + j - m := by
            rw [ht_eq, show k + (j + 1) = (m + 1) + (k + j - m) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hrot_idx (k + j - m) (by omega) hmod,
            qL ex hi_ex (by omega : k + j - m < i)]
          congr 1; simp only [hex]
          conv_lhs => rw [show k + j = m + (k + j - m) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · rw [qS (ex.rotate j) hp_r]
        have hmod : (k + t) % (m + 1) = i := by
          rw [ht_eq, hi_eq, show k + (j + 1) = (m + 1) + (j + k - m) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hrot_idx i (by omega) hmod, qS ex hi_ex]
      · rw [qN (ex.rotate j) hp_r hkp (by omega), List.getElem_rotate]
        have hmod : (k + t) % (m + 1) = k + j - m := by
          rw [ht_eq, show k + (j + 1) = (m + 1) + (k + j - m) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hrot_idx (k + j - m) (by omega) hmod,
          qN ex hi_ex (by omega : i < k + j - m) (by omega)]
        congr 1; simp only [hex]
        rw [show k - 1 + j = m + (k + j - m - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- `insertAt` at `l.idxOf a` on `(l.erase a)` recovers `l` when `l.Nodup` and `a ∈ l`. -/
theorem insertAt_erase_idxOf {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hl : l.Nodup) {a : α} (ha : a ∈ l) :
    qA (l.erase a) (l.idxOf a) a = l := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, qA]
    · have ha_xs : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hxa
        · exact h
      have hbeq : ¬(x == a) = true := by simp [hxa]
      have hbeq2 : (x == a) = false := beq_false_of_ne hxa
      have hnodup_xs : xs.Nodup := (List.nodup_cons.mp hl).2
      have ih' := ih hnodup_xs ha_xs
      rw [List.erase_cons_tail hbeq, List.idxOf_cons, hbeq2]
      simpa [qA] using ih'

/-- Every rotation of `u ++ [s]` occurs as an infix of `u ++ s :: u`. -/
theorem rotate_append_singleton_infix {α : Type*} (u : List α) (s : α) (r : ℕ) :
    (u ++ [s]).rotate r <:+: u ++ s :: u := by
  rw [List.rotate_eq_drop_append_take_mod]
  set k := r % (u ++ [s]).length
  have hk_lt : k < u.length + 1 := by
    have hpos : 0 < (u ++ [s]).length := by simp
    simpa [k] using Nat.mod_lt r hpos
  rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk_pos
  · rw [← hk0]
    simp only [List.drop_zero, List.take_zero, List.append_nil]
    refine ⟨[], u, by simp⟩
  · have hku : k ≤ u.length := by omega
    rw [List.drop_append_of_le_length hku, List.take_append_of_le_length hku]
    refine ⟨u.take k, u.drop k, ?_⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← List.append_assoc (u.take k) (u.drop k), List.take_append_drop]

/-- Undoing a left rotation on a list of length `L > 0`. -/
theorem qp {α : Type*} (l : List α) (r : ℕ) (hl : 0 < l.length) :
    ∃ r', (l.rotate r).rotate r' = l := by
  refine ⟨l.length - r % l.length, ?_⟩
  rw [List.rotate_rotate, ← List.rotate_mod]
  have h1 : r % l.length < l.length := Nat.mod_lt r hl
  have hmod : (r + (l.length - r % l.length)) % l.length = 0 := by
    rcases eq_or_lt_of_le (Nat.zero_le (r % l.length)) with h0 | hpos
    · have hr0 : r % l.length = 0 := h0.symm
      rw [Nat.add_mod, hr0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
    · have hlt : l.length - r % l.length < l.length := by omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' h1.le, Nat.mod_self]
  rw [hmod, List.rotate_zero]

/-- Two lists have the same cyclic order if one is a rotation of the other. -/
def qx {α : Type*} (l₁ l₂ : List α) : Prop :=
  ∃ j < l₂.length, l₁ = l₂.rotate j

theorem qx.refl {α : Type*} (l : List α) (hne : l ≠ []) : qx l l :=
  ⟨0, List.length_pos_iff_ne_nil.mpr hne, by simp⟩

/-- Body of a 2-loop slice `S(x, s; L)` on `n` symbols appended after its head `x.take (n - 3)`. -/
def zE (n : ℕ) (x : List (Fin n)) (s : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | 1 => x.drop (n - 3) ++ s :: x
  | k + 2 => zE n x s (k + 1) ++ (x.getD k s :: s :: x.rotate (k + 1))

theorem qh {n : ℕ} (hn : 5 ≤ n) {x : List (Fin n)} (hx : x.length = n - 1)
    (s : Fin n) : ∀ L, 1 ≤ L → L ≤ n - 1 → (zE n x s L).length = (n + 1) * L + 1
  | 0, hL, _ => by omega
  | 1, _, _ => by
    simp [zE, hx]
    omega
  | k + 2, _, hL => by
    have ih := qh hn hx s (k + 1) (by omega) (by omega)
    rw [zE, List.length_append, ih]
    simp only [List.length_cons, List.length_rotate, hx]
    zify [show 1 ≤ n by omega]
    ring

theorem sliceWord_ends_with_rot {n : ℕ} (hn : 5 ≤ n) {x : List (Fin n)} (hx : x.length = n - 1)
    (s : Fin n) : ∀ L, 1 ≤ L → L ≤ n - 1 →
      x.rotate (L - 1) <:+ x.take (n - 3) ++ zE n x s L
  | 0, hL, _ => by omega
  | 1, _, _ => by
    rw [zE, Nat.sub_self, List.rotate_zero, ← List.append_assoc, List.take_append_drop]
    exact ⟨x ++ [s], by simp⟩
  | k + 2, _, hL => by
    rw [show k + 2 - 1 = k + 1 from rfl, zE, ← List.append_assoc]
    refine ⟨(x.take (n - 3) ++ zE n x s (k + 1)) ++ [x.getD k s, s], ?_⟩
    simp [List.append_assoc]

theorem sliceWord_covers_class {n : ℕ} (hn : 5 ≤ n) {x : List (Fin n)} (hx : x.length = n - 1)
    (s : Fin n) : ∀ L, 1 ≤ L → L ≤ n - 1 → ∀ j < L,
      x.rotate j ++ s :: x.rotate j <:+: x.take (n - 3) ++ zE n x s L
  | 0, hL, _, j, hj => by omega
  | 1, _, _, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [zE, ← List.append_assoc, List.take_append_drop, List.rotate_zero]
  | k + 2, _, hL, j, hj => by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | rfl
    · have ih := sliceWord_covers_class hn hx s (k + 1) (by omega) (by omega) j hj_lt
      rw [zE, ← List.append_assoc]
      exact ih.trans (List.prefix_append _ _).isInfix
    · have hend := sliceWord_ends_with_rot hn hx s (k + 1) (by omega) (by omega)
      rcases hend with ⟨p, hp⟩
      have hk_eq : k + 1 - 1 = k := rfl
      rw [hk_eq] at hp
      have hk_lt : k < x.length := by omega
      have hne : x.rotate k ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_rotate, hx]; omega
      have hhd : (x.rotate k).head hne = x.getD k s := by
        rw [List.head_eq_getElem_zero, List.getElem_rotate, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk_lt]
        simp [hx, Nat.mod_eq_of_lt (by omega : k < n - 1)]
      have hsplit : x.rotate k = x.getD k s :: (x.rotate k).tail := by
        conv_lhs => rw [← List.cons_head_tail hne, hhd]
      have hrot1 : x.rotate (k + 1) = (x.rotate k).tail ++ [x.getD k s] := by
        rw [← List.rotate_rotate, hsplit, List.rotate_cons_succ, List.rotate_zero, List.tail_cons]
      rw [zE, ← List.append_assoc, ← hp, List.append_assoc, hsplit]
      refine ⟨p ++ [x.getD k s], [], ?_⟩
      simp [List.append_assoc, hrot1]

theorem sliceWord_covers_rot {n : ℕ} (hn : 5 ≤ n) {x : List (Fin n)} (hx : x.length = n - 1)
    (s : Fin n) {L j : ℕ} (h1 : 1 ≤ L) (h2 : L ≤ n - 1) (hj : j < L) (r : ℕ) :
    (x.rotate j ++ [s]).rotate r <:+: x.take (n - 3) ++ zE n x s L :=
  (rotate_append_singleton_infix (x.rotate j) s r).trans
    (by simpa [List.append_assoc] using sliceWord_covers_class hn hx s L h1 h2 j hj)

/-- Slice edge in the endpoint graph on `Fin n` words of length `n - 3`. -/
def qI (n : ℕ) (hn : 5 ≤ n) (x : List (Fin n)) (hx : x.length = n - 1)
    (s : Fin n) (L : ℕ) (hL1 : 1 ≤ L) (hL2 : L ≤ n - 1) : Edge (Fin n) (n - 3) where
  src := x.take (n - 3)
  dst := (x.rotate (L - 1)).drop 2
  body := zE n x s L
  src_len := by simp [hx]; omega
  dst_len := by simp [hx]; omega
  ends_with := by
    have h1 := sliceWord_ends_with_rot hn hx s L hL1 hL2
    have h2 : (x.rotate (L - 1)).drop 2 <:+ x.rotate (L - 1) :=
      ⟨(x.rotate (L - 1)).take 2, List.take_append_drop 2 _⟩
    exact h2.trans h1

/-- A 2-loop slice selection element on `Fin m`. -/
structure SelSlice (m : ℕ) where
  x : List (Fin m)
  isShort : Bool
  hlen : x.length = m
  hnodup : x.Nodup

/-- Head of a selection slice (length `m - 2`). -/
def selHead {m : ℕ} (e : SelSlice m) : List (Fin m) :=
  e.x.take (m - 2)

/-- Tail of a selection slice (length `m - 2`). -/
def selTail {m : ℕ} (e : SelSlice m) : List (Fin m) :=
  if e.isShort then (e.x.rotate (m - 1)).take (m - 2) else (e.x.drop 1).take (m - 2)

@[simp]
theorem qf {m : ℕ} (_hm : 6 ≤ m) (e : SelSlice m) : (selHead e).length = m - 2 := by
  simp [selHead, e.hlen]

@[simp]
theorem qd {m : ℕ} (hm : 6 ≤ m) (e : SelSlice m) : (selTail e).length = m - 2 := by
  by_cases hs : e.isShort <;> simp [selTail, hs, e.hlen]
  omega

theorem zR {m : ℕ} (hm : 6 ≤ m) (e : SelSlice m) {i : ℕ} (hi : i < m - 2) :
    (selHead e)[i]'(by simp [qf hm e, hi]) = e.x[i]'(by rw [e.hlen]; omega) := by
  simp [selHead]

theorem qX {m : ℕ} (hm : 6 ≤ m) (e : SelSlice m) {i : ℕ} (hi : i < m - 2) :
    (selTail e)[i]'(by simp [qd hm e, hi]) =
      if e.isShort then
        if i = 0 then e.x[m - 1]'(by rw [e.hlen]; omega)
        else e.x[i - 1]'(by rw [e.hlen]; omega)
      else e.x[i + 1]'(by rw [e.hlen]; omega) := by
  by_cases hs : e.isShort
  · simp [selTail, hs, List.getElem_take, List.getElem_rotate, e.hlen]
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    · have hi_ne : i ≠ 0 := by omega
      simp [hi_ne]
      congr 1
      have hsum : i + (m - 1) = m + (i - 1) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · simp [selTail, hs, List.getElem_take]

/-- Nonempty closed trail of selection slices on `Fin m`. -/
structure SelTrail (m : ℕ) where
  edges : List (SelSlice m)
  nonempty : edges ≠ []
  chain : ∀ j : Fin edges.length, selTail edges[j] =
    selHead (edges[(j.val + 1) % edges.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr nonempty)))

/-- Integer step change `(if b then +1 else -1)`. -/
def qr (b : Bool) : ℤ := if b then 1 else -1

/-- Cumulative shift `t - f` over the first `j` slices of `T`. -/
def SelTrail.prefixDelta {m : ℕ} (T : SelTrail m) (j : ℕ) : ℤ :=
  ((T.edges.take j).map (fun e => qr e.isShort)).sum

/-- Total shift `t - f` around `T`. -/
def SelTrail.totalDelta {m : ℕ} (T : SelTrail m) : ℤ :=
  T.prefixDelta T.edges.length

/-- Number of short slices in `T`. -/
def SelTrail.shortCount {m : ℕ} (T : SelTrail m) : ℕ :=
  (T.edges.filter (·.isShort)).length

/-- Fast `Nat` position transition modulo `h`. -/
def stepPos (h p : ℕ) (b : Bool) : ℕ :=
  if b then (p + 1) % h else (p + h - 1) % h

theorem stepPos_lt {h : ℕ} (hh : 1 ≤ h) (p : ℕ) (b : Bool) : stepPos h p b < h := by
  by_cases hb : b <;> simp [stepPos, hb] <;> exact Nat.mod_lt _ (by omega)

/-- Fast `Nat` cumulative position modulo `m - 1` along the first `j` slices of `T`. -/
def posAt {m : ℕ} (T : SelTrail m) (c j : ℕ) : ℕ :=
  (T.edges.take j).foldl (fun p e => stepPos (m - 1) p e.isShort) (c % (m - 1))

theorem qO {m : ℕ} (hm : 6 ≤ m) (T : SelTrail m) (c j : ℕ) : posAt T c j < m - 1 := by
  rw [posAt]
  have hbase : c % (m - 1) < m - 1 := Nat.mod_lt _ (by omega)
  suffices ∀ (l : List (SelSlice m)) (p : ℕ), p < m - 1 →
      l.foldl (fun p e => stepPos (m - 1) p e.isShort) p < m - 1 from
    this (T.edges.take j) (c % (m - 1)) hbase
  intro l
  induction l with
  | nil => intro p hp; simpa using hp
  | cons x xs ih =>
    intro p hp
    simp only [List.foldl_cons]
    exact ih _ (stepPos_lt (by omega) p x.isShort)

theorem posAt_succ {m : ℕ} (T : SelTrail m) (c : ℕ) {j : ℕ} (hj : j < T.edges.length) :
    posAt T c (j + 1) = stepPos (m - 1) (posAt T c j) T.edges[j].isShort := by
  rw [posAt, posAt, List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

theorem prefixDelta_succ {m : ℕ} (T : SelTrail m) {j : ℕ} (hj : j < T.edges.length) :
    T.prefixDelta (j + 1) = T.prefixDelta j + qr T.edges[j].isShort := by
  rw [SelTrail.prefixDelta, SelTrail.prefixDelta, List.take_succ_eq_append_getElem hj,
    List.map_append, List.sum_append]
  simp

theorem ql {m : ℕ} (hm : 6 ≤ m) (T : SelTrail m) (c j : ℕ) :
    (posAt T c j : ℤ) = ((c : ℤ) + T.prefixDelta j) % ((m - 1 : ℕ) : ℤ) := by
  set h := m - 1
  have hh : (0 : ℤ) < (h : ℤ) := by omega
  induction j with
  | zero =>
    simp [posAt, SelTrail.prefixDelta, h]
  | succ j ih =>
    rcases lt_or_ge j T.edges.length with hj_lt | hj_ge
    · rw [posAt_succ T c hj_lt, prefixDelta_succ T hj_lt, ← add_assoc]
      have hp_lt : posAt T c j < h := qO hm T c j
      by_cases hs : T.edges[j].isShort
      · simp only [stepPos, qr, hs, ↓reduceIte]
        have hm1 : (((posAt T c j + 1) % h : ℕ) : ℤ) = ((posAt T c j : ℤ) + 1) % (h : ℤ) := rfl
        rw [hm1, ih, Int.emod_add_emod]
      · have hs' : T.edges[j].isShort = false := Bool.eq_false_iff.mpr hs
        simp only [stepPos, qr, hs', Bool.false_eq_true, ↓reduceIte]
        have hpos : 1 ≤ posAt T c j + h := by omega
        have hm2 : (((posAt T c j + (m - 1) - 1) % (m - 1) : ℕ) : ℤ) =
            ((posAt T c j + h - 1 : ℕ) : ℤ) % (h : ℤ) := rfl
        rw [hm2, Nat.cast_sub hpos, Nat.cast_add, Nat.cast_one, ih]
        rw [show (((c : ℤ) + T.prefixDelta j) % (h : ℤ) + (h : ℤ) - 1) =
            (((c : ℤ) + T.prefixDelta j) % (h : ℤ) + (-1)) + 1 * (h : ℤ) by ring]
        rw [Int.add_mul_emod_self_right, Int.emod_add_emod]
    · have htake : T.edges.take (j + 1) = T.edges.take j := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le hj_ge]
      simp only [posAt, SelTrail.prefixDelta, htake] at ih ⊢
      exact ih

theorem posAt_end_of_dvd {m : ℕ} (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (c : Fin (m - 1)) :
    posAt T c.val T.edges.length = c.val := by
  have h1 : (posAt T c.val T.edges.length : ℤ) = (c.val : ℤ) := by
    rw [ql hm]
    rcases hdiv with ⟨q, hq⟩
    rw [show T.prefixDelta T.edges.length = T.totalDelta from rfl, hq, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem zP {α : Type*} (k : ℕ) (E : List α) (hne : E ≠ [])
    (idx : ℕ) (hidx : idx < (List.replicate k E).flatten.length) :
    ((List.replicate k E).flatten)[idx]'hidx =
      E[idx % E.length]'(Nat.mod_lt idx (List.length_pos_iff_ne_nil.mpr hne)) := by
  induction k generalizing idx with
  | zero => simp at hidx
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hidx ⊢
    rw [List.getElem_append]
    split_ifs with hlt
    · simp [Nat.mod_eq_of_lt hlt]
    · have hsub_lt : idx - E.length < (List.replicate k E).flatten.length := by
        simp at hidx ⊢; omega
      rw [ih (idx - E.length) hsub_lt]
      congr 1
      exact (Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)).symm

/-- Repeat a closed trail `laps ≥ 1` times. -/
def qK {m : ℕ} (T : SelTrail m) (laps : ℕ) (hlaps : 1 ≤ laps) : SelTrail m where
  edges := (List.replicate laps T.edges).flatten
  nonempty := by
    have hl : (List.replicate laps T.edges).flatten.length = laps * T.edges.length := by simp
    have hpos : 0 < T.edges.length := List.length_pos_iff_ne_nil.mpr T.nonempty
    rw [← List.length_pos_iff_ne_nil, hl]
    exact Nat.mul_pos hlaps hpos
  chain := by
    intro j
    let E := (List.replicate laps T.edges).flatten
    have hj_lt : j.val < E.length := j.isLt
    have hflat : E.length = laps * T.edges.length := by simp [E]
    have hj1_lt : (j.val + 1) % E.length < E.length :=
      Nat.mod_lt _ (by rw [hflat]; exact Nat.mul_pos hlaps (List.length_pos_iff_ne_nil.mpr T.nonempty))
    change selTail (E[j.val]'hj_lt) = selHead (E[(j.val + 1) % E.length]'hj1_lt)
    rw [zP laps T.edges T.nonempty j.val hj_lt,
      zP laps T.edges T.nonempty _ hj1_lt]
    have hdiv_mod : ((j.val + 1) % E.length) % T.edges.length = (j.val + 1) % T.edges.length :=
      Nat.mod_mod_of_dvd (j.val + 1) ⟨laps, by rw [hflat]; ring⟩
    simp only [hdiv_mod]
    have hmod_mod : (j.val % T.edges.length + 1) % T.edges.length = (j.val + 1) % T.edges.length := by
      simp [Nat.add_mod]
    simp only [← hmod_mod]
    exact T.chain ⟨j.val % T.edges.length, Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr T.nonempty)⟩

theorem qn {m : ℕ} (T : SelTrail m) (laps : ℕ) (hlaps : 1 ≤ laps) :
    (qK T laps hlaps).edges.length = laps * T.edges.length := by
  simp [qK]

theorem qv {m : ℕ} (T : SelTrail m) (laps : ℕ) (hlaps : 1 ≤ laps)
    {k j : ℕ} (hk : k < laps) (hj : j < T.edges.length) :
    (qK T laps hlaps).edges[k * T.edges.length + j]'(by
      rw [qn]
      exact Nat.add_lt_of_lt_sub' (by
        have : (laps - k) ≥ 1 := by omega
        calc j < T.edges.length := hj
          _ ≤ (laps - k) * T.edges.length := Nat.le_mul_of_pos_left _ this
          _ = laps * T.edges.length - k * T.edges.length := by rw [Nat.sub_mul])) =
      T.edges[j] := by
  simp only [qK]
  rw [zP laps T.edges T.nonempty]
  congr 1
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

theorem repeatTrail_shortCount {m : ℕ} (T : SelTrail m) (laps : ℕ) (hlaps : 1 ≤ laps) :
    (qK T laps hlaps).shortCount = laps * T.shortCount := by
  simp [SelTrail.shortCount, qK, List.filter_flatten, List.map_replicate, List.length_flatten]

theorem zm {m : ℕ} (T : SelTrail m) (laps : ℕ) (hlaps : 1 ≤ laps)
    {k j : ℕ} (hk : k < laps) (hj : j ≤ T.edges.length) :
    (qK T laps hlaps).prefixDelta (k * T.edges.length + j) =
      (k : ℤ) * T.totalDelta + T.prefixDelta j := by
  have hsplit : (qK T laps hlaps).edges =
      (List.replicate k T.edges).flatten ++ (T.edges ++ (List.replicate (laps - k - 1) T.edges).flatten) := by
    simp only [qK]
    have hl : laps = k + (1 + (laps - k - 1)) := by omega
    conv_lhs => rw [hl]
    simp only [List.replicate_add, List.flatten_append, List.replicate_one, List.flatten_singleton]
  have hlen : (List.replicate k T.edges).flatten.length = k * T.edges.length := by simp
  have htake : (qK T laps hlaps).edges.take (k * T.edges.length + j) =
      (List.replicate k T.edges).flatten ++ T.edges.take j := by
    rw [hsplit, List.take_append, List.take_of_length_le (by simp)]
    rw [hlen, show k * T.edges.length + j - k * T.edges.length = j by omega]
    rw [List.take_append_of_le_length hj]
  rw [SelTrail.prefixDelta, htake, List.map_append, List.sum_append]
  have hrep_sum : ((List.replicate k T.edges).flatten.map (fun e => qr e.isShort)).sum =
      (k : ℤ) * T.totalDelta := by
    rw [List.map_flatten, List.map_replicate, List.sum_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, SelTrail.totalDelta, SelTrail.prefixDelta, List.take_length]
  rw [hrep_sum]
  rfl

theorem qb {m : ℕ} (T : SelTrail m) (laps : ℕ) (hlaps : 1 ≤ laps) :
    (qK T laps hlaps).totalDelta = (laps : ℤ) * T.totalDelta := by
  simp only [SelTrail.totalDelta, SelTrail.prefixDelta, qK, List.take_length]
  rw [List.map_flatten, List.map_replicate, List.sum_flatten, List.map_replicate,
    List.sum_replicate, nsmul_eq_mul]

/-- Embed `Fin m` into `Fin (m + 2)` skipping `0 = s` and `1 = z`. -/
def embed {m : ℕ} (a : Fin m) : Fin (m + 2) := ⟨a.val + 2, by omega⟩

theorem embed_injective {m : ℕ} : Function.Injective (embed (m := m)) := by
  intro a b h
  ext
  have := congrArg Fin.val h
  simp [embed] at this
  omega

theorem zero_ne_embed {m : ℕ} (a : Fin m) : (0 : Fin (m + 2)) ≠ embed a := by
  intro h
  have := congrArg Fin.val h
  simp [embed] at this

theorem one_ne_embed {m : ℕ} (a : Fin m) : (1 : Fin (m + 2)) ≠ embed a := by
  intro h
  have := congrArg Fin.val h
  simp [embed] at this

/-- Complete a single selection slice `(e, p)` into 1, 2, or 4 edges on `Fin (m + 2)`. -/
def qH (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    List (Edge (Fin (m + 2)) (m - 1)) :=
  let ex := e.x.map embed
  have hex : ex.length = m := by simp [ex, e.hlen]
  if e.isShort = false then
    if p.val = 0 then
      [ qI (m + 2) (by omega) (qA ex 0 1) (by simp [hex]) 0 (m + 1) (by omega) (by omega),
        qI (m + 2) (by omega) (qA ex (m - 1) 1) (by simp [hex]) 0 (m + 1) (by omega) (by omega) ]
    else
      [ qI (m + 2) (by omega) (qA ex p.val 1) (by simp [hex]) 0 (m + 1) (by omega) (by omega) ]
  else
    if p.val = m - 2 then
      [ qI (m + 2) (by omega) (qA ex (m - 2) 1) (by simp [hex]) 0 (m - 2) (by omega) (by omega),
        qI (m + 2) (by omega) (ex.rotate (m - 2) ++ [0]) (by simp [hex]) 1 (m + 1) (by omega) (by omega),
        qI (m + 2) (by omega) (ex.rotate (m - 1) ++ [0]) (by simp [hex]) 1 (m + 1) (by omega) (by omega),
        qI (m + 2) (by omega) (qA ex (m - 1) 1) (by simp [hex]) 0 (m - 2) (by omega) (by omega) ]
    else
      [ qI (m + 2) (by omega) (qA ex p.val 1) (by simp [hex]) 0 (m - 1) (by omega) (by omega) ]

theorem zD {m : ℕ} (hm : 6 ≤ m) {y : List (Fin (m + 2))} (hy : y.length = m + 1)
    (s : Fin (m + 2)) {i : ℕ} (hi : i < m - 1) :
    (qI (m + 2) (by omega) y hy s (m + 1) (by omega) (by omega)).dst[i]'(by
      rw [(qI _ _ _ _ _ _ _ _).dst_len]; exact hi) =
      y[i + 1]'(by rw [hy]; omega) := by
  simp [qI, List.getElem_drop, List.getElem_rotate, hy]
  congr 1
  rw [show 2 + i + m = (m + 1) + (i + 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem dst_mkSliceEdge_short {m : ℕ} (hm : 6 ≤ m) {y : List (Fin (m + 2))} (hy : y.length = m + 1)
    (s : Fin (m + 2)) {i : ℕ} (hi : i < m - 1) :
    (qI (m + 2) (by omega) y hy s (m - 1) (by omega) (by omega)).dst[i]'(by
      rw [(qI _ _ _ _ _ _ _ _).dst_len]; exact hi) =
      if i = 0 then y[m]'(by rw [hy]; omega) else y[i - 1]'(by rw [hy]; omega) := by
  simp [qI, List.getElem_drop, List.getElem_rotate, hy]
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · simp
    congr 1
    rw [show 2 + (m - 1 - 1) = m by omega, Nat.mod_eq_of_lt (by omega)]
  · have hi_ne : i ≠ 0 := by omega
    simp [hi_ne]
    congr 1
    rw [show 2 + i + (m - 1 - 1) = (m + 1) + (i - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]

theorem dst_mkSliceEdge_short2 {m : ℕ} (hm : 6 ≤ m) {y : List (Fin (m + 2))} (hy : y.length = m + 1)
    (s : Fin (m + 2)) {i : ℕ} (hi : i < m - 1) :
    (qI (m + 2) (by omega) y hy s (m - 2) (by omega) (by omega)).dst[i]'(by
      rw [(qI _ _ _ _ _ _ _ _).dst_len]; exact hi) =
      if i = 0 then y[m - 1]'(by rw [hy]; omega)
      else if i = 1 then y[m]'(by rw [hy]; omega)
      else y[i - 2]'(by rw [hy]; omega) := by
  simp [qI, List.getElem_drop, List.getElem_rotate, hy]
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · simp
    congr 1
    rw [show 2 + (m - 2 - 1) = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rcases eq_or_lt_of_le (by omega : 1 ≤ i) with rfl | hi_gt1
    · simp
      congr 1
      rw [show 3 + (m - 2 - 1) = m by omega, Nat.mod_eq_of_lt (by omega)]
    · have hi0 : i ≠ 0 := by omega
      have hi1 : i ≠ 1 := by omega
      simp [hi0, hi1]
      congr 1
      rw [show 2 + i + (m - 2 - 1) = (m + 1) + (i - 2) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]

theorem zq (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    qH m hm e p ≠ [] := by
  unfold qH
  by_cases hs : e.isShort = false
  · simp only [hs]; split_ifs <;> simp
  · simp only [hs]; split_ifs <;> simp

theorem completeSliceBlock_valid (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    qR (qA ((selHead e).map embed) p.val 1) (qH m hm e p) ∧
    walkEnd (qA ((selHead e).map embed) p.val 1) (qH m hm e p) =
      qA ((selTail e).map embed) (stepPos (m - 1) p.val e.isShort) 1 := by
  set ex := e.x.map embed
  have hex : ex.length = m := by simp [ex, e.hlen]
  by_cases hs : e.isShort = false
  · simp only [qH, hs, ↓reduceIte]
    by_cases hp0 : p.val = 0
    · simp only [hp0, ↓reduceIte]
      set e0 := qI (m + 2) (by omega) (qA ex 0 1) (by simp [hex]) 0 (m + 1) (by omega) (by omega)
      set e1 := qI (m + 2) (by omega) (qA ex (m - 1) 1) (by simp [hex]) 0 (m + 1) (by omega) (by omega)
      have h0src : e0.src = qA ((selHead e).map embed) 0 1 := by
        refine List.ext_getElem (by simp [e0, qI, hex, selHead, e.hlen]; omega) ?_
        intro i hi _
        rw [e0.src_len] at hi
        simp only [e0, qI, List.getElem_take, insertAt_zero]
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hip
        · rfl
        · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          simp [ex, zR hm e (i := i') (by omega)]
      have h1src : e1.src = e0.dst := by
        refine List.ext_getElem (by simp [e1.src_len, e0.dst_len]) ?_
        intro i hi _
        rw [e1.src_len] at hi
        rw [zD hm (by simp [hex]) 0 hi]
        simp only [e1, qI, List.getElem_take]
        rw [qJ ex (by simp [hex]) (by simp [hex]; omega)]
        have hip : i < m - 1 := hi
        simp [hip, insertAt_zero]
      have h1dst : e1.dst = qA ((selTail e).map embed) (stepPos (m - 1) 0 false) 1 := by
        have hstep : stepPos (m - 1) 0 false = m - 2 := by
          simp only [stepPos, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have : m - 1 - 1 = m - 2 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hstep]
        refine List.ext_getElem (by simp [e1.dst_len, qd hm e]; omega) ?_
        intro i hi _
        rw [e1.dst_len] at hi
        rw [zD hm (by simp [hex]) 0 hi]
        rw [qJ ex (by simp [hex]) (by simp [hex]; omega),
          qJ ((selTail e).map embed) (by simp [qd hm e]) (by simp [qd hm e]; omega)]
        have hs' : e.isShort ≠ true := by simp [hs]
        rcases lt_trichotomy i (m - 2) with hlt | heq | hgt
        · have h1 : i + 1 < m - 1 := by omega
          simp [hlt, h1, ex, qX hm e (i := i) hlt, hs']
        · subst heq
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos rfl]
        · omega
      refine ⟨⟨h0src, h1src, trivial⟩, ?_⟩
      simp [walkEnd, h1dst]
    · simp only [hp0, ↓reduceIte]
      set e0 := qI (m + 2) (by omega) (qA ex p.val 1) (by simp [hex]) 0 (m + 1) (by omega) (by omega)
      have hp_ge1 : 1 ≤ p.val := Nat.pos_of_ne_zero hp0
      have h0src : e0.src = qA ((selHead e).map embed) p.val 1 := by
        refine List.ext_getElem (by simp [e0.src_len, qf hm e]; omega) ?_
        intro i hi _
        rw [e0.src_len] at hi
        simp only [e0, qI, List.getElem_take]
        rw [qJ ex (by simp [hex]; omega) (by simp [hex]; omega),
          qJ ((selHead e).map embed) (by simp [qf hm e]; omega) (by simp [qf hm e]; omega)]
        split_ifs with h1 h2
        · simp [ex, zR hm e (i := i) (by omega)]
        · rfl
        · simp [ex, zR hm e (i := i - 1) (by omega)]
      have h0dst : e0.dst = qA ((selTail e).map embed) (stepPos (m - 1) p.val false) 1 := by
        have hstep : stepPos (m - 1) p.val false = p.val - 1 := by
          simp [stepPos]
          have hadd : p.val + (m - 1) - 1 = (m - 1) + (p.val - 1) := by omega
          rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hstep]
        refine List.ext_getElem (by simp [e0.dst_len, qd hm e]; omega) ?_
        intro i hi _
        rw [e0.dst_len] at hi
        rw [zD hm (by simp [hex]) 0 hi]
        rw [qJ ex (by simp [hex]; omega) (by simp [hex]; omega),
          qJ ((selTail e).map embed) (by simp [qd hm e]; omega) (by simp [qd hm e]; omega)]
        have hs' : e.isShort ≠ true := by simp [hs]
        rcases lt_trichotomy i (p.val - 1) with hlt | heq | hgt
        · simp [hlt, show i + 1 < p.val by omega, ex, qX hm e (i := i) (by omega), hs']
        · subst heq
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos rfl]
        · have h1 : ¬ i < p.val - 1 := by omega
          have h2 : i ≠ p.val - 1 := by omega
          have h3 : ¬ i + 1 < p.val := by omega
          have h4 : i + 1 ≠ p.val := by omega
          simp [h1, h2, h3, h4, ex, qX hm e (i := i - 1) (by omega), hs']
          congr 2
          omega
      refine ⟨⟨h0src, trivial⟩, ?_⟩
      simp [walkEnd, h0dst]
  · have hs_true : e.isShort = true := Bool.eq_true_of_not_eq_false hs
    simp only [qH, hs_true, Bool.true_eq_false, ↓reduceIte]
    by_cases hpm : p.val = m - 2
    · simp only [hpm, ↓reduceIte]
      set e0 := qI (m + 2) (by omega) (qA ex (m - 2) 1) (by simp [hex]) 0 (m - 2) (by omega) (by omega)
      set e1 := qI (m + 2) (by omega) (ex.rotate (m - 2) ++ [0]) (by simp [hex]) 1 (m + 1) (by omega) (by omega)
      set e2 := qI (m + 2) (by omega) (ex.rotate (m - 1) ++ [0]) (by simp [hex]) 1 (m + 1) (by omega) (by omega)
      set e3 := qI (m + 2) (by omega) (qA ex (m - 1) 1) (by simp [hex]) 0 (m - 2) (by omega) (by omega)
      have he0src : e0.src = qA ((selHead e).map embed) (m - 2) 1 := by
        refine List.ext_getElem (by simp [e0.src_len, qf hm e]; omega) ?_
        intro i hi _
        rw [e0.src_len] at hi
        simp only [e0, qI, List.getElem_take]
        rw [qJ ex (by simp [hex]) (by simp [hex]; omega),
          qJ ((selHead e).map embed) (by simp [qf hm e])]
        split_ifs with h1 <;> try omega
        · simp [ex, zR hm e (i := i) h1]
      have he1src : e1.src = e0.dst := by
        refine List.ext_getElem (by simp [e1.src_len, e0.dst_len]) ?_
        intro i hi _
        rw [e1.src_len] at hi
        rw [dst_mkSliceEdge_short2 hm (by simp [hex]) 0 hi]
        simp only [e1, qI, List.getElem_take, List.getElem_append, List.getElem_rotate, hex]
        rw [qJ ex (by simp [hex]) (by simp [hex]),
          qJ ex (by simp [hex]) (by simp [hex]),
          qJ ex (by simp [hex]) (by simp [hex]; omega)]
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hip
        · simp only [Nat.zero_add]
          have hlt : ¬ m - 1 < m - 2 := by omega
          have hne : m - 1 ≠ m - 2 := by omega
          have hmpos : 0 < m := by omega
          simp [hex, hlt, hne, show m - 1 - 1 = m - 2 by omega, hmpos]
        · rcases eq_or_lt_of_le (by omega : 1 ≤ i) with rfl | hi1
          · simp
            have hm1 : (1 + (m - 2)) % m = m - 1 := by
              rw [show 1 + (m - 2) = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            have hlt : ¬ m < m - 2 := by omega
            have hne : m ≠ m - 2 := by omega
            simp [hex, hm1, hlt, hne, show 1 < m by omega]
          · have hi0 : i ≠ 0 := by omega
            have hi1' : i ≠ 1 := by omega
            have hi2 : i - 2 < m - 2 := by omega
            have hm3 : (i + (m - 2)) % m = i - 2 := by
              have hsum : i + (m - 2) = m + (i - 2) := by omega
              rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have him : i < m := by omega
            simp [hex, hi0, hi1', hi2, hm3, him]
      have he2src : e2.src = e1.dst := by
        refine List.ext_getElem (by simp [e2.src_len, e1.dst_len]) ?_
        intro i hi _
        rw [e2.src_len] at hi
        rw [zD hm (by simp [hex]) 1 hi]
        simp only [e2, qI, List.getElem_take]
        have hl1 : i < (ex.rotate (m - 1)).length := by simp [hex]; omega
        have hl2 : i + 1 < (ex.rotate (m - 2)).length := by simp [hex]; omega
        rw [List.getElem_append_left hl1, List.getElem_append_left hl2,
          List.getElem_rotate, List.getElem_rotate]
        simp only [hex]
        congr 1
        have h1 : (i + (m - 1)) % m = (i + 1 + (m - 2)) % m := by congr 1; omega
        exact h1
      have he3src : e3.src = e2.dst := by
        refine List.ext_getElem (by simp [e3.src_len, e2.dst_len]) ?_
        intro i hi _
        rw [e3.src_len] at hi
        rw [zD hm (by simp [hex]) 1 hi]
        simp only [e3, qI, List.getElem_take]
        have hl2 : i + 1 < (ex.rotate (m - 1)).length := by simp [hex]; omega
        rw [List.getElem_append_left hl2, List.getElem_rotate]
        simp only [hex]
        rw [qJ ex (by simp [hex]) (by simp [hex]; omega)]
        have hi_lt : i < m - 1 := hi
        have hmod : (i + 1 + (m - 1)) % m = i := by
          have hsum : i + 1 + (m - 1) = m + i := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp [hi_lt, hmod]
      have he3dst : e3.dst = qA ((selTail e).map embed) (stepPos (m - 1) (m - 2) true) 1 := by
        have hstep : stepPos (m - 1) (m - 2) true = 0 := by
          simp [stepPos]
          have : m - 2 + 1 = m - 1 := by omega
          rw [this, Nat.mod_self]
        rw [hstep]
        refine List.ext_getElem (by simp [e3.dst_len, qd hm e]; omega) ?_
        intro i hi _
        rw [e3.dst_len] at hi
        rw [dst_mkSliceEdge_short2 hm (by simp [hex]) 0 hi]
        rw [qJ ((selTail e).map embed) (by simp [qd hm e])]
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hip
        · simp
          rw [qJ ex (by simp [hex]) (by simp [hex])]
          simp
        · rcases eq_or_lt_of_le (by omega : 1 ≤ i) with rfl | hi1
          · simp
            rw [qJ ex (by simp [hex]) (by simp [hex])]
            have h1 : ¬ m < m - 1 := by omega
            have h2 : m ≠ m - 1 := by omega
            simp [h1, h2, ex, qX hm e (i := 0) (by omega), hs_true]
          · have hi0 : i ≠ 0 := by omega
            have hi1' : i ≠ 1 := by omega
            have hi0' : ¬ i < 0 := by omega
            simp [hi0, hi1', hi0']
            rw [qJ ex (by simp [hex]) (by simp [hex]; omega)]
            have hlt : i - 2 < m - 1 := by omega
            have hne0 : i - 1 ≠ 0 := by omega
            simp [hlt, ex, qX hm e (i := i - 1) (by omega), hs_true, hne0]
            congr 2
      refine ⟨⟨he0src, he1src, he2src, he3src, trivial⟩, ?_⟩
      simp [walkEnd, he3dst]
    · simp only [hpm, ↓reduceIte]
      set e0 := qI (m + 2) (by omega) (qA ex p.val 1) (by simp [hex]) 0 (m - 1) (by omega) (by omega)
      have hp_lt : p.val < m - 2 := by omega
      have h0src : e0.src = qA ((selHead e).map embed) p.val 1 := by
        refine List.ext_getElem (by simp [e0.src_len, qf hm e]; omega) ?_
        intro i hi _
        rw [e0.src_len] at hi
        simp only [e0, qI, List.getElem_take]
        rw [qJ ex (by simp [hex]; omega) (by simp [hex]; omega),
          qJ ((selHead e).map embed) (by simp [qf hm e]; omega) (by simp [qf hm e]; omega)]
        split_ifs with h1 <;> try omega
        · simp [ex, zR hm e (i := i) (by omega)]
        · simp [ex, zR hm e (i := i - 1) (by omega)]
      have h0dst : e0.dst = qA ((selTail e).map embed) (stepPos (m - 1) p.val true) 1 := by
        have hstep : stepPos (m - 1) p.val true = p.val + 1 := by
          simp [stepPos, Nat.mod_eq_of_lt (by omega : p.val + 1 < m - 1)]
        rw [hstep]
        refine List.ext_getElem (by simp [e0.dst_len, qd hm e]; omega) ?_
        intro i hi _
        rw [e0.dst_len] at hi
        rw [dst_mkSliceEdge_short hm (by simp [hex]) 0 hi]
        rw [qJ ((selTail e).map embed) (by simp [qd hm e]; omega) (by simp [qd hm e]; omega)]
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hip
        · simp
          rw [qJ ex (by rw [hex]; omega) (by simp [hex])]
          have h1 : ¬ m < p.val := by omega
          have h2 : m ≠ p.val := by omega
          simp [h1, h2, ex, qX hm e (i := 0) (by omega), hs_true]
        · have hi0 : i ≠ 0 := by omega
          simp [hi0]
          rw [qJ ex (by rw [hex]; omega) (by rw [qD, hex]; omega)]
          rcases lt_trichotomy i (p.val + 1) with hlt | heq | hgt
          · have h1 : i - 1 < p.val := by omega
            have hle : i ≤ p.val := by omega
            simp only [hle, h1, ↓reduceDIte, ex, List.getElem_map,
              qX hm e (i := i) (by omega), hs_true, hi0]
            simp
          · subst heq
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos rfl]
          · have h2 : i ≠ p.val + 1 := by omega
            have h3 : ¬ i - 1 < p.val := by omega
            have h4 : i - 1 ≠ p.val := by omega
            have hne0' : i - 1 ≠ 0 := by omega
            simp [h2, h3, h4, ex, qX hm e (i := i - 1) (by omega), hs_true, hne0']
            omega
      refine ⟨⟨h0src, trivial⟩, ?_⟩
      simp [walkEnd, h0dst]

theorem completeSliceBlock_bodyLen (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    qF (qH m hm e p) =
      if e.isShort = false then
        if p.val = 0 then 2 * ((m + 3) * (m + 1) + 1) else (m + 3) * (m + 1) + 1
      else
        if p.val = m - 2 then 2 * ((m + 3) * (m - 2) + 1) + 2 * ((m + 3) * (m + 1) + 1)
        else (m + 3) * (m - 1) + 1 := by
  set ex := e.x.map embed
  have hex : ex.length = m := by simp [ex, e.hlen]
  by_cases hs : e.isShort = false
  · simp only [qH, hs, ↓reduceIte]
    by_cases hp0 : p.val = 0
    · simp only [hp0, ↓reduceIte, qF, qI, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [qh (by omega : 5 ≤ m + 2) (by simp [e.hlen]) 0 (m + 1) (by omega) (by omega),
        qh (by omega : 5 ≤ m + 2) (by simp [e.hlen]) 0 (m + 1) (by omega) (by omega)]
      ring
    · simp only [hp0, ↓reduceIte, qF, qI, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      exact qh (by omega : 5 ≤ m + 2) (by simp [e.hlen]) 0 (m + 1) (by omega) (by omega)
  · have hs' : e.isShort = true := Bool.eq_true_of_not_eq_false hs
    simp only [qH, hs', Bool.true_eq_false, ↓reduceIte]
    by_cases hpm : p.val = m - 2
    · simp only [hpm, ↓reduceIte, qF, qI, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [qh (by omega : 5 ≤ m + 2) (by simp [e.hlen]) 0 (m - 2) (by omega) (by omega),
        qh (by omega : 5 ≤ m + 2) (by simp [e.hlen]) 1 (m + 1) (by omega) (by omega),
        qh (by omega : 5 ≤ m + 2) (by simp [e.hlen]) 1 (m + 1) (by omega) (by omega),
        qh (by omega : 5 ≤ m + 2) (by simp [e.hlen]) 0 (m - 2) (by omega) (by omega)]
      ring
    · simp only [hpm, ↓reduceIte, qF, qI, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      exact qh (by omega : 5 ≤ m + 2) (by simp [e.hlen]) 0 (m - 1) (by omega) (by omega)

theorem zG (k a : ℕ) (ha : a < k) (v₁ v₂ : ℕ) :
    ((List.finRange k).map (fun p : Fin k => if p.val = a then v₁ else v₂)).sum =
      v₁ + (k - 1) * v₂ := by
  have hfin : ((List.finRange k).map (fun p : Fin k => if p.val = a then v₁ else v₂)).sum =
      ∑ p : Fin k, if p.val = a then v₁ else v₂ := by
    rw [Fin.sum_univ_def]
  rw [hfin]
  let aFin : Fin k := ⟨a, ha⟩
  have heq : (∑ p : Fin k, if p.val = a then v₁ else v₂) =
      ∑ p : Fin k, if p = aFin then v₁ else v₂ := by
    refine Finset.sum_congr rfl ?_
    intro p _
    by_cases hp : p = aFin
    · simp [hp, aFin]
    · have hpv : p.val ≠ a := fun h => hp (Fin.ext h)
      simp [hp, hpv]
  rw [heq, ← Finset.add_sum_erase Finset.univ (fun p => if p = aFin then v₁ else v₂) (Finset.mem_univ aFin)]
  simp only [↓reduceIte]
  have hrest : ∑ x ∈ Finset.univ.erase aFin, (if x = aFin then v₁ else v₂) =
      ∑ _x ∈ Finset.univ.erase aFin, v₂ := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    exact if_neg (Finset.ne_of_mem_erase hx)
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ aFin),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem zf (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) :
    ((List.finRange (m - 1)).map (fun p => qF (qH m hm e p))).sum =
      m * ((m + 3) * (m + 1) + 1) + if e.isShort then 2 else 0 := by
  simp_rw [completeSliceBlock_bodyLen]
  by_cases hs : e.isShort = false
  · simp only [hs, ↓reduceIte, Bool.false_eq_true]
    rw [zG (m - 1) 0 (by omega)]
    have hm2 : m - 1 - 1 = m - 2 := by omega
    rw [hm2]
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega]
    ring
  · have hs' : e.isShort = true := Bool.eq_true_of_not_eq_false hs
    simp only [hs', Bool.true_eq_false, ↓reduceIte]
    rw [zG (m - 1) (m - 2) (by omega)]
    have hm2 : m - 1 - 1 = m - 2 := by omega
    rw [hm2]
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega]
    ring

/-- Flatten a chain of `n` nonempty edge blocks into one walk. -/
def qY {α : Type*} {h : ℕ} (b : ℕ → List (Edge α h)) : ℕ → ℕ → List (Edge α h)
  | _, 0 => []
  | k, n + 1 => b k ++ qY b (k + 1) n

theorem flattenRange_valid {α : Type*} {h : ℕ} (b : ℕ → List (Edge α h)) (v : ℕ → List α)
    (k n : ℕ)
    (hstep : ∀ i < n, qR (v (k + i)) (b (k + i)) ∧ walkEnd (v (k + i)) (b (k + i)) = v (k + i + 1)) :
    qR (v k) (qY b k n) ∧ walkEnd (v k) (qY b k n) = v (k + n) := by
  induction n generalizing k with
  | zero => exact ⟨trivial, by simp [qY, walkEnd]⟩
  | succ n ih =>
    have h0 := hstep 0 (Nat.zero_lt_succ n)
    simp only [Nat.add_zero] at h0
    have hrest : ∀ i < n, qR (v (k + 1 + i)) (b (k + 1 + i)) ∧
        walkEnd (v (k + 1 + i)) (b (k + 1 + i)) = v (k + 1 + i + 1) := by
      intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hstep (i + 1) (by omega)
    have ihn := ih (k + 1) hrest
    rw [qY, qz, qt, h0.2]
    exact ⟨⟨h0.1, ihn.1⟩, by rw [ihn.2, Nat.add_assoc, Nat.add_comm 1 n]⟩

theorem flattenRange_ne_nil {α : Type*} {h : ℕ} (b : ℕ → List (Edge α h)) :
    ∀ k n, 1 ≤ n → b k ≠ [] → qY b k n ≠ []
  | k, n + 1, _, hne => by
    rw [qY]
    exact List.append_ne_nil_of_left_ne_nil hne _

theorem flattenRange_headSrc {α : Type*} {h : ℕ} (b : ℕ → List (Edge α h)) (v : ℕ → List α)
    (k n : ℕ) (hn : 1 ≤ n) (hbne : b k ≠ []) (hv : qR (v k) (b k)) :
    ((qY b k n).head (flattenRange_ne_nil b k n hn hbne)).src = v k := by
  cases n with
  | zero => omega
  | succ n =>
    cases hbk : b k with
    | nil => exact absurd hbk hbne
    | cons e es =>
      rw [hbk, qR] at hv
      simp [qY, hbk, hv.1]

theorem zt {α : Type*} {h : ℕ} (b : ℕ → List (Edge α h)) :
    ∀ k n, qF (qY b k n) =
      ((List.range n).map (fun i => qF (b (k + i)))).sum
  | _, 0 => by simp [qY, qF]
  | k, n + 1 => by
    rw [qY, qm, zt b (k + 1) n,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem zH {α : Type*} {h : ℕ} (b : ℕ → List (Edge α h)) :
    ∀ k n i, i < n → ∀ e ∈ b (k + i), e ∈ qY b k n
  | k, n + 1, 0, _, e, he => by
    rw [qY]
    exact List.mem_append_left _ he
  | k, n + 1, i + 1, hi, e, he => by
    rw [show k + (i + 1) = (k + 1) + i by omega] at he
    have ih := zH b (k + 1) n i (by omega) e he
    rw [qY]
    exact List.mem_append_right _ ih

theorem flattenRange_mem_src {α : Type*} {h : ℕ} (b : ℕ → List (Edge α h)) (v : ℕ → List α)
    (k n i : ℕ) (hi : i < n) (hbne : b (k + i) ≠ []) (hstep : qR (v (k + i)) (b (k + i))) :
    v (k + i) ∈ (qY b k n).map (·.src) := by
  cases hbk : b (k + i) with
  | nil => exact absurd hbk hbne
  | cons e es =>
    rw [hbk, qR] at hstep
    have he_mem : e ∈ b (k + i) := by rw [hbk]; exact List.mem_cons_self
    exact List.mem_map.mpr ⟨e, zH b k n i hi e he_mem, hstep.1⟩

/-- Anchor vertex at step `j < T.edges.length` of completed trail `c`. -/
def qM {m : ℕ} (T : SelTrail m) (c j : ℕ) (hj : j < T.edges.length) :
    List (Fin (m + 2)) :=
  qA ((selHead T.edges[j]).map embed) (posAt T c j) 1

private theorem completeTrailDiv_step {m : ℕ} (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (c : Fin (m - 1)) :
    let L := T.edges.length
    let hL : 0 < L := List.length_pos_iff_ne_nil.mpr T.nonempty
    let b : ℕ → List (Edge (Fin (m + 2)) (m - 1)) := fun j =>
      if h : j < L then qH m hm T.edges[j] ⟨posAt T c.val j, qO hm T c.val j⟩ else []
    let v : ℕ → List (Fin (m + 2)) := fun j =>
      if h : j < L then qM T c.val j h else qM T c.val 0 hL
    ∀ i < L, qR (v i) (b i) ∧ walkEnd (v i) (b i) = v (i + 1) := by
  intro L hL b v i hi
  have hbv := completeSliceBlock_valid m hm T.edges[i] ⟨posAt T c.val i, qO hm T c.val i⟩
  simp only at hbv
  simp only [b, v, hi, ↓reduceDIte, qM]
  refine ⟨hbv.1, ?_⟩
  rw [hbv.2]
  have hLpos : 0 < T.edges.length := List.length_pos_iff_ne_nil.mpr T.nonempty
  by_cases hi1 : i + 1 < L
  · simp only [hi1, ↓reduceDIte]
    congr 1
    · have hch : selTail T.edges[i] =
          selHead (T.edges[(i + 1) % T.edges.length]'(Nat.mod_lt _ hLpos)) := T.chain ⟨i, hi⟩
      have hlt_len : i + 1 < T.edges.length := hi1
      simp only [Nat.mod_eq_of_lt hlt_len] at hch
      exact congrArg (List.map embed) hch
    · exact (posAt_succ T c.val hi).symm
  · have hi_last : i + 1 = L := by omega
    have hnot : ¬ i + 1 < L := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    · have hch : selTail T.edges[i] =
          selHead (T.edges[(i + 1) % T.edges.length]'(Nat.mod_lt _ hLpos)) := T.chain ⟨i, hi⟩
      have hmod0 : (i + 1) % T.edges.length = 0 := by
        change (i + 1) % L = 0
        rw [hi_last, Nat.mod_self]
      simp only [hmod0] at hch
      exact congrArg (List.map embed) hch
    · rw [← posAt_succ T c.val hi, hi_last, posAt_end_of_dvd hm T hdiv c]
      simp [posAt, Nat.mod_eq_of_lt c.isLt]

/-- Complete a closed trail `T` whose total shift is divisible by `m - 1` at offset `c`. -/
def qQ (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (c : Fin (m - 1)) :
    ClosedTrail (Fin (m + 2)) (m - 1) :=
  let L := T.edges.length
  let hL : 0 < L := List.length_pos_iff_ne_nil.mpr T.nonempty
  let b : ℕ → List (Edge (Fin (m + 2)) (m - 1)) := fun j =>
    if h : j < L then qH m hm T.edges[j] ⟨posAt T c.val j, qO hm T c.val j⟩ else []
  let v : ℕ → List (Fin (m + 2)) := fun j =>
    if h : j < L then qM T c.val j h else qM T c.val 0 hL
  have hstep : ∀ i < L, qR (v (0 + i)) (b (0 + i)) ∧ walkEnd (v (0 + i)) (b (0 + i)) = v (0 + i + 1) := by
    intro i hi; simpa using completeTrailDiv_step hm T hdiv c i hi
  have hb0 : b 0 ≠ [] := by
    simp only [b, hL, ↓reduceDIte]
    exact zq m hm _ _
  have hres := flattenRange_valid b v 0 L hstep
  have hne : qY b 0 L ≠ [] := flattenRange_ne_nil b 0 L hL hb0
  have hhd : ((qY b 0 L).head hne).src = v 0 :=
    flattenRange_headSrc b v 0 L hL hb0 (hstep 0 hL).1
  { edges := qY b 0 L
    nonempty := hne
    valid := by rw [hhd]; exact hres.1
    closed := by
      rw [hhd, hres.2]
      have h0 : ¬ L < L := lt_irrefl L
      simp [v] }

theorem zp {m : ℕ} (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (c : Fin (m - 1)) (j : Fin T.edges.length) :
    qM T c.val j.val j.isLt ∈ (qQ m hm T hdiv c).edges.map (·.src) := by
  have hL : 0 < T.edges.length := List.length_pos_iff_ne_nil.mpr T.nonempty
  let b : ℕ → List (Edge (Fin (m + 2)) (m - 1)) := fun k =>
    if h : k < T.edges.length then qH m hm T.edges[k] ⟨posAt T c.val k, qO hm T c.val k⟩ else []
  let v : ℕ → List (Fin (m + 2)) := fun k =>
    if h : k < T.edges.length then qM T c.val k h else qM T c.val 0 hL
  have hstep := completeTrailDiv_step hm T hdiv c j.val j.isLt
  have hbne : b (0 + j.val) ≠ [] := by
    simp only [b, Nat.zero_add, j.isLt, ↓reduceDIte]
    exact zq m hm _ _
  have hv_walk : qR (v (0 + j.val)) (b (0 + j.val)) := by
    simpa [b, v, Nat.zero_add, j.isLt] using hstep.1
  have hm_src := flattenRange_mem_src b v 0 T.edges.length j.val j.isLt hbne hv_walk
  simpa [qQ, b, v, j.isLt] using hm_src

theorem zj {m : ℕ} (hm : 6 ≤ m) (T : SelTrail m) (j : ℕ) :
    Function.Bijective (fun c : Fin (m - 1) => (⟨posAt T c.val j, qO hm T c.val j⟩ : Fin (m - 1))) := by
  rw [← Finite.injective_iff_bijective]
  intro c₁ c₂ heq
  ext
  have hval : (posAt T c₁.val j : ℤ) = (posAt T c₂.val j : ℤ) := by
    exact_mod_cast congrArg Fin.val heq
  rw [ql hm, ql hm] at hval
  set h : ℤ := ((m - 1 : ℕ) : ℤ)
  have hh : 0 < h := by omega
  have hsub : ((c₁.val : ℤ) - (c₂.val : ℤ)) % h = 0 := by
    rw [show (c₁.val : ℤ) - (c₂.val : ℤ) =
        ((c₁.val : ℤ) + T.prefixDelta j) - ((c₂.val : ℤ) + T.prefixDelta j) by ring]
    rw [Int.sub_emod, hval, sub_self, Int.zero_emod]
  have hdvd : h ∣ (c₁.val : ℤ) - (c₂.val : ℤ) := Int.dvd_of_emod_eq_zero hsub
  rcases hdvd with ⟨q, hq⟩
  have hbound : -h < (c₁.val : ℤ) - (c₂.val : ℤ) ∧ (c₁.val : ℤ) - (c₂.val : ℤ) < h := by
    constructor <;> omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

theorem completeTrailDiv_bodyLen_sum {m : ℕ} (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) :
    ((List.finRange (m - 1)).map (fun c => qF (qQ m hm T hdiv c).edges)).sum =
      T.edges.length * (m * ((m + 3) * (m + 1) + 1)) + 2 * T.shortCount := by
  have hlen_c : ∀ c : Fin (m - 1),
      qF (qQ m hm T hdiv c).edges =
        ((List.finRange T.edges.length).map (fun j : Fin T.edges.length =>
          qF (qH m hm T.edges[j.val] ⟨posAt T c.val j.val, qO hm T c.val j.val⟩))).sum := by
    intro c
    simp only [qQ]
    rw [zt, ← List.map_coe_finRange_eq_range, List.map_map]
    congr 1
    exact List.map_congr_left (fun j _ => by simp [j.isLt])
  simp_rw [hlen_c]
  rw [← Fin.sum_univ_def, sum_finset_map_sum]
  have h_inner : ∀ j : Fin T.edges.length,
      (∑ c : Fin (m - 1), qF (qH m hm T.edges[j.val]
        ⟨posAt T c.val j.val, qO hm T c.val j.val⟩)) =
      m * ((m + 3) * (m + 1) + 1) + if T.edges[j.val].isShort then 2 else 0 := by
    intro j
    rw [Fintype.sum_bijective
      (fun c : Fin (m - 1) => (⟨posAt T c.val j.val, qO hm T c.val j.val⟩ : Fin (m - 1)))
      (zj hm T j.val) _
      (fun p : Fin (m - 1) => qF (qH m hm T.edges[j.val] p)) (fun _ => rfl)]
    rw [Fin.sum_univ_def]
    exact zf m hm T.edges[j.val]
  have hmap_inner : ((List.finRange T.edges.length).map (fun j : Fin T.edges.length =>
      ∑ c : Fin (m - 1), qF (qH m hm T.edges[j.val]
        ⟨posAt T c.val j.val, qO hm T c.val j.val⟩))).sum =
      ((List.finRange T.edges.length).map (fun j : Fin T.edges.length =>
        m * ((m + 3) * (m + 1) + 1) + if T.edges[j.val].isShort then 2 else 0)).sum := by
    congr 1
    exact List.map_congr_left (fun j _ => h_inner j)
  rw [hmap_inner, ← Fin.sum_univ_def, Finset.sum_add_distrib]
  have h1 : (∑ _j : Fin T.edges.length, m * ((m + 3) * (m + 1) + 1)) =
      T.edges.length * (m * ((m + 3) * (m + 1) + 1)) := by
    simp [smul_eq_mul]
  have h2 : (∑ j : Fin T.edges.length, if T.edges[j.val].isShort then 2 else 0) = 2 * T.shortCount := by
    rw [Fin.sum_univ_def]
    change ((List.finRange T.edges.length).map (fun j : Fin T.edges.length =>
      (fun e : SelSlice m => if e.isShort then 2 else 0) (T.edges.get j))).sum = 2 * T.shortCount
    rw [qk T.edges (fun e => if e.isShort then 2 else 0)]
    rw [SelTrail.shortCount, ← Nat.mul_comm _ 2, ← smul_eq_mul, ← List.sum_replicate,
      ← List.map_const', ← zr T.edges (·.isShort) (fun _ => 2)]
  rw [h1, h2]

theorem completeSliceBlock_mem_completeTrailDiv {m : ℕ} (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (j : Fin T.edges.length) (p : Fin (m - 1)) :
    ∃ c : Fin (m - 1), ∀ e ∈ qH m hm T.edges[j.val] p,
      e ∈ (qQ m hm T hdiv c).edges := by
  rcases (zj hm T j.val).2 p with ⟨c, hc⟩
  refine ⟨c, fun e he => ?_⟩
  simp only [qQ]
  refine zH _ 0 T.edges.length j.val j.isLt e ?_
  simpa [j.isLt, hc] using he

/-- Complete one `m = 6` closed trail (`totalDelta = -12`) via 5-lap repetition. -/
def qe (T : SelTrail 6) (hdelta : T.totalDelta = -12) :
    ClosedTrail (Fin 8) 5 :=
  let T5 := qK T 5 (by decide)
  have hdiv : ((6 - 1 : ℕ) : ℤ) ∣ T5.totalDelta := by
    rw [show T5 = qK T 5 (by decide) from rfl, qb, hdelta]
    exact ⟨-12, by norm_num⟩
  qQ 6 (by decide) T5 hdiv ⟨0, by decide⟩

theorem qq (T : SelTrail 6) (hdelta : T.totalDelta = -12)
    {j : ℕ} (hj : j ≤ T.edges.length) :
    Function.Bijective (fun k : Fin 5 =>
      (⟨posAt (qK T 5 (by decide)) 0 (k.val * T.edges.length + j),
        qO (by decide) _ 0 _⟩ : Fin 5)) := by
  rw [← Finite.injective_iff_bijective]
  intro k₁ k₂ heq
  ext
  have hval : (posAt (qK T 5 (by decide)) 0 (k₁.val * T.edges.length + j) : ℤ) =
      (posAt (qK T 5 (by decide)) 0 (k₂.val * T.edges.length + j) : ℤ) := by
    exact_mod_cast congrArg Fin.val heq
  rw [ql (by decide), ql (by decide)] at hval
  rw [zm T 5 (by decide) k₁.isLt hj,
    zm T 5 (by decide) k₂.isLt hj, hdelta] at hval
  simp only [CharP.cast_eq_zero, zero_add] at hval
  have hval5 : ((k₁.val : ℤ) * (-12) + T.prefixDelta j) % (5 : ℤ) =
      ((k₂.val : ℤ) * (-12) + T.prefixDelta j) % (5 : ℤ) := by simpa using hval
  have hsub : (((k₁.val : ℤ) - (k₂.val : ℤ)) * (-12)) % 5 = 0 := by
    rw [show ((k₁.val : ℤ) - (k₂.val : ℤ)) * (-12) =
        ((k₁.val : ℤ) * (-12) + T.prefixDelta j) - ((k₂.val : ℤ) * (-12) + T.prefixDelta j) by ring]
    rw [Int.sub_emod, hval5, sub_self, Int.zero_emod]
  have hdvd : (5 : ℤ) ∣ ((k₁.val : ℤ) - (k₂.val : ℤ)) * (-12) := Int.dvd_of_emod_eq_zero hsub
  rcases hdvd with ⟨q, hq⟩
  omega

theorem zh (T : SelTrail 6) (hlen : T.edges.length = 60)
    (hshort : T.shortCount = 24) (hdelta : T.totalDelta = -12) :
    qF (qe T hdelta).edges = 23088 := by
  let T5 := qK T 5 (by decide)
  have hdiv : ((6 - 1 : ℕ) : ℤ) ∣ T5.totalDelta := by
    rw [show T5 = qK T 5 (by decide) from rfl, qb, hdelta]
    exact ⟨-12, by norm_num⟩
  change qF (qQ 6 (by decide) T5 hdiv ⟨0, by decide⟩).edges = 23088
  simp only [qQ]
  rw [zt, ← List.map_coe_finRange_eq_range, List.map_map, Function.comp_def]
  rw [← Fin.sum_univ_def]
  have hlen5 : T5.edges.length = 5 * 60 := by rw [qn, hlen]
  let eCong : Fin (5 * 60) ≃ Fin T5.edges.length :=
    { toFun := fun idx => ⟨idx.val, by omega⟩
      invFun := fun idx => ⟨idx.val, by omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eCong]
  let eIdx : Fin 60 × Fin 5 ≃ Fin (5 * 60) :=
    { toFun := fun p => ⟨p.2.val * 60 + p.1.val, by omega⟩
      invFun := fun idx => (⟨idx.val % 60, by omega⟩, ⟨idx.val / 60, by omega⟩)
      left_inv := fun p => by
        ext <;> simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.isLt] <;> omega
      right_inv := fun idx => by ext; simp; omega }
  rw [← Equiv.sum_comp eIdx]
  have hcongr : (∑ p : Fin 60 × Fin 5, qF (if h : 0 + (eCong (eIdx p)).val < T5.edges.length then
      qH 6 (by decide) T5.edges[0 + (eCong (eIdx p)).val]
        ⟨posAt T5 0 (0 + (eCong (eIdx p)).val), qO (by decide) T5 0 _⟩ else [])) =
      ∑ p : Fin 60 × Fin 5, qF (qH 6 (by decide) T.edges[p.1.val]
        ⟨posAt T5 0 (p.2.val * T.edges.length + p.1.val), qO (by decide) T5 0 _⟩) := by
    refine Finset.sum_congr rfl ?_
    intro p _
    have hidx_val : (eCong (eIdx p)).val = p.2.val * 60 + p.1.val := rfl
    have hlt : (eCong (eIdx p)).val < T5.edges.length := (eCong (eIdx p)).isLt
    simp only [Nat.zero_add, dif_pos hlt]
    have hget : T5.edges[(eCong (eIdx p)).val]'hlt = T.edges[p.1.val]'(by omega) := by
      have h1 := qv T 5 (by decide) p.2.isLt (by omega : p.1.val < T.edges.length)
      simpa [hlen, hidx_val] using h1
    simp only [hidx_val] at hget
    simp only [hidx_val, hget, hlen]
  rw [hcongr, Fintype.sum_prod_type]
  have h_inner : ∀ j : Fin 60,
      (∑ k : Fin 5, qF (qH 6 (by decide) T.edges[j.val]
        ⟨posAt T5 0 (k.val * T.edges.length + j.val), qO (by decide) T5 0 _⟩)) =
      384 + if T.edges[j.val].isShort then 2 else 0 := by
    intro j
    rw [Fintype.sum_bijective
      (fun k : Fin 5 => (⟨posAt T5 0 (k.val * T.edges.length + j.val), qO (by decide) T5 0 _⟩ : Fin 5))
      (qq T hdelta (by omega : j.val ≤ T.edges.length)) _
      (fun p : Fin 5 => qF (qH 6 (by decide) T.edges[j.val] p)) (fun _ => rfl)]
    rw [Fin.sum_univ_def]
    simpa using zf 6 (by decide) T.edges[j.val]
  simp_rw [h_inner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have h2 : (∑ j : Fin 60, if T.edges[j.val].isShort then 2 else 0) = 48 := by
    let eLen : Fin T.edges.length ≃ Fin 60 :=
      { toFun := fun j => ⟨j.val, by omega⟩
        invFun := fun j => ⟨j.val, by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eLen, Fin.sum_univ_def]
    have hshort2 : ((List.finRange T.edges.length).map (fun j : Fin T.edges.length =>
        if T.edges[(eLen j).val].isShort then 2 else 0)).sum = 2 * T.shortCount := by
      change ((List.finRange T.edges.length).map (fun j : Fin T.edges.length =>
        (fun e : SelSlice 6 => if e.isShort then 2 else 0) (T.edges.get j))).sum = 2 * T.shortCount
      rw [qk T.edges (fun e => if e.isShort then 2 else 0)]
      rw [SelTrail.shortCount, ← Nat.mul_comm _ 2, ← smul_eq_mul, ← List.sum_replicate,
        ← List.map_const', ← zr T.edges (·.isShort) (fun _ => 2)]
    rw [hshort2, hshort]
  rw [h2]

theorem qs (T : SelTrail 6) (hdelta : T.totalDelta = -12)
    (j : Fin T.edges.length) (p : Fin 5) :
    ∀ e ∈ qH 6 (by decide) T.edges[j.val] p,
      e ∈ (qe T hdelta).edges := by
  intro e he
  rcases (qq T hdelta j.isLt.le).2 p with ⟨k, hk⟩
  let T5 := qK T 5 (by decide)
  have hlt : k.val * T.edges.length + j.val < T5.edges.length := by
    rw [qn]
    exact Nat.add_lt_of_lt_sub' (by
      have : 5 - k.val ≥ 1 := by omega
      calc j.val < T.edges.length := j.isLt
        _ ≤ (5 - k.val) * T.edges.length := Nat.le_mul_of_pos_left _ this
        _ = 5 * T.edges.length - k.val * T.edges.length := by rw [Nat.sub_mul])
  dsimp only [qe, qQ]
  refine zH _ 0 T5.edges.length _ hlt e ?_
  have hget : (qK T 5 (by decide)).edges[k.val * T.edges.length + j.val]'hlt = T.edges[j.val] :=
    qv T 5 (by decide) k.isLt j.isLt
  split_ifs with hcond
  · simpa [Nat.zero_add, hget, hk] using he
  · exact absurd (by simpa [Nat.zero_add] using hlt) hcond

theorem zV (T : SelTrail 6) (hdelta : T.totalDelta = -12)
    (lap : Fin 5) (j : Fin T.edges.length) :
    qA ((selHead T.edges[j.val]).map embed)
      (posAt (qK T 5 (by decide)) 0 (lap.val * T.edges.length + j.val)) 1 ∈
      (qe T hdelta).edges.map (·.src) := by
  let T5 := qK T 5 (by decide)
  have hdiv : ((6 - 1 : ℕ) : ℤ) ∣ T5.totalDelta := by
    rw [show T5 = qK T 5 (by decide) from rfl, qb, hdelta]
    exact ⟨-12, by norm_num⟩
  have hlt : lap.val * T.edges.length + j.val < T5.edges.length := by
    rw [qn]
    exact Nat.add_lt_of_lt_sub' (by
      have : 5 - lap.val ≥ 1 := by omega
      calc j.val < T.edges.length := j.isLt
        _ ≤ (5 - lap.val) * T.edges.length := Nat.le_mul_of_pos_left _ this
        _ = 5 * T.edges.length - lap.val * T.edges.length := by rw [Nat.sub_mul])
  have hm := zp (by decide : 6 ≤ 6) T5 hdiv ⟨0, by decide⟩ ⟨_, hlt⟩
  have hget : T5.edges[lap.val * T.edges.length + j.val]'hlt = T.edges[j.val] :=
    qv T 5 (by decide) lap.isLt j.isLt
  simpa [qe, qM, hget] using hm

/-- Inverse of `embed` on regular letters `≥ 2` (when `1 ≤ m`). -/
def unembed {m : ℕ} (hm : 1 ≤ m) (a : Fin (m + 2)) : Fin m :=
  ⟨a.val - 2, by have := a.isLt; omega⟩

theorem embed_unembed {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 2)} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    embed (unembed hm a) = a := by
  ext
  have hv0 : a.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hv1 : a.val ≠ 1 := fun h => h1 (Fin.ext h)
  simp [embed, unembed]
  omega

/-- Main completion coverage theorem: if every `Nodup` permutation of `Fin m` cyclically matches
some slice in `S`, and `word` contains every completed slice of every `(e, p)` with `e ∈ S`,
then `word` is a superpermutation on `Fin (m + 2)`. -/
theorem complete_covers (m : ℕ) (hm : 6 ≤ m) (word : List (Fin (m + 2)))
    (S : List (SelSlice m))
    (hcov : ∀ r : List (Fin m), r.length = m → r.Nodup → ∃ e ∈ S, qx r e.x)
    (hword : ∀ e ∈ S, ∀ p : Fin (m - 1), ∀ edge ∈ qH m hm e p,
      edge.src ++ edge.body <:+: word) :
    OMA.S_wp_superpermutation.IsSuperpermutation word := by
  intro σ
  set perm := List.ofFn σ
  have hperm_len : perm.length = m + 2 := by simp [perm]
  have hperm_nd : perm.Nodup := (List.nodup_ofFn).mpr σ.injective
  have h0_mem : (0 : Fin (m + 2)) ∈ perm := List.mem_ofFn.mpr ⟨σ.symm 0, by simp⟩
  have h1_mem : (1 : Fin (m + 2)) ∈ perm := List.mem_ofFn.mpr ⟨σ.symm 1, by simp⟩
  set idx0 := perm.idxOf 0
  have hidx0_lt : idx0 < m + 2 := by
    rw [← hperm_len]
    exact List.idxOf_lt_length_iff.mpr h0_mem
  set p0 := perm.rotate (idx0 + 1)
  have hp0_len : p0.length = m + 2 := by simp [p0, hperm_len]
  have hp0_nd : p0.Nodup := List.nodup_rotate.mpr hperm_nd
  have hp0_last : p0[m + 1]'(by rw [hp0_len]; omega) = 0 := by
    simp only [p0, List.getElem_rotate, hperm_len]
    have hmod : (m + 1 + (idx0 + 1)) % (m + 2) = idx0 := by
      have : m + 1 + (idx0 + 1) = (m + 2) + idx0 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hidx0_lt]
    simp only [hmod]
    exact List.getElem_idxOf (by rw [hperm_len]; exact hidx0_lt)
  set q := p0.take (m + 1)
  have hq_len : q.length = m + 1 := by simp [q, hp0_len]
  have hp0_eq : p0 = q ++ [0] := by
    conv_lhs => rw [← List.take_append_drop (m + 1) p0]
    congr 1
    refine List.ext_getElem (by simp [hp0_len]) ?_
    intro i hi _
    simp [hp0_len] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [List.getElem_drop] using hp0_last
  have hq_nd : q.Nodup := (List.nodup_append.mp (hp0_eq ▸ hp0_nd)).1
  have h0_nmem_q : (0 : Fin (m + 2)) ∉ q := by
    intro hmem
    have hdisj := (List.nodup_append.mp (hp0_eq ▸ hp0_nd)).2.2
    exact hdisj 0 hmem 0 List.mem_cons_self rfl
  have h1_mem_q : (1 : Fin (m + 2)) ∈ q := by
    have h1_p0 : (1 : Fin (m + 2)) ∈ p0 := List.mem_rotate.mpr h1_mem
    rw [hp0_eq, List.mem_append, List.mem_singleton] at h1_p0
    rcases h1_p0 with h | h
    · exact h
    · exact absurd (congrArg Fin.val h) (by simp)
  set pos_z := q.idxOf 1
  have hposz_lt : pos_z < m + 1 := by
    rw [← hq_len]; exact List.idxOf_lt_length_iff.mpr h1_mem_q
  set r_emb := q.erase (1 : Fin (m + 2))
  have hq_insert : qA r_emb pos_z 1 = q := insertAt_erase_idxOf hq_nd h1_mem_q
  have hr_emb_len : r_emb.length = m := by
    have hlen' := congrArg List.length hq_insert
    rw [qD, hq_len] at hlen'
    omega
  have hr_emb_nd : r_emb.Nodup := hq_nd.erase _
  have hr_emb_ne : ∀ a ∈ r_emb, a ≠ 0 ∧ a ≠ 1 := by
    intro a ha
    have ha_q : a ∈ q := List.mem_of_mem_erase ha
    have ha0 : a ≠ 0 := fun h => h0_nmem_q (h ▸ ha_q)
    have ha1 : a ≠ 1 := by
      intro h
      subst h
      have hnd := hq_insert ▸ hq_nd
      have hperm := insertAt_perm r_emb pos_z (1 : Fin (m + 2))
      rw [hperm.nodup_iff, List.nodup_cons] at hnd
      exact hnd.1 ha
    exact ⟨ha0, ha1⟩
  set r_m := r_emb.map (unembed (by omega : 1 ≤ m))
  have hr_m_len : r_m.length = m := by simp [r_m, hr_emb_len]
  have hr_m_map : r_m.map embed = r_emb := by
    simp only [r_m, List.map_map]
    conv_rhs => rw [← List.map_id' r_emb]
    exact List.map_congr_left (fun a ha =>
      embed_unembed (by omega : 1 ≤ m) (hr_emb_ne a ha).1 (hr_emb_ne a ha).2)
  have hr_m_nd : r_m.Nodup := List.Nodup.of_map embed (hr_m_map ▸ hr_emb_nd)
  rcases hcov r_m hr_m_len hr_m_nd with ⟨e, he_S, j, hj_len, hj_rot⟩
  rw [e.hlen] at hj_len
  set ex := e.x.map embed
  have hex_len : ex.length = m := by simp [ex, e.hlen]
  have hr_emb_rot : r_emb = ex.rotate j := by
    rw [← hr_m_map, hj_rot, List.map_rotate]
  set L_old := if e.isShort then m - 2 else m
  rcases le_or_gt L_old j with hj_ge | hj_lt
  · -- Case A: j ≥ L_old -> repair slice!
    have hs_true : e.isShort = true := by
      by_cases hs : e.isShort
      · exact hs
      · simp [L_old, hs] at hj_ge; omega
    have hj_ge' : m - 2 ≤ j := by simpa [L_old, hs_true] using hj_ge
    have hpm : (m - 2 : ℕ) < m - 1 := by omega
    let p_fin : Fin (m - 1) := ⟨m - 2, hpm⟩
    have hedge : qI (m + 2) (by omega) (ex.rotate j ++ [0]) (by simp [hex_len]) 1 (m + 1) (by omega) (by omega) ∈
        qH m hm e p_fin := by
      simp only [qH, hs_true, Bool.true_eq_false, ↓reduceIte, p_fin]
      rcases eq_or_lt_of_le hj_ge' with hj_eq | hj_gt
      · subst hj_eq; right; left
      · have hj_last : j = m - 1 := by omega
        subst hj_last; right; right; left
    have h_infix := hword e he_S p_fin _ hedge
    have hp0_rot : p0.rotate (pos_z + 1) = (ex.rotate j ++ [0]).rotate pos_z ++ [1] := by
      have hp0_split : p0 = (r_emb.take pos_z ++ [1]) ++ (r_emb.drop pos_z ++ [0]) := by
        rw [hp0_eq, ← hq_insert, qA]
        simp [List.append_assoc, List.cons_append]
      have hpre_len : (r_emb.take pos_z ++ [1]).length = pos_z + 1 := by
        simp [List.length_take_of_le (by omega : pos_z ≤ r_emb.length)]
      rw [hp0_split, ← hpre_len, List.rotate_append_length_eq, ← hr_emb_rot]
      have hrot_y : (r_emb ++ [0]).rotate pos_z = r_emb.drop pos_z ++ [0] ++ r_emb.take pos_z := by
        rw [List.rotate_eq_drop_append_take (by simp [hr_emb_len]; omega),
          List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      rw [hrot_y]
      simp [List.append_assoc]
    rcases qp p0 (pos_z + 1) (by omega) with ⟨r1, hr1⟩
    rcases qp perm (idx0 + 1) (by omega) with ⟨r2, hr2⟩
    have hperm_eq : perm = ((ex.rotate j ++ [0]).rotate pos_z ++ [1]).rotate (r1 + r2) := by
      rw [← List.rotate_rotate, ← hp0_rot, hr1, hr2]
    have hcov_rot := sliceWord_covers_rot (by omega : 5 ≤ m + 2)
      (x := ex.rotate j ++ [0]) (by simp [hex_len]) (1 : Fin (m + 2))
      (by omega : 1 ≤ m + 1) le_rfl (by omega : pos_z < m + 1) (r1 + r2)
    rw [← hperm_eq] at hcov_rot
    exact hcov_rot.trans h_infix
  · -- Case B: j < L_old -> inserted slice!
    set i := if pos_z = m then j else if j + pos_z < m then j + pos_z else j + pos_z - m
    set t := if pos_z = m then j + 1 else if j + pos_z < m then j else j + 1
    set L_i := if i < L_old then L_old + 1 else L_old
    have hi_lt : i < m := by
      dsimp only [i]
      split_ifs with h1 h2 <;> omega
    have ht_lt : t < L_i := by
      dsimp only [i, t, L_i]
      split_ifs with h1 h2 <;> omega
    have hLi_1 : 1 ≤ L_i := by
      dsimp only [L_i, L_old]
      split_ifs <;> omega
    have hLi_2 : L_i ≤ m + 1 := by
      dsimp only [L_i, L_old]
      split_ifs <;> omega
    set p_val := if i < m - 1 then i else if e.isShort then m - 2 else 0
    have hp_val_lt : p_val < m - 1 := by
      dsimp only [p_val]
      split_ifs <;> omega
    have hedge : qI (m + 2) (by omega) (qA ex i 1) (by simp [hex_len]) 0 L_i hLi_1 hLi_2 ∈
        qH m hm e ⟨p_val, hp_val_lt⟩ := by
      by_cases hs : e.isShort = false
      · have hLi_eq : L_i = m + 1 := by
          simp only [L_i, L_old, hs, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hlt <;> omega
        simp only [qH, hs, ↓reduceIte]
        by_cases hi_lt_m1 : i < m - 1
        · have hpv : p_val = i := if_pos hi_lt_m1
          by_cases hi0 : i = 0
          · simp [hpv, hi0, hLi_eq, ex]
          · simp [hpv, hi0, hLi_eq, ex]
        · have hi_eq : i = m - 1 := by omega
          have hpv : p_val = 0 := by simp [p_val, hi_lt_m1, hs]
          simp [hpv, hi_eq, hLi_eq, ex]
      · have hs' : e.isShort = true := Bool.eq_true_of_not_eq_false hs
        simp only [qH, hs', Bool.true_eq_false, ↓reduceIte]
        by_cases hi_lt_m2 : i < m - 2
        · have hpv : p_val = i := if_pos (by omega)
          have hne : i ≠ m - 2 := by omega
          have hLi_eq : L_i = m - 1 := by
            simp only [L_i, L_old, hs', ↓reduceIte]
            split_ifs <;> omega
          simp [hpv, hne, hLi_eq, ex]
        · have hpv_cases : i = m - 2 ∨ i = m - 1 := by omega
          rcases hpv_cases with hi_eq | hi_eq
          · have hpv : p_val = m - 2 := by simp [p_val, hi_eq, show m - 2 < m - 1 by omega]
            have hLi_eq : L_i = m - 2 := by
              simp only [L_i, L_old, hs', ↓reduceIte, hi_eq, lt_irrefl, ↓reduceIte]
            simp only [hpv, ↓reduceIte]
            suffices hmem : ∀ (i' L' : ℕ) (h1' : 1 ≤ L') (h2' : L' ≤ m + 1),
                i' = m - 2 → L' = m - 2 →
                qI (m + 2) (by omega) (qA ex i' 1) (by simp [hex_len]) 0 L' h1' h2' ∈
                  [qI (m + 2) (by omega) (qA (e.x.map embed) (m - 2) 1) (by simp [e.hlen]) 0 (m - 2) (by omega) (by omega),
                   qI (m + 2) (by omega) ((e.x.map embed).rotate (m - 2) ++ [0]) (by simp [e.hlen]) 1 (m + 1) (by omega) (by omega),
                   qI (m + 2) (by omega) ((e.x.map embed).rotate (m - 1) ++ [0]) (by simp [e.hlen]) 1 (m + 1) (by omega) (by omega),
                   qI (m + 2) (by omega) (qA (e.x.map embed) (m - 1) 1) (by simp [e.hlen]) 0 (m - 2) (by omega) (by omega)] from
              hmem i L_i hLi_1 hLi_2 hi_eq hLi_eq
            rintro _ _ h1' h2' rfl rfl
            simp [ex]
          · have hpv : p_val = m - 2 := by simp [p_val, hi_eq, hs']
            have hLi_eq : L_i = m - 2 := by
              simp only [L_i, L_old, hs', ↓reduceIte, hi_eq]
              split_ifs <;> omega
            simp only [hpv, ↓reduceIte]
            suffices hmem : ∀ (i' L' : ℕ) (h1' : 1 ≤ L') (h2' : L' ≤ m + 1),
                i' = m - 1 → L' = m - 2 →
                qI (m + 2) (by omega) (qA ex i' 1) (by simp [hex_len]) 0 L' h1' h2' ∈
                  [qI (m + 2) (by omega) (qA (e.x.map embed) (m - 2) 1) (by simp [e.hlen]) 0 (m - 2) (by omega) (by omega),
                   qI (m + 2) (by omega) ((e.x.map embed).rotate (m - 2) ++ [0]) (by simp [e.hlen]) 1 (m + 1) (by omega) (by omega),
                   qI (m + 2) (by omega) ((e.x.map embed).rotate (m - 1) ++ [0]) (by simp [e.hlen]) 1 (m + 1) (by omega) (by omega),
                   qI (m + 2) (by omega) (qA (e.x.map embed) (m - 1) 1) (by simp [e.hlen]) 0 (m - 2) (by omega) (by omega)] from
              hmem i L_i hLi_1 hLi_2 hi_eq hLi_eq
            rintro _ _ h1' h2' rfl rfl
            simp [ex]
    have hq_rot : q = (qA ex i 1).rotate t := by
      rw [← hq_insert, hr_emb_rot]
      exact insertAt_rotate_match ex hex_len hj_len (by omega) 1
    have h_infix := hword e he_S ⟨p_val, hp_val_lt⟩ _ hedge
    rcases qp perm (idx0 + 1) (by omega) with ⟨r2, hr2⟩
    have hperm_eq : perm = ((qA ex i 1).rotate t ++ [0]).rotate r2 := by
      rw [← hq_rot, ← hp0_eq]
      exact hr2.symm
    have hcov_rot := sliceWord_covers_rot (by omega : 5 ≤ m + 2)
      (x := qA ex i 1) (by simp [hex_len]) (0 : Fin (m + 2))
      hLi_1 hLi_2 ht_lt r2
    rw [← hperm_eq] at hcov_rot
    exact hcov_rot.trans h_infix

end OMA.P_wp_superperm_M2

namespace OMA.P_wp_superperm_M3

open List OMA.P_wp_superperm_M1 OMA.P_wp_superperm_M2

/-- Embedding `Fin m` into `Fin (m + 1)` via `Fin.castSucc`, inserting `Fin.last m` preserves `Nodup`. -/
theorem qG {m : ℕ} {x : List (Fin m)} (hx : x.Nodup) (p : ℕ) :
    (qA (x.map Fin.castSucc) p (Fin.last m)).Nodup := by
  rw [(insertAt_perm (x.map Fin.castSucc) p (Fin.last m)).nodup_iff, List.nodup_cons]
  refine ⟨?_, List.Nodup.map (Fin.castSucc_injective m) hx⟩
  intro hmem
  rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
  have hval := congrArg Fin.val ha
  simp at hval
  omega

/-- Taking `n + 1` elements of `insertAt l p a` when `p ≤ n` and `n ≤ l.length`. -/
theorem zL {α : Type*} (l : List α) {p n : ℕ} (hp : p ≤ n) (hn : n ≤ l.length) (a : α) :
    (qA l p a).take (n + 1) = qA (l.take n) p a := by
  have hln : (l.take n).length = n := List.length_take_of_le hn
  have hpi : p ≤ (l.take n).length := by omega
  refine List.ext_getElem (by
    rw [List.length_take_of_le (by rw [qD]; omega), qD, hln]) ?_
  intro i hi _
  rw [List.length_take_of_le (by rw [qD]; omega)] at hi
  rw [List.getElem_take]
  rcases lt_trichotomy i p with h1 | rfl | h1
  · rw [qL l (by omega) h1, qL (l.take n) hpi h1, List.getElem_take]
  · rw [qS l (by omega), qS (l.take n) hpi]
  · rw [qN l (by omega) h1 (by omega),
      qN (l.take n) hpi h1 (by rw [hln]; omega), List.getElem_take]

/-- Transport one selection slice block from alphabet `Fin m` to `Fin (m + 1)`. -/
def qB (m : ℕ) (_hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    List (SelSlice (m + 1)) :=
  let ex := e.x.map Fin.castSucc
  let z := Fin.last m
  have hex_len : ex.length = m := by simp [ex, e.hlen]
  if e.isShort = false then
    if p.val = 0 then
      [⟨qA ex 0 z, false, by rw [qD, hex_len], qG e.hnodup 0⟩,
       ⟨qA ex (m - 1) z, false, by rw [qD, hex_len], qG e.hnodup (m - 1)⟩]
    else
      [⟨qA ex p.val z, false, by rw [qD, hex_len], qG e.hnodup p.val⟩]
  else
    if p.val = m - 2 then
      [⟨qA ex (m - 2) z, true, by rw [qD, hex_len], qG e.hnodup (m - 2)⟩,
       ⟨(qA ex (m - 1) z).rotate m, true,
         by rw [List.length_rotate, qD, hex_len],
         List.nodup_rotate.mpr (qG e.hnodup (m - 1))⟩]
    else
      [⟨qA ex p.val z, true, by rw [qD, hex_len], qG e.hnodup p.val⟩]

theorem qZ (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    qB m hm e p ≠ [] := by
  unfold qB
  by_cases hs : e.isShort = false
  · simp only [hs]; split_ifs <;> simp
  · simp only [hs]; split_ifs <;> simp

theorem transportSliceBlock_length (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    (qB m hm e p).length =
      if e.isShort = false then (if p.val = 0 then 2 else 1)
      else (if p.val = m - 2 then 2 else 1) := by
  unfold qB
  by_cases hs : e.isShort = false
  · simp only [hs, ↓reduceIte]; split_ifs <;> simp
  · simp only [hs]; split_ifs <;> simp

theorem za (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    ∀ f ∈ qB m hm e p, f.isShort = e.isShort := by
  intro f hf
  unfold qB at hf
  by_cases hs : e.isShort = false
  · simp only [hs, ↓reduceIte] at hf
    by_cases hp0 : p.val = 0
    · simp only [hp0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [hs]
    · simp only [hp0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; simp [hs]
  · have hs' : e.isShort = true := Bool.eq_true_of_not_eq_false hs
    simp only [hs', Bool.true_eq_false, ↓reduceIte] at hf
    by_cases hpm : p.val = m - 2
    · simp only [hpm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [hs']
    · simp only [hpm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; simp [hs']

theorem zc (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    ((qB m hm e p).filter (·.isShort)).length =
      if e.isShort then (qB m hm e p).length else 0 := by
  by_cases hs : e.isShort
  · have hall : ∀ f ∈ qB m hm e p, (fun s => s.isShort) f = true := by
      intro f hf; dsimp only; rw [za m hm e p f hf, hs]
    rw [List.filter_eq_self.mpr hall, if_pos hs]
  · have hnone : ∀ f ∈ qB m hm e p, (fun s => s.isShort) f ≠ true := by
      intro f hf; dsimp only; rw [za m hm e p f hf]; exact hs
    rw [List.filter_eq_nil_iff.mpr hnone, List.length_nil, if_neg hs]

theorem transportSliceBlock_delta (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    ((qB m hm e p).map (fun f => qr f.isShort)).sum =
      if e.isShort = false then (if p.val = 0 then -2 else -1)
      else (if p.val = m - 2 then 2 else 1) := by
  unfold qB
  by_cases hs : e.isShort = false
  · simp only [hs, ↓reduceIte]
    split_ifs <;> simp [qr]
  · simp only [hs]
    split_ifs <;> simp [qr]

theorem zW (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    selHead ((qB m hm e p)[0]'(List.length_pos_iff_ne_nil.mpr (qZ m hm e p))) =
      qA ((selHead e).map Fin.castSucc) p.val (Fin.last m) := by
  have hp_le : p.val ≤ m - 2 := by omega
  unfold qB
  by_cases hs : e.isShort = false
  · simp only [hs, ↓reduceIte]
    by_cases hp0 : p.val = 0
    · simp only [hp0, ↓reduceIte, List.getElem_cons_zero, selHead]
      rw [show m + 1 - 2 = (m - 2) + 1 by omega,
        zL _ (Nat.zero_le _) (by rw [List.length_map, e.hlen]; omega), List.map_take]
    · simp only [hp0, ↓reduceIte, List.getElem_cons_zero, selHead]
      rw [show m + 1 - 2 = (m - 2) + 1 by omega,
        zL _ hp_le (by rw [List.length_map, e.hlen]; omega), List.map_take]
  · have hs' : e.isShort = true := Bool.eq_true_of_not_eq_false hs
    simp only [hs', Bool.true_eq_false, ↓reduceIte]
    by_cases hpm : p.val = m - 2
    · simp only [hpm, ↓reduceIte, List.getElem_cons_zero, selHead]
      rw [show m + 1 - 2 = (m - 2) + 1 by omega,
        zL _ le_rfl (by rw [List.length_map, e.hlen]; omega), List.map_take]
    · simp only [hpm, ↓reduceIte, List.getElem_cons_zero, selHead]
      rw [show m + 1 - 2 = (m - 2) + 1 by omega,
        zL _ hp_le (by rw [List.length_map, e.hlen]; omega), List.map_take]

theorem transportSliceBlock_chain (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1))
    {k : ℕ} (hk : k + 1 < (qB m hm e p).length) :
    selTail ((qB m hm e p)[k]'(by omega)) =
      selHead ((qB m hm e p)[k + 1]'hk) := by
  set ex := e.x.map Fin.castSucc
  have hex : ex.length = m := by simp [ex, e.hlen]
  by_cases hs : e.isShort = false
  · by_cases hp0 : p.val = 0
    · have hlen : (qB m hm e p).length = 2 := by
        simp [qB, hs, hp0]
      have hk0 : k = 0 := by omega
      subst hk0
      let s0 : SelSlice (m + 1) :=
        ⟨qA ex 0 (Fin.last m), false, by rw [qD, hex], qG e.hnodup 0⟩
      let s1 : SelSlice (m + 1) :=
        ⟨qA ex (m - 1) (Fin.last m), false, by rw [qD, hex], qG e.hnodup (m - 1)⟩
      have hB : qB m hm e p = [s0, s1] := by
        simp [qB, hs, hp0, ex, s0, s1]
      have hget0 : (qB m hm e p)[0]'(by omega) = s0 := by simp [hB]
      have hget1 : (qB m hm e p)[1]'hk = s1 := by simp [hB]
      rw [hget0, hget1]
      simp only [s0, s1, selTail, selHead, Bool.false_eq_true, ↓reduceIte]
      refine List.ext_getElem (by simp [List.length_take, qD, hex]; omega) ?_
      intro i hi _
      have hi1 : i < m - 1 := by rw [List.length_take] at hi; omega
      rw [List.getElem_take, List.getElem_drop, List.getElem_take]
      rw [qN ex (by rw [hex]; omega) (by omega) (by rw [hex]; omega),
        qL ex (by rw [hex]; omega) (by omega)]
      simp
    · have hlen : (qB m hm e p).length = 1 := by
        simp [qB, hs, hp0]
      omega
  · by_cases hpm : p.val = m - 2
    · have hlen : (qB m hm e p).length = 2 := by
        simp [qB, hs, hpm]
      have hk0 : k = 0 := by omega
      subst hk0
      let s0 : SelSlice (m + 1) :=
        ⟨qA ex (m - 2) (Fin.last m), true, by rw [qD, hex], qG e.hnodup (m - 2)⟩
      let s1 : SelSlice (m + 1) :=
        ⟨(qA ex (m - 1) (Fin.last m)).rotate m, true,
          by rw [List.length_rotate, qD, hex],
          List.nodup_rotate.mpr (qG e.hnodup (m - 1))⟩
      have hB : qB m hm e p = [s0, s1] := by
        simp [qB, hs, hpm, ex, s0, s1]
      have hget0 : (qB m hm e p)[0]'(by omega) = s0 := by simp [hB]
      have hget1 : (qB m hm e p)[1]'hk = s1 := by simp [hB]
      rw [hget0, hget1]
      simp only [s0, s1, selTail, selHead, ↓reduceIte]
      refine List.ext_getElem (by simp [List.length_take, List.length_rotate, qD, hex]) ?_
      intro i hi _
      have hi1 : i < m - 1 := by rw [List.length_take] at hi; omega
      rw [List.getElem_take, List.getElem_rotate, List.getElem_take, List.getElem_rotate]
      have hlen_ins2 : (qA ex (m - 2) (Fin.last m)).length = m + 1 := by rw [qD, hex]
      have hlen_ins1 : (qA ex (m - 1) (Fin.last m)).length = m + 1 := by rw [qD, hex]
      have hidx_eq : ∀ (l : List (Fin (m + 1))) {a : ℕ} (b : ℕ) (ha : a < l.length) (hb : b < l.length),
          a = b → l[a]'ha = l[b]'hb := by rintro l a b ha hb rfl; rfl
      have hrot_len : m + 1 - 1 = m := by omega
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hip
      · rw [hidx_eq (qA ex (m - 2) (Fin.last m)) m _ (by rw [hlen_ins2]; omega) (by
            rw [hlen_ins2, hrot_len, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]),
          hidx_eq (qA ex (m - 1) (Fin.last m)) m _ (by rw [hlen_ins1]; omega) (by
            rw [hlen_ins1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])]
        rw [qN ex (by rw [hex]; omega) (by omega : m - 2 < m) (by rw [hex]),
          qN ex (by rw [hex]; omega) (by omega : m - 1 < m) (by rw [hex])]
      · rcases eq_or_lt_of_le (by omega : 1 ≤ i) with rfl | hi1'
        · rw [hidx_eq (qA ex (m - 2) (Fin.last m)) 0 _ (by rw [hlen_ins2]; omega) (by
              rw [hlen_ins2, hrot_len, show 1 + m = m + 1 by omega, Nat.mod_self]),
            hidx_eq (qA ex (m - 1) (Fin.last m)) 0 _ (by rw [hlen_ins1]; omega) (by
              rw [hlen_ins1, show 1 + m = m + 1 by omega, Nat.mod_self])]
          rw [qL ex (by rw [hex]; omega) (by omega : 0 < m - 2),
            qL ex (by rw [hex]; omega) (by omega : 0 < m - 1)]
        · have hi_lt_m2 : i - 1 < m - 2 := by omega
          have hmod1 : (i + m) % (m + 1) = i - 1 := by
            rw [show i + m = (m + 1) + (i - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hidx_eq (qA ex (m - 2) (Fin.last m)) (i - 1) _ (by rw [hlen_ins2]; omega) (by rw [hlen_ins2, hrot_len]; exact hmod1),
            hidx_eq (qA ex (m - 1) (Fin.last m)) (i - 1) _ (by rw [hlen_ins1]; omega) (by rw [hlen_ins1]; exact hmod1)]
          rw [qL ex (by rw [hex]; omega) hi_lt_m2,
            qL ex (by rw [hex]; omega) (by omega : i - 1 < m - 1)]
    · have hlen : (qB m hm e p).length = 1 := by
        simp [qB, hs, hpm]
      omega

theorem transportSliceBlock_last (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) (p : Fin (m - 1)) :
    let B := qB m hm e p
    selTail (B[B.length - 1]'(Nat.sub_lt (List.length_pos_iff_ne_nil.mpr (qZ m hm e p)) zero_lt_one)) =
      qA ((selTail e).map Fin.castSucc) (stepPos (m - 1) p.val e.isShort) (Fin.last m) := by
  intro B
  set ex := e.x.map Fin.castSucc
  have hex : ex.length = m := by simp [ex, e.hlen]
  have hst : (selTail e).length = m - 2 := qd hm e
  have hposB : 0 < B.length := List.length_pos_iff_ne_nil.mpr (qZ m hm e p)
  by_cases hs : e.isShort = false
  · by_cases hp0 : p.val = 0
    · let s1 : SelSlice (m + 1) :=
        ⟨qA ex (m - 1) (Fin.last m), false, by rw [qD, hex], qG e.hnodup (m - 1)⟩
      have hB : B = [⟨qA ex 0 (Fin.last m), false, by rw [qD, hex], qG e.hnodup 0⟩, s1] := by
        simp [B, qB, hs, hp0, ex, s1]
      have hlast : B[B.length - 1]'(Nat.sub_lt hposB zero_lt_one) = s1 := by simp [hB]
      have hs1_tail : selTail s1 = (s1.x.drop 1).take (m + 1 - 2) := by simp [selTail, s1]
      rw [hlast, hs1_tail]
      have hstep : stepPos (m - 1) 0 false = m - 2 := by
        simp only [stepPos, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [show m - 1 - 1 = m - 2 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hp0, hs, hstep]
      refine List.ext_getElem (by rw [length_take, length_drop, qD, hex, qD, List.length_map, hst]; omega) ?_
      intro i hi _
      have hi1 : i < m - 1 := by rw [length_take] at hi; omega
      simp only [s1, List.getElem_take, List.getElem_drop]
      rw [qJ ex (by rw [hex]; omega) (by rw [qD, hex]; omega),
        qJ ((selTail e).map Fin.castSucc) (by simp [hst]) (by simp [hst]; omega)]
      simp only [Nat.add_comm 1 i]
      rcases lt_trichotomy i (m - 2) with hlt | rfl | hgt
      · have h1 : i + 1 < m - 1 := by omega
        simp only [hlt, h1, ↓reduceDIte, List.getElem_map, qX hm e (i := i) hlt, hs, Bool.false_eq_true, ↓reduceIte, ex]
      · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos rfl]
      · omega
    · let s1 : SelSlice (m + 1) :=
        ⟨qA ex p.val (Fin.last m), false, by rw [qD, hex], qG e.hnodup p.val⟩
      have hB : B = [s1] := by simp [B, qB, hs, hp0, ex, s1]
      have hlast : B[B.length - 1]'(Nat.sub_lt hposB zero_lt_one) = s1 := by simp [hB]
      have hs1_tail : selTail s1 = (s1.x.drop 1).take (m + 1 - 2) := by simp [selTail, s1]
      rw [hlast, hs1_tail]
      have hstep : stepPos (m - 1) p.val false = p.val - 1 := by
        simp only [stepPos, Bool.false_eq_true, ↓reduceIte]
        rw [show p.val + (m - 1) - 1 = (m - 1) + (p.val - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hs, hstep]
      refine List.ext_getElem (by rw [length_take, length_drop, qD, hex, qD, List.length_map, hst]; omega) ?_
      intro i hi _
      have hi1 : i < m - 1 := by rw [length_take] at hi; omega
      simp only [s1, List.getElem_take, List.getElem_drop]
      rw [qJ ex (by rw [hex]; omega) (by rw [qD, hex]; omega),
        qJ ((selTail e).map Fin.castSucc) (by simp [hst]; omega) (by simp [hst]; omega)]
      simp only [Nat.add_comm 1 i]
      rcases lt_trichotomy i (p.val - 1) with hlt | rfl | hgt
      · have h1 : i + 1 < p.val := by omega
        simp only [hlt, h1, ↓reduceDIte, List.getElem_map, qX hm e (i := i) (by omega), hs, Bool.false_eq_true, ↓reduceIte, ex]
      · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos rfl]
      · have h1 : ¬ i < p.val - 1 := by omega
        have h2 : i ≠ p.val - 1 := by omega
        have h3 : ¬ i + 1 < p.val := by omega
        have h4 : i + 1 ≠ p.val := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte, List.getElem_map, qX hm e (i := i - 1) (by omega), hs, Bool.false_eq_true, ↓reduceIte, ex]
        congr 2; omega
  · have hs' : e.isShort = true := Bool.eq_true_of_not_eq_false hs
    by_cases hpm : p.val = m - 2
    · let s1 : SelSlice (m + 1) :=
        ⟨(qA ex (m - 1) (Fin.last m)).rotate m, true,
          by rw [List.length_rotate, qD, hex],
          List.nodup_rotate.mpr (qG e.hnodup (m - 1))⟩
      have hB : B = [⟨qA ex (m - 2) (Fin.last m), true, by rw [qD, hex], qG e.hnodup (m - 2)⟩, s1] := by
        simp [B, qB, hs, hpm, ex, s1]
      have hlast : B[B.length - 1]'(Nat.sub_lt hposB zero_lt_one) = s1 := by simp [hB]
      have hs1_tail : selTail s1 = (s1.x.rotate (m + 1 - 1)).take (m + 1 - 2) := by simp [selTail, s1]
      rw [hlast, hs1_tail]
      have hstep : stepPos (m - 1) (m - 2) true = 0 := by
        simp only [stepPos, ↓reduceIte]
        rw [show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
      rw [hpm, hs', hstep, insertAt_zero]
      refine List.ext_getElem (by rw [length_take, length_rotate, length_rotate, qD, hex, List.length_cons, List.length_map, hst]; omega) ?_
      intro i hi _
      have hi1 : i < m - 1 := by rw [length_take] at hi; omega
      simp only [s1, List.getElem_take, List.getElem_rotate]
      have hlen_rot : ((qA ex (m - 1) (Fin.last m)).rotate m).length = m + 1 := by
        rw [List.length_rotate, qD, hex]
      have hlen_ins : (qA ex (m - 1) (Fin.last m)).length = m + 1 := by rw [qD, hex]
      have hidx_eq : ∀ {l : List (Fin (m + 1))} {a : ℕ} (b : ℕ) (ha : a < l.length) (hb : b < l.length),
          a = b → l[a]'ha = l[b]'hb := by rintro l a b ha hb rfl; rfl
      have hm_sub : m + 1 - 1 = m := by omega
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hip
      · simp only [List.getElem_cons_zero]
        have hmod0 : ((0 + m) % (m + 1) + m) % (m + 1) = m - 1 := by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m < m + 1),
            show m + m = (m + 1) + (m - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hidx_eq (m - 1) _ (by rw [hlen_ins]; omega) (by rw [hlen_rot, hlen_ins, hm_sub]; exact hmod0)]
        rw [qS ex (by rw [hex]; omega)]
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        simp only [List.getElem_cons_succ, List.getElem_map, qX hm e (i := i') (by omega), hs']
        rcases eq_or_lt_of_le (Nat.zero_le i') with rfl | hi'
        · have hmod0' : ((Nat.succ 0 + m) % (m + 1) + m) % (m + 1) = m := by
            rw [show Nat.succ 0 + m = m + 1 by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hidx_eq m _ (by rw [hlen_ins]; omega) (by rw [hlen_rot, hlen_ins, hm_sub]; exact hmod0')]
          rw [qN ex (by rw [hex]; omega) (by omega : m - 1 < m) (by rw [hex])]
          simp [ex]
        · have hi'_ne : i' ≠ 0 := by omega
          simp only [hi'_ne, ↓reduceIte]
          have hmod1 : (i'.succ + m) % (m + 1) = i' := by
            rw [show i'.succ + m = (m + 1) + i' by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hmod : ((i'.succ + m) % (m + 1) + m) % (m + 1) = i' - 1 := by
            rw [hmod1, show i' + m = (m + 1) + (i' - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hidx_eq (i' - 1) _ (by rw [hlen_ins]; omega) (by rw [hlen_rot, hlen_ins, hm_sub]; exact hmod)]
          rw [qL ex (by rw [hex]; omega) (by omega : i' - 1 < m - 1)]
          simp [ex]
    · let s1 : SelSlice (m + 1) :=
        ⟨qA ex p.val (Fin.last m), true, by rw [qD, hex], qG e.hnodup p.val⟩
      have hB : B = [s1] := by simp [B, qB, hs, hpm, ex, s1]
      have hlast : B[B.length - 1]'(Nat.sub_lt hposB zero_lt_one) = s1 := by simp [hB]
      have hs1_tail : selTail s1 = (s1.x.rotate (m + 1 - 1)).take (m + 1 - 2) := by simp [selTail, s1]
      rw [hlast, hs1_tail]
      have hstep : stepPos (m - 1) p.val true = p.val + 1 := by
        simp only [stepPos, ↓reduceIte]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hs', hstep]
      refine List.ext_getElem (by rw [length_take, length_rotate, qD, hex, qD, List.length_map, hst]; omega) ?_
      intro i hi _
      have hi1 : i < m - 1 := by rw [length_take] at hi; omega
      simp only [s1, List.getElem_take, List.getElem_rotate]
      have hlen_ins : (qA ex p.val (Fin.last m)).length = m + 1 := by rw [qD, hex]
      have hidx_eq : ∀ {l : List (Fin (m + 1))} {a : ℕ} (b : ℕ) (ha : a < l.length) (hb : b < l.length),
          a = b → l[a]'ha = l[b]'hb := by rintro l a b ha hb rfl; rfl
      rw [qJ ((selTail e).map Fin.castSucc) (by simp [hst]; omega) (by simp [hst]; omega)]
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hip
      · have hmod0 : (0 + (m + 1 - 1)) % (m + 1) = m := by
          rw [Nat.zero_add, show m + 1 - 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hidx_eq m _ (by rw [hlen_ins]; omega) (by rw [hlen_ins]; exact hmod0)]
        rw [qN ex (by rw [hex]; omega) (by omega : p.val < m) (by rw [hex])]
        have hp0' : 0 < p.val + 1 := by omega
        simp only [hp0', ↓reduceDIte, List.getElem_map, qX hm e (i := 0) (by omega), hs', ↓reduceIte]
        simp [ex]
      · rcases lt_trichotomy i (p.val + 1) with hlt | rfl | hgt
        · have hmod : (i + (m + 1 - 1)) % (m + 1) = i - 1 := by
            rw [show i + (m + 1 - 1) = (m + 1) + (i - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hidx_eq (i - 1) _ (by rw [hlen_ins]; omega) (by rw [hlen_ins]; exact hmod)]
          rw [qL ex (by rw [hex]; omega) (by omega : i - 1 < p.val)]
          have hi0 : i ≠ 0 := by omega
          simp [hlt, List.getElem_map, qX hm e (i := i) (by omega), hs', hi0, ex]
        · have hmod : (p.val + 1 + (m + 1 - 1)) % (m + 1) = p.val := by
            rw [show p.val + 1 + (m + 1 - 1) = (m + 1) + p.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hidx_eq p.val _ (by rw [hlen_ins]; omega) (by rw [hlen_ins]; exact hmod)]
          rw [qS ex (by rw [hex]; omega)]
          simp
        · have hmod : (i + (m + 1 - 1)) % (m + 1) = i - 1 := by
            rw [show i + (m + 1 - 1) = (m + 1) + (i - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hidx_eq (i - 1) _ (by rw [hlen_ins]; omega) (by rw [hlen_ins]; exact hmod)]
          rw [qN ex (by rw [hex]; omega) (by omega : p.val < i - 1) (by rw [hex]; omega)]
          have h1 : ¬ i < p.val + 1 := by omega
          have h2 : i ≠ p.val + 1 := by omega
          have hi1_ne : i - 1 ≠ 0 := by omega
          simp [h1, h2, List.getElem_map, qX hm e (i := i - 1) (by omega), hs', hi1_ne, ex]

theorem insertAt_zero_rotate_eq {α : Type*} (ex : List α) {m j : ℕ}
    (hex : ex.length = m) (hj : j < m) (a : α) :
    a :: ex.rotate j = (qA ex j a).rotate j := by
  have h0 : qA (ex.rotate j) 0 a = a :: ex.rotate j := by simp [qA]
  rw [← h0]
  have hle : j ≤ ex.length := by omega
  have hlt1 : j < m + 1 := by omega
  refine List.ext_getElem (by
    rw [List.length_rotate, qD, List.length_rotate, qD, hex]) ?_
  intro k hk _
  have hk_m1 : k < m + 1 := by rw [qD, List.length_rotate, hex] at hk; exact hk
  rw [List.getElem_rotate]
  have hlen2 : (qA ex j a).length = m + 1 := by rw [qD, hex]
  have hrot_idx : ∀ (r : ℕ) (hr : r < m + 1), (k + j) % (m + 1) = r →
      (qA ex j a)[(k + j) % (qA ex j a).length]'(by rw [hlen2]; exact Nat.mod_lt _ (by omega)) =
        (qA ex j a)[r]'(by rw [hlen2]; exact hr) := by
    intro r hr hmod
    have hmod' : (k + j) % (qA ex j a).length = r := by rw [hlen2]; exact hmod
    simp only [hmod']
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · rw [qS (ex.rotate j) (Nat.zero_le _)]
    have hmod : (0 + j) % (m + 1) = j := by rw [Nat.zero_add, Nat.mod_eq_of_lt hlt1]
    rw [hrot_idx j hlt1 hmod, qS ex hle]
  · rw [qN (ex.rotate j) (Nat.zero_le _) hk0 (by rw [List.length_rotate, hex]; omega),
      List.getElem_rotate]
    by_cases hkm : k + j < m + 1
    · have hmod : (k + j) % (m + 1) = k + j := Nat.mod_eq_of_lt hkm
      rw [hrot_idx (k + j) hkm hmod, qN ex hle (by omega : j < k + j) (by rw [hex]; omega)]
      congr 1; simp only [hex]; rw [show k - 1 + j = k + j - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · have hmod : (k + j) % (m + 1) = k + j - m - 1 := by
        conv_lhs => rw [show k + j = (m + 1) + (k + j - m - 1) by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hrot_idx (k + j - m - 1) (by omega) hmod,
        qL ex hle (by omega : k + j - m - 1 < j)]
      congr 1; simp only [hex]
      conv_lhs => rw [show k - 1 + j = m + (k + j - m - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Cyclic coverage of all `Nodup` permutations of `Fin (m + 1)` by transported blocks. -/
theorem transport_covers_cyclic (m : ℕ) (hm : 6 ≤ m) (S : List (SelSlice m))
    (hcov : ∀ r : List (Fin m), r.length = m → r.Nodup → ∃ e ∈ S, qx r e.x) :
    ∀ r' : List (Fin (m + 1)), r'.length = m + 1 → r'.Nodup →
      ∃ e ∈ S, ∃ p : Fin (m - 1), ∃ f ∈ qB m hm e p, qx r' f.x := by
  intro r' hr_len hr_nd
  set z := Fin.last m
  have hz_mem : z ∈ r' := by
    by_contra hz
    let g : Fin (m + 1) → Fin m := fun a => if h : a.val < m then ⟨a.val, h⟩ else ⟨0, by omega⟩
    have hinj : ∀ a ∈ r', ∀ b ∈ r', g a = g b → a = b := by
      intro a ha b hb hab
      have ha_lt : a.val < m := by
        have := a.isLt
        have hne : a ≠ z := fun h => hz (h ▸ ha)
        have hv : a.val ≠ m := fun h => hne (Fin.ext h)
        omega
      have hb_lt : b.val < m := by
        have := b.isLt
        have hne : b ≠ z := fun h => hz (h ▸ hb)
        have hv : b.val ≠ m := fun h => hne (Fin.ext h)
        omega
      simp only [g, ha_lt, hb_lt, ↓reduceDIte] at hab
      exact Fin.ext (@congrArg (Fin m) ℕ _ _ Fin.val hab)
    have hnd_map : (r'.map g).Nodup := hr_nd.map_on hinj
    have hcard : (r'.map g).toFinset.card = m + 1 := by
      rw [List.toFinset_card_of_nodup hnd_map, List.length_map, hr_len]
    have hle : (r'.map g).toFinset.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    rw [Fintype.card_fin] at hle
    omega
  set idx := r'.idxOf z
  have hidx_lt : idx < m + 1 := by rw [← hr_len]; exact List.idxOf_lt_length_iff.mpr hz_mem
  set r0 := r'.rotate idx
  have hr0_len : r0.length = m + 1 := by simp [r0, hr_len]
  have hr0_nd : r0.Nodup := List.nodup_rotate.mpr hr_nd
  have hr0_hd : r0[0]'(by omega) = z := by
    simp only [r0, List.getElem_rotate, hr_len, Nat.zero_add, Nat.mod_eq_of_lt hidx_lt]
    exact List.getElem_idxOf (by rw [hr_len]; exact hidx_lt)
  cases hr0_eq : r0 with
  | nil => simp [hr0_eq] at hr0_len
  | cons hd t =>
    have hhd : hd = z := by simpa [hr0_eq] using hr0_hd
    subst hhd
    have ht_len : t.length = m := by simp [hr0_eq] at hr0_len; exact hr0_len
    have ht_nd : t.Nodup := (List.nodup_cons.mp (hr0_eq ▸ hr0_nd)).2
    have hz_nmem_t : z ∉ t := (List.nodup_cons.mp (hr0_eq ▸ hr0_nd)).1
    have ht_lt : ∀ a ∈ t, a.val < m := by
      intro a ha
      have hne : a ≠ z := fun h => hz_nmem_t (h ▸ ha)
      have hv : a.val ≠ m := fun h => hne (Fin.ext h)
      have := a.isLt; omega
    let f_un : Fin (m + 1) → Fin m := fun a => if h : a.val < m then ⟨a.val, h⟩ else ⟨0, by omega⟩
    set r_m := t.map f_un
    have hr_m_len : r_m.length = m := by simp [r_m, ht_len]
    have hr_m_map : r_m.map Fin.castSucc = t := by
      simp only [r_m, List.map_map]
      conv_rhs => rw [← List.map_id' t]
      exact List.map_congr_left (fun a ha => by
        have halt := ht_lt a ha
        ext; simp [f_un, halt])
    have hr_m_nd : r_m.Nodup := List.Nodup.of_map Fin.castSucc (hr_m_map ▸ ht_nd)
    rcases hcov r_m hr_m_len hr_m_nd with ⟨e, he_S, j, hj, hj_rot⟩
    rw [e.hlen] at hj
    set ex := e.x.map Fin.castSucc
    have hex : ex.length = m := by simp [ex, e.hlen]
    have ht_eq : t = ex.rotate j := by rw [← hr_m_map, hj_rot, List.map_rotate]
    have hr0_rot : r0 = (qA ex j z).rotate j := by
      rw [hr0_eq, ht_eq]
      exact insertAt_zero_rotate_eq ex hex hj z
    rcases qp r' idx (by omega) with ⟨r_back, hr_back⟩
    have hr'_from : ∀ k : ℕ, r0 = (qA ex j z).rotate k →
        ∀ (f : SelSlice (m + 1)) (k0 : ℕ), f.x = (qA ex j z).rotate k0 →
          ∃ r_back2, r' = f.x.rotate r_back2 := by
      intro k hk f k0 hf0
      rcases qp (qA ex j z) k0 (by rw [qD, hex]; omega) with ⟨rc, hrc⟩
      refine ⟨rc + k + r_back, ?_⟩
      rw [← hr_back]
      change r0.rotate r_back = _
      rw [hk]
      conv_lhs => rw [← hrc]
      simp only [List.rotate_rotate]
      rw [hf0, List.rotate_rotate]
      congr 1; omega
    have finish_mem : ∀ (p : Fin (m - 1)) (f : SelSlice (m + 1)) (k0 : ℕ),
        f ∈ qB m hm e p → f.x = (qA ex j z).rotate k0 →
        ∃ e' ∈ S, ∃ p' : Fin (m - 1), ∃ f' ∈ qB m hm e' p', qx r' f'.x := by
      intro p f k0 hf hfx
      rcases hr'_from j hr0_rot f k0 hfx with ⟨rb, hrb⟩
      refine ⟨e, he_S, p, f, hf, rb % f.x.length, Nat.mod_lt _ (by rw [f.hlen]; omega), ?_⟩
      rw [hrb, List.rotate_mod]
    rcases lt_or_eq_of_le (by omega : j ≤ m - 1) with hj_lt | hj_eq
    · refine finish_mem ⟨j, hj_lt⟩
        ⟨qA ex j z, e.isShort, by rw [qD, hex], qG e.hnodup j⟩ 0 ?_ (by simp)
      unfold qB
      by_cases hs : e.isShort = false
      · simp only [hs, ↓reduceIte]
        by_cases hj0 : j = 0 <;> simp [hj0, ex, z]
      · have hs' : e.isShort = true := Bool.eq_true_of_not_eq_false hs
        simp only [hs', Bool.true_eq_false, ↓reduceIte]
        by_cases hj_m2 : j = m - 2 <;> simp [hj_m2, ex, z]
    · by_cases hs : e.isShort = false
      · have hj_val : j = m - 1 := by omega
        subst hj_val
        refine finish_mem ⟨0, by omega⟩
          ⟨qA ex (m - 1) z, false, by rw [qD, hex], qG e.hnodup (m - 1)⟩ 0 ?_ (by simp)
        unfold qB
        simp [hs, ex, z]
      · have hj_val : j = m - 1 := by omega
        subst hj_val
        refine finish_mem ⟨m - 2, by omega⟩
          ⟨(qA ex (m - 1) z).rotate m, true,
            by rw [List.length_rotate, qD, hex],
            List.nodup_rotate.mpr (qG e.hnodup (m - 1))⟩ m ?_ rfl
        unfold qB
        simp [hs, ex, z]

/-- Fast linear-time recursive transport of a slice list from `Fin m` to `Fin (m + 1)`. -/
def qC (m : ℕ) (hm : 6 ≤ m) : List (SelSlice m) → ℕ → List (SelSlice (m + 1))
  | [], _ => []
  | e :: es, p =>
      let p' : Fin (m - 1) := ⟨p % (m - 1), Nat.mod_lt _ (by omega)⟩
      qB m hm e p' ++
        qC m hm es (stepPos (m - 1) p'.val e.isShort)

theorem transportEdgesAux_mod (m : ℕ) (hm : 6 ≤ m) (es : List (SelSlice m)) (p : ℕ) :
    qC m hm es (p % (m - 1)) = qC m hm es p := by
  cases es with
  | nil => rfl
  | cons e es => simp only [qC, Nat.mod_mod]

theorem qc (m : ℕ) (hm : 6 ≤ m) (es₁ es₂ : List (SelSlice m)) (p : ℕ) :
    qC m hm (es₁ ++ es₂) p =
      qC m hm es₁ p ++
        qC m hm es₂ (es₁.foldl (fun q e => stepPos (m - 1) q e.isShort) (p % (m - 1))) := by
  induction es₁ generalizing p with
  | nil => simp only [List.nil_append, qC, List.foldl_nil]; exact (transportEdgesAux_mod m hm es₂ p).symm
  | cons e es ih =>
    simp only [List.cons_append, qC, List.foldl_cons]
    have hlt : stepPos (m - 1) (p % (m - 1)) e.isShort < m - 1 := stepPos_lt (by omega) _ _
    have hmod : stepPos (m - 1) (p % (m - 1)) e.isShort % (m - 1) =
        stepPos (m - 1) (p % (m - 1)) e.isShort := Nat.mod_eq_of_lt hlt
    rw [ih (stepPos (m - 1) (p % (m - 1)) e.isShort), hmod, List.append_assoc]

theorem zX (m : ℕ) (hm : 6 ≤ m) {es : List (SelSlice m)} (hne : es ≠ []) (p : ℕ) :
    qC m hm es p ≠ [] := by
  cases es with
  | nil => exact absurd rfl hne
  | cons e es => simp only [qC, ne_eq, List.append_eq_nil_iff, not_and]
                 intro h; exact absurd h (qZ m hm e _)

theorem transportEdgesAux_props (m : ℕ) (hm : 6 ≤ m) :
    ∀ (es : List (SelSlice m)) (hne : es ≠ [])
      (_hch : ∀ j (hj : j + 1 < es.length), selTail (es[j]'(by omega)) = selHead (es[j + 1]'hj))
      (p : ℕ) (hp : p < m - 1),
      let res := qC m hm es p
      have hres : res ≠ [] := zX m hm hne p
      selHead (res[0]'(List.length_pos_iff_ne_nil.mpr hres)) =
          qA ((selHead (es[0]'(List.length_pos_iff_ne_nil.mpr hne))).map Fin.castSucc) p (Fin.last m) ∧
      (∀ k (hk : k + 1 < res.length), selTail (res[k]'(by omega)) = selHead (res[k + 1]'hk)) ∧
      selTail (res[res.length - 1]'(Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hres) zero_lt_one)) =
          qA ((selTail (es[es.length - 1]'(Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hne) zero_lt_one))).map Fin.castSucc)
            (es.foldl (fun q e => stepPos (m - 1) q e.isShort) p) (Fin.last m) := by
  intro es
  induction es with
  | nil => intro hne; exact absurd rfl hne
  | cons e tl ih =>
    intro hne hch p hp res
    have hp_mod : p % (m - 1) = p := Nat.mod_eq_of_lt hp
    cases tl with
    | nil =>
      have hres_eq : res = qB m hm e ⟨p, hp⟩ := by
        simp [res, qC, hp_mod]
      refine ⟨?_, ?_, ?_⟩
      · have hhd := zW m hm e ⟨p, hp⟩
        simpa [hres_eq] using hhd
      · intro k hk
        simp only [hres_eq] at hk ⊢
        exact transportSliceBlock_chain m hm e ⟨p, hp⟩ hk
      · have hlst := transportSliceBlock_last m hm e ⟨p, hp⟩
        simpa [hres_eq] using hlst
    | cons e' tl' =>
      set A := qB m hm e ⟨p, hp⟩
      set p₁ := stepPos (m - 1) p e.isShort
      have hp₁ : p₁ < m - 1 := stepPos_lt (by omega) p e.isShort
      set B := qC m hm (e' :: tl') p₁
      have hres_eq : res = A ++ B := by simp only [res, qC, hp_mod]; rfl
      have hAne : A ≠ [] := qZ m hm e ⟨p, hp⟩
      have hBne : B ≠ [] := zX m hm (@List.cons_ne_nil _ e' tl') p₁
      have hch_tl : ∀ j (hj : j + 1 < (e' :: tl').length),
          selTail ((e' :: tl')[j]'(by omega)) = selHead ((e' :: tl')[j + 1]'hj) := by
        intro j hj; exact hch (j + 1) (by simp at hj ⊢; omega)
      have ihB := ih (@List.cons_ne_nil _ e' tl') hch_tl p₁ hp₁
      rcases ihB with ⟨ih_hd, ih_ch, ih_tl⟩
      refine ⟨?_, ?_, ?_⟩
      · have hApos : 0 < A.length := List.length_pos_iff_ne_nil.mpr hAne
        simp only [hres_eq, List.getElem_append_left hApos]
        exact zW m hm e ⟨p, hp⟩
      · intro k hk
        simp only [hres_eq, List.length_append] at hk ⊢
        rcases lt_trichotomy (k + 1) A.length with hlt | heq | hgt
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact transportSliceBlock_chain m hm e ⟨p, hp⟩ hlt
        · have hkA : k = A.length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hsub0 : k + 1 - A.length = 0 := by omega
          have hgetB0 : B[k + 1 - A.length]'(by omega) = B[0]'(List.length_pos_iff_ne_nil.mpr hBne) := by
            simp only [hsub0]
          rw [hgetB0]
          have h_lst := transportSliceBlock_last m hm e ⟨p, hp⟩
          have hch0 : selTail e = selHead e' := hch 0 (by simp)
          have h1 : selTail (A[k]'(by omega)) = qA ((selTail e).map Fin.castSucc) p₁ (Fin.last m) := by
            subst hkA; exact h_lst
          rw [h1, hch0]
          exact ih_hd.symm
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hk' : (k - A.length) + 1 < B.length := by omega
          have hsub : k + 1 - A.length = (k - A.length) + 1 := by omega
          have hget : B[k + 1 - A.length]'(by omega) = B[(k - A.length) + 1]'hk' := by simp only [hsub]
          rw [hget]
          exact ih_ch (k - A.length) hk'
      · have hBpos : 0 < B.length := List.length_pos_iff_ne_nil.mpr hBne
        have hlen_sub : res.length - 1 - A.length = B.length - 1 := by
          simp only [hres_eq, List.length_append]; omega
        have hidx : A.length ≤ res.length - 1 := by
          simp only [hres_eq, List.length_append]; omega
        simp only [hres_eq]
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        have hgetB : B[(A ++ B).length - 1 - A.length]'(by simp only [List.length_append] at *; omega) =
            B[B.length - 1]'(Nat.sub_lt hBpos zero_lt_one) := by
          have hsub : (A ++ B).length - 1 - A.length = B.length - 1 := by simp; omega
          simp only [hsub]
        rw [hgetB, ih_tl]
        simp only [List.foldl_cons, List.length_cons, Nat.add_sub_cancel]
        congr 2

/-- Transport a closed trail `T` whose total shift is divisible by `m - 1` at offset `a`. -/
def qE (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (_hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) : SelTrail (m + 1) :=
  let hch_open : ∀ j (hj : j + 1 < T.edges.length),
      selTail (T.edges[j]'(by omega)) = selHead (T.edges[j + 1]'hj) := by
    intro j hj
    have h1 := T.chain ⟨j, by omega⟩
    simp only [Nat.mod_eq_of_lt hj] at h1
    exact h1
  have hprops := transportEdgesAux_props m hm T.edges T.nonempty hch_open a.val a.isLt
  let res := qC m hm T.edges a.val
  have hne : res ≠ [] := zX m hm T.nonempty a.val
  { edges := res
    nonempty := hne
    chain := by
      intro j
      have hres_pos : 0 < res.length := List.length_pos_iff_ne_nil.mpr hne
      rcases lt_or_eq_of_le (by have := j.isLt; omega : j.val ≤ res.length - 1) with hj_lt | hj_last
      · simp only [Nat.mod_eq_of_lt (by omega : j.val + 1 < res.length)]
        exact hprops.2.1 j.val (by change j.val + 1 < res.length; omega)
      · have hmod0 : (j.val + 1) % res.length = 0 := by rw [hj_last, Nat.sub_add_cancel hres_pos, Nat.mod_self]
        have hjj : j.val = res.length - 1 := by omega
        have hget1 : res[j.val]'j.isLt = res[res.length - 1]'(Nat.sub_lt hres_pos zero_lt_one) := by
          simp only [hjj]
        have hget2 : res[(j.val + 1) % res.length]'(Nat.mod_lt _ hres_pos) = res[0]'hres_pos := by
          simp only [hmod0]
        change selTail (res[j.val]'j.isLt) = selHead (res[(j.val + 1) % res.length]'(Nat.mod_lt _ hres_pos))
        rw [hget1, hget2, hprops.1, hprops.2.2]
        have hTlast := T.chain ⟨T.edges.length - 1, Nat.sub_lt (List.length_pos_iff_ne_nil.mpr T.nonempty) zero_lt_one⟩
        have hTmod : ((T.edges.length - 1) + 1) % T.edges.length = 0 := by
          rw [Nat.sub_add_cancel (List.length_pos_iff_ne_nil.mpr T.nonempty), Nat.mod_self]
        simp only [hTmod] at hTlast
        change selTail (T.edges[T.edges.length - 1]'(Nat.sub_lt (List.length_pos_iff_ne_nil.mpr T.nonempty) zero_lt_one)) =
          selHead (T.edges[0]'(List.length_pos_iff_ne_nil.mpr T.nonempty)) at hTlast
        have hpos_end : T.edges.foldl (fun q e => stepPos (m - 1) q e.isShort) a.val = a.val := by
          have hend := posAt_end_of_dvd hm T _hdiv a
          simpa [posAt, List.take_length, Nat.mod_eq_of_lt a.isLt] using hend
        rw [hTlast, hpos_end] }

def qP (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m) (a j : ℕ) : ℕ :=
  (qC m hm (T.edges.take j) a).length

theorem auxDelta_eq (m : ℕ) (hm : 6 ≤ m) (es : List (SelSlice m)) (c : ℕ) :
    ((qC m hm es c).map (fun f => qr f.isShort)).sum =
      (es.map (fun e => qr e.isShort)).sum +
        (((c % (m - 1) : ℕ) : ℤ) + (es.map (fun e => qr e.isShort)).sum) / ((m - 1 : ℕ) : ℤ) := by
  set h : ℤ := ((m - 1 : ℕ) : ℤ)
  have hh : 0 < h := by omega
  have hne0 : h ≠ 0 := by omega
  induction es generalizing c with
  | nil =>
    simp only [qC, List.map_nil, List.sum_nil, add_zero, zero_add]
    have hmod_lt : ((c % (m - 1) : ℕ) : ℤ) < h := by
      change ((c % (m - 1) : ℕ) : ℤ) < ((m - 1 : ℕ) : ℤ)
      exact_mod_cast Nat.mod_lt c (by omega : 0 < m - 1)
    exact (Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hmod_lt).symm
  | cons e es ih =>
    set p := c % (m - 1)
    have hp_lt : p < m - 1 := Nat.mod_lt _ (by omega)
    let p_fin : Fin (m - 1) := ⟨p, hp_lt⟩
    set c' := stepPos (m - 1) p e.isShort
    have hc'_lt : c' < m - 1 := stepPos_lt (by omega) p e.isShort
    have ih' := ih c'
    rw [Nat.mod_eq_of_lt hc'_lt] at ih'
    simp only [qC, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    rw [transportSliceBlock_delta m hm e p_fin, ih']
    set S_es := (es.map (fun e => qr e.isShort)).sum
    by_cases hs : e.isShort = false
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, qr]
      by_cases hp0 : p = 0
      · have hp0' : p_fin.val = 0 := hp0
        have hc'_val : c' = m - 2 := by
          simp only [c', stepPos, hs, Bool.false_eq_true, ↓reduceIte, hp0, Nat.zero_add]
          rw [show m - 1 - 1 = m - 2 by omega, Nat.mod_eq_of_lt (by omega)]
        simp only [hp0', ↓reduceIte, hp0, CharP.cast_eq_zero, zero_add]
        rw [hc'_val]
        have hcast : ((m - 2 : ℕ) : ℤ) = h - 1 := by omega
        rw [hcast]
        have heq : (h - 1 + S_es) = (-1 + S_es) + 1 * h := by ring
        rw [heq, Int.add_mul_ediv_right _ _ hne0]
        ring
      · have hp0' : p_fin.val ≠ 0 := hp0
        have hc'_val : c' = p - 1 := by
          simp only [c', stepPos, hs, Bool.false_eq_true, ↓reduceIte]
          rw [show p + (m - 1) - 1 = (m - 1) + (p - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hp0', ↓reduceIte]
        rw [hc'_val]
        have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        rw [hcast, show (p : ℤ) - 1 + S_es = (p : ℤ) + (-1 + S_es) by ring]
        ring
    · have hs' : e.isShort = true := Bool.eq_true_of_not_eq_false hs
      simp only [hs', Bool.true_eq_false, ↓reduceIte, qr]
      by_cases hpm : p = m - 2
      · have hpm' : p_fin.val = m - 2 := hpm
        have hc'_val : c' = 0 := by
          simp only [c', stepPos, hs', ↓reduceIte, hpm]
          rw [show m - 2 + 1 = m - 1 by omega, Nat.mod_self]
        simp only [hpm', ↓reduceIte, hpm, hc'_val, CharP.cast_eq_zero, zero_add]
        have hcast : ((m - 2 : ℕ) : ℤ) = h - 1 := by omega
        rw [hcast]
        have heq : (h - 1 + (1 + S_es)) = S_es + 1 * h := by ring
        rw [heq, Int.add_mul_ediv_right _ _ hne0]
        ring
      · have hpm' : p_fin.val ≠ m - 2 := hpm
        have hc'_val : c' = p + 1 := by
          simp only [c', stepPos, hs', ↓reduceIte]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [hpm', ↓reduceIte]
        rw [hc'_val]
        have hcast : ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 := by omega
        rw [hcast, show (p : ℤ) + 1 + S_es = (p : ℤ) + (1 + S_es) by ring]
        ring

theorem transportTrailDiv_take_stepStart (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) {j : ℕ} (_hj : j ≤ T.edges.length) :
    (qE m hm T hdiv a).edges.take (qP m hm T a j) =
      qC m hm (T.edges.take j) a.val := by
  have hsplit : T.edges = T.edges.take j ++ T.edges.drop j := (List.take_append_drop j T.edges).symm
  change (qC m hm T.edges a.val).take (qP m hm T a j) = _
  conv_lhs => rw [hsplit, qc]
  rw [qP, List.take_left]

theorem prefixDelta_transport (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) {j : ℕ} (hj : j ≤ T.edges.length) :
    (qE m hm T hdiv a).prefixDelta (qP m hm T a j) =
      T.prefixDelta j + ((a.val : ℤ) + T.prefixDelta j) / ((m - 1 : ℕ) : ℤ) := by
  rw [SelTrail.prefixDelta, transportTrailDiv_take_stepStart m hm T hdiv a hj,
    auxDelta_eq m hm (T.edges.take j) a.val, Nat.mod_eq_of_lt a.isLt]
  rfl

theorem totalDelta_transport (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) :
    ∃ q : ℤ, T.totalDelta = ((m - 1 : ℕ) : ℤ) * q ∧
      (qE m hm T hdiv a).totalDelta = (m : ℤ) * q := by
  have hdiv' : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta := hdiv
  rcases hdiv' with ⟨q, hq⟩
  refine ⟨q, hq, ?_⟩
  have hlen : qP m hm T a T.edges.length = (qE m hm T hdiv a).edges.length := by
    simp [qP, qE, List.take_length]
  rw [SelTrail.totalDelta, ← hlen, prefixDelta_transport m hm T hdiv a le_rfl]
  have htot : T.prefixDelta T.edges.length = T.totalDelta := rfl
  rw [htot, hq, mul_comm ((m - 1 : ℕ) : ℤ) q, Int.add_mul_ediv_right _ _ (by omega)]
  rw [Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by omega), zero_add]
  have hm_cast : (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by omega
  rw [hm_cast]; ring

theorem totalDelta_transport_dvd (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) :
    (m : ℤ) ∣ (qE m hm T hdiv a).totalDelta := by
  rcases totalDelta_transport m hm T hdiv a with ⟨q, _, htot⟩
  exact ⟨q, htot⟩

theorem stepStart_succ (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m) (a : Fin (m - 1)) {j : ℕ}
    (hj : j < T.edges.length) :
    qP m hm T a (j + 1) =
      qP m hm T a j +
        (qB m hm T.edges[j] ⟨posAt T a.val j, qO hm T a.val j⟩).length := by
  simp only [qP, List.take_succ_eq_append_getElem hj, qc, List.length_append]
  have hpos : (T.edges.take j).foldl (fun q e => stepPos (m - 1) q e.isShort) (a.val % (m - 1)) =
      posAt T a.val j := rfl
  rw [hpos]
  simp only [qC, List.append_nil]
  have hmod : posAt T a.val j % (m - 1) = posAt T a.val j := Nat.mod_eq_of_lt (qO hm T a.val j)
  simp only [hmod]

theorem zS (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) {j : ℕ} (hj : j < T.edges.length) :
    qP m hm T a j < (qE m hm T hdiv a).edges.length := by
  have h1 := stepStart_succ m hm T a hj
  have hne := qZ m hm T.edges[j] ⟨posAt T a.val j, qO hm T a.val j⟩
  have hpos : 0 < (qB m hm T.edges[j] ⟨posAt T a.val j, qO hm T a.val j⟩).length :=
    List.length_pos_iff_ne_nil.mpr hne
  have htake : qP m hm T a (j + 1) ≤ qP m hm T a T.edges.length := by
    have hsplit : T.edges.take T.edges.length = T.edges.take (j + 1) ++ (T.edges.drop (j + 1)) := by
      rw [List.take_length, List.take_append_drop]
    simp only [qP]
    rw [hsplit, qc, List.length_append]
    exact Nat.le_add_right _ _
  have hlen : qP m hm T a T.edges.length = (qE m hm T hdiv a).edges.length := by
    simp [qP, qE, List.take_length]
  omega

theorem stepStart_selHead (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) {j : ℕ} (hj : j < T.edges.length) :
    selHead ((qE m hm T hdiv a).edges[qP m hm T a j]'(zS m hm T hdiv a hj)) =
      qA ((selHead T.edges[j]).map Fin.castSucc) (posAt T a.val j) (Fin.last m) := by
  have hsplit : T.edges = T.edges.take j ++ T.edges[j] :: T.edges.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j T.edges]
    congr 1
    exact List.cons_getElem_drop_succ.symm
  let B := qB m hm T.edges[j] ⟨posAt T a.val j, qO hm T a.val j⟩
  have hBne : B ≠ [] := qZ m hm _ _
  have hBpos : 0 < B.length := List.length_pos_iff_ne_nil.mpr hBne
  have hedg : (qE m hm T hdiv a).edges =
      qC m hm (T.edges.take j) a.val ++
        (B ++ qC m hm (T.edges.drop (j + 1)) (stepPos (m - 1) (posAt T a.val j) T.edges[j].isShort)) := by
    change qC m hm T.edges a.val = _
    conv_lhs => rw [hsplit, qc]
    congr 1
    have hpos : (T.edges.take j).foldl (fun q e => stepPos (m - 1) q e.isShort) (a.val % (m - 1)) =
        posAt T a.val j := rfl
    rw [hpos]
    simp only [qC]
    have hmod : posAt T a.val j % (m - 1) = posAt T a.val j := Nat.mod_eq_of_lt (qO hm T a.val j)
    simp only [hmod]
    rfl
  have hget : (qE m hm T hdiv a).edges[qP m hm T a j]'(zS m hm T hdiv a hj) =
      B[0]'hBpos := by
    have hlt_app : qP m hm T a j < (qC m hm (T.edges.take j) a.val ++
        (B ++ qC m hm (T.edges.drop (j + 1)) (stepPos (m - 1) (posAt T a.val j) T.edges[j].isShort))).length := by
      rw [← hedg]; exact zS m hm T hdiv a hj
    have hget1 : (qE m hm T hdiv a).edges[qP m hm T a j]'(zS m hm T hdiv a hj) =
        (qC m hm (T.edges.take j) a.val ++
          (B ++ qC m hm (T.edges.drop (j + 1)) (stepPos (m - 1) (posAt T a.val j) T.edges[j].isShort)))[qP m hm T a j]'hlt_app := by
      simp only [hedg]
    rw [hget1, List.getElem_append_right (le_of_eq rfl : (qC m hm (T.edges.take j) a.val).length ≤ qP m hm T a j)]
    have hsub : qP m hm T a j - (qC m hm (T.edges.take j) a.val).length = 0 :=
      Nat.sub_self _
    have hget2 : (B ++ qC m hm (T.edges.drop (j + 1)) (stepPos (m - 1) (posAt T a.val j) T.edges[j].isShort))[qP m hm T a j -
        (qC m hm (T.edges.take j) a.val).length]'(by rw [hsub, List.length_append]; omega) = B[0]'hBpos := by
      simp only [hsub]
      exact List.getElem_append_left hBpos
    exact hget2
  rw [hget]
  exact zW m hm T.edges[j] ⟨posAt T a.val j, qO hm T a.val j⟩

theorem qg (m : ℕ) (hm : 6 ≤ m) (e : SelSlice m) :
    (∑ p : Fin (m - 1), (qB m hm e p).length) = m := by
  rw [Fin.sum_univ_def]
  simp_rw [transportSliceBlock_length m hm e]
  by_cases hs : e.isShort = false
  · simp only [hs, ↓reduceIte]
    rw [zG (m - 1) 0 (by omega) 2 1]
    omega
  · have hs' : e.isShort = true := Bool.eq_true_of_not_eq_false hs
    simp only [hs', Bool.true_eq_false, ↓reduceIte]
    rw [zG (m - 1) (m - 2) (by omega) 2 1]
    omega

theorem zZ (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) :
    (qE m hm T hdiv a).edges.length =
      ∑ j : Fin T.edges.length,
        (qB m hm T.edges[j.val] ⟨posAt T a.val j.val, qO hm T a.val j.val⟩).length := by
  have haux : ∀ k (hk : k ≤ T.edges.length),
      qP m hm T a k =
        ((List.finRange k).map (fun j : Fin k =>
          (qB m hm (T.edges[j.val]'(by omega))
            ⟨posAt T a.val j.val, qO hm T a.val j.val⟩).length)).sum := by
    intro k
    induction k with
    | zero => intro _; simp [qP, qC]
    | succ k ih =>
      intro hk
      rw [stepStart_succ m hm T a (by omega), ih (by omega), List.finRange_succ_last,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      congr 1
      rw [List.map_map]
      congr 1
  have h1 := haux T.edges.length le_rfl
  rw [Fin.sum_univ_def]
  simpa [qP, qE, List.take_length] using h1

theorem transportTrailDiv_length_sum (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) :
    ((List.finRange (m - 1)).map (fun a : Fin (m - 1) =>
      (qE m hm T hdiv a).edges.length)).sum = m * T.edges.length := by
  rw [← Fin.sum_univ_def]
  simp_rw [zZ m hm T hdiv]
  rw [Finset.sum_comm]
  have h_inner : ∀ j : Fin T.edges.length,
      (∑ a : Fin (m - 1), (qB m hm T.edges[j.val]
        ⟨posAt T a.val j.val, qO hm T a.val j.val⟩).length) = m := by
    intro j
    rw [Fintype.sum_bijective
      (fun a : Fin (m - 1) => (⟨posAt T a.val j.val, qO hm T a.val j.val⟩ : Fin (m - 1)))
      (zj hm T j.val) _
      (fun p : Fin (m - 1) => (qB m hm T.edges[j.val] p).length) (fun _ => rfl)]
    exact qg m hm T.edges[j.val]
  simp_rw [h_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem zI (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) :
    (qE m hm T hdiv a).shortCount =
      ∑ j : Fin T.edges.length,
        ((qB m hm T.edges[j.val]
          ⟨posAt T a.val j.val, qO hm T a.val j.val⟩).filter (·.isShort)).length := by
  have haux : ∀ k (hk : k ≤ T.edges.length),
      ((qC m hm (T.edges.take k) a.val).filter (·.isShort)).length =
        ((List.finRange k).map (fun j : Fin k =>
          ((qB m hm (T.edges[j.val]'(by omega))
            ⟨posAt T a.val j.val, qO hm T a.val j.val⟩).filter (·.isShort)).length)).sum := by
    intro k
    induction k with
    | zero => intro _; simp [qC]
    | succ k ih =>
      intro hk
      rw [List.take_succ_eq_append_getElem (by omega : k < T.edges.length),
        qc, List.filter_append, List.length_append, ih (by omega),
        List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hpos : (T.edges.take k).foldl (fun q e => stepPos (m - 1) q e.isShort) (a.val % (m - 1)) =
          posAt T a.val k := rfl
      have hmod : posAt T a.val k % (m - 1) = posAt T a.val k := Nat.mod_eq_of_lt (qO hm T a.val k)
      congr 1
      · rw [List.map_map]; congr 1
      · simp only [Fin.val_last, hpos, qC, hmod, List.append_nil]
  have h1 := haux T.edges.length le_rfl
  rw [Fin.sum_univ_def]
  simpa [SelTrail.shortCount, qE, List.take_length] using h1

theorem transportTrailDiv_shortCount_sum (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) :
    ((List.finRange (m - 1)).map (fun a : Fin (m - 1) =>
      (qE m hm T hdiv a).shortCount)).sum = m * T.shortCount := by
  rw [← Fin.sum_univ_def]
  simp_rw [zI m hm T hdiv]
  rw [Finset.sum_comm]
  have h_inner : ∀ j : Fin T.edges.length,
      (∑ a : Fin (m - 1), ((qB m hm T.edges[j.val]
        ⟨posAt T a.val j.val, qO hm T a.val j.val⟩).filter (·.isShort)).length) =
        if T.edges[j.val].isShort then m else 0 := by
    intro j
    rw [Fintype.sum_bijective
      (fun a : Fin (m - 1) => (⟨posAt T a.val j.val, qO hm T a.val j.val⟩ : Fin (m - 1)))
      (zj hm T j.val) _
      (fun p : Fin (m - 1) => ((qB m hm T.edges[j.val] p).filter (·.isShort)).length) (fun _ => rfl)]
    simp_rw [zc m hm T.edges[j.val]]
    by_cases hs : T.edges[j.val].isShort
    · simp only [hs, ↓reduceIte]
      exact qg m hm T.edges[j.val]
    · simp [hs]
  simp_rw [h_inner]
  rw [Fin.sum_univ_def]
  change ((List.finRange T.edges.length).map (fun j : Fin T.edges.length =>
    (fun e : SelSlice m => if e.isShort then m else 0) (T.edges.get j))).sum = m * T.shortCount
  rw [qk T.edges (fun e => if e.isShort then m else 0)]
  rw [SelTrail.shortCount, ← Nat.mul_comm _ m, ← smul_eq_mul, ← List.sum_replicate,
    ← List.map_const', ← zr T.edges (·.isShort) (fun _ => m)]

theorem transportSliceBlock_mem_transportTrailDiv (m : ℕ) (hm : 6 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (j : Fin T.edges.length) (p : Fin (m - 1)) :
    ∃ a : Fin (m - 1), ∀ f ∈ qB m hm T.edges[j.val] p,
      f ∈ (qE m hm T hdiv a).edges := by
  rcases (zj hm T j.val).2 p with ⟨a, ha⟩
  refine ⟨a, fun f hf => ?_⟩
  have hsplit : T.edges = T.edges.take j.val ++ T.edges[j.val] :: T.edges.drop (j.val + 1) := by
    conv_lhs => rw [← List.take_append_drop j.val T.edges]
    congr 1
    exact List.cons_getElem_drop_succ.symm
  change f ∈ qC m hm T.edges a.val
  rw [hsplit, qc]
  refine List.mem_append_right _ ?_
  have hpos : (T.edges.take j.val).foldl (fun q e => stepPos (m - 1) q e.isShort) (a.val % (m - 1)) =
      posAt T a.val j.val := rfl
  rw [hpos]
  simp only [qC]
  refine List.mem_append_left _ ?_
  have ha_val : posAt T a.val j.val = p.val := congrArg Fin.val ha
  have hfin : (⟨posAt T a.val j.val % (m - 1), Nat.mod_lt _ (by omega)⟩ : Fin (m - 1)) = p := by
    ext; simp only [Nat.mod_eq_of_lt (qO hm T a.val j.val)]; exact ha_val
  rw [hfin]
  exact hf

/-- Special coprime `m = 6 → 7` trail transport over 5 laps of a closed trail with `totalDelta = -12`. -/
def qa (T : SelTrail 6) (hdelta : T.totalDelta = -12) : SelTrail 7 :=
  let T5 := qK T 5 (by decide)
  have hdiv : ((6 - 1 : ℕ) : ℤ) ∣ T5.totalDelta := by
    rw [show T5 = qK T 5 (by decide) from rfl, qb, hdelta]
    exact ⟨-12, by norm_num⟩
  qE 6 (by decide) T5 hdiv ⟨0, by decide⟩

theorem zg (T : SelTrail 6) (hdelta : T.totalDelta = -12) :
    (qa T hdelta).edges.length = 6 * T.edges.length := by
  let T5 := qK T 5 (by decide)
  have hdiv : ((6 - 1 : ℕ) : ℤ) ∣ T5.totalDelta := by
    rw [show T5 = qK T 5 (by decide) from rfl, qb, hdelta]
    exact ⟨-12, by norm_num⟩
  change (qE 6 (by decide) T5 hdiv ⟨0, by decide⟩).edges.length = 6 * T.edges.length
  rw [zZ]
  have hlen5 : T5.edges.length = 5 * T.edges.length := qn T 5 (by decide)
  let eCong : Fin (5 * T.edges.length) ≃ Fin T5.edges.length :=
    { toFun := fun x => ⟨x.val, by omega⟩
      invFun := fun x => ⟨x.val, by omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eCong]
  let eIdx : Fin T.edges.length × Fin 5 ≃ Fin (5 * T.edges.length) :=
    { toFun := fun p => ⟨p.2.val * T.edges.length + p.1.val, by
        have : p.1.val + p.2.val * T.edges.length < 5 * T.edges.length := by
          have hk := p.2.isLt
          have hj := p.1.isLt
          have h1 : (p.2.val + 1) * T.edges.length ≤ 5 * T.edges.length := Nat.mul_le_mul_right _ hk
          calc p.1.val + p.2.val * T.edges.length < T.edges.length + p.2.val * T.edges.length := by omega
            _ = (p.2.val + 1) * T.edges.length := by ring
            _ ≤ 5 * T.edges.length := h1
        omega⟩
      invFun := fun idx => (⟨idx.val % T.edges.length, Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr T.nonempty)⟩,
        ⟨idx.val / T.edges.length, (Nat.div_lt_iff_lt_mul (List.length_pos_iff_ne_nil.mpr T.nonempty)).mpr idx.isLt⟩)
      left_inv := fun p => by
        have hpos : 0 < T.edges.length := List.length_pos_iff_ne_nil.mpr T.nonempty
        ext <;> simp [Nat.mod_eq_of_lt p.1.isLt, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt p.1.isLt]
      right_inv := fun idx => by
        ext; dsimp; rw [Nat.mul_comm, Nat.div_add_mod] }
  rw [← Equiv.sum_comp eIdx]
  have hcongr : (∑ p : Fin T.edges.length × Fin 5,
      (qB 6 (by decide) (T5.edges[(eCong (eIdx p)).val]'(eCong (eIdx p)).isLt)
        ⟨posAt T5 0 (eCong (eIdx p)).val, qO (by decide) T5 0 _⟩).length) =
      ∑ p : Fin T.edges.length × Fin 5,
        (qB 6 (by decide) T.edges[p.1.val]
          ⟨posAt T5 0 (p.2.val * T.edges.length + p.1.val), qO (by decide) T5 0 _⟩).length := by
    refine Finset.sum_congr rfl ?_
    intro p _
    have hidx : (eCong (eIdx p)).val = p.2.val * T.edges.length + p.1.val := rfl
    have hget : T5.edges[(eCong (eIdx p)).val]'(eCong (eIdx p)).isLt = T.edges[p.1.val] := by
      have h1 := qv T 5 (by decide) p.2.isLt p.1.isLt
      simpa [hidx] using h1
    simp only [hidx] at hget
    simp only [hidx, hget]
  rw [hcongr, Fintype.sum_prod_type]
  have h_inner : ∀ j : Fin T.edges.length,
      (∑ k : Fin 5, (qB 6 (by decide) T.edges[j.val]
        ⟨posAt T5 0 (k.val * T.edges.length + j.val), qO (by decide) T5 0 _⟩).length) = 6 := by
    intro j
    rw [Fintype.sum_bijective
      (fun k : Fin 5 => (⟨posAt T5 0 (k.val * T.edges.length + j.val), qO (by decide) T5 0 _⟩ : Fin 5))
      (qq T hdelta j.isLt.le) _
      (fun p : Fin 5 => (qB 6 (by decide) T.edges[j.val] p).length) (fun _ => rfl)]
    exact qg 6 (by decide) T.edges[j.val]
  simp_rw [h_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem zO (T : SelTrail 6) (hdelta : T.totalDelta = -12) :
    (qa T hdelta).shortCount = 6 * T.shortCount := by
  let T5 := qK T 5 (by decide)
  have hdiv : ((6 - 1 : ℕ) : ℤ) ∣ T5.totalDelta := by
    rw [show T5 = qK T 5 (by decide) from rfl, qb, hdelta]
    exact ⟨-12, by norm_num⟩
  change (qE 6 (by decide) T5 hdiv ⟨0, by decide⟩).shortCount = 6 * T.shortCount
  rw [zI]
  have hlen5 : T5.edges.length = 5 * T.edges.length := qn T 5 (by decide)
  let eCong : Fin (5 * T.edges.length) ≃ Fin T5.edges.length :=
    { toFun := fun x => ⟨x.val, by omega⟩
      invFun := fun x => ⟨x.val, by omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eCong]
  let eIdx : Fin T.edges.length × Fin 5 ≃ Fin (5 * T.edges.length) :=
    { toFun := fun p => ⟨p.2.val * T.edges.length + p.1.val, by
        have hk := p.2.isLt; have hj := p.1.isLt
        have h1 : (p.2.val + 1) * T.edges.length ≤ 5 * T.edges.length := Nat.mul_le_mul_right _ hk
        calc p.2.val * T.edges.length + p.1.val < p.2.val * T.edges.length + T.edges.length := by omega
          _ = (p.2.val + 1) * T.edges.length := by ring
          _ ≤ 5 * T.edges.length := h1⟩
      invFun := fun idx => (⟨idx.val % T.edges.length, Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr T.nonempty)⟩,
        ⟨idx.val / T.edges.length, (Nat.div_lt_iff_lt_mul (List.length_pos_iff_ne_nil.mpr T.nonempty)).mpr idx.isLt⟩)
      left_inv := fun p => by
        have hpos : 0 < T.edges.length := List.length_pos_iff_ne_nil.mpr T.nonempty
        ext <;> simp [Nat.mod_eq_of_lt p.1.isLt, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt p.1.isLt]
      right_inv := fun idx => by
        ext; dsimp; rw [Nat.mul_comm, Nat.div_add_mod] }
  rw [← Equiv.sum_comp eIdx]
  have hcongr : (∑ p : Fin T.edges.length × Fin 5,
      ((qB 6 (by decide) (T5.edges[(eCong (eIdx p)).val]'(eCong (eIdx p)).isLt)
        ⟨posAt T5 0 (eCong (eIdx p)).val, qO (by decide) T5 0 _⟩).filter (·.isShort)).length) =
      ∑ p : Fin T.edges.length × Fin 5,
        ((qB 6 (by decide) T.edges[p.1.val]
          ⟨posAt T5 0 (p.2.val * T.edges.length + p.1.val), qO (by decide) T5 0 _⟩).filter (·.isShort)).length := by
    refine Finset.sum_congr rfl ?_
    intro p _
    have hidx : (eCong (eIdx p)).val = p.2.val * T.edges.length + p.1.val := rfl
    have hget : T5.edges[(eCong (eIdx p)).val]'(eCong (eIdx p)).isLt = T.edges[p.1.val] := by
      have h1 := qv T 5 (by decide) p.2.isLt p.1.isLt
      simpa [hidx] using h1
    simp only [hidx] at hget
    simp only [hidx, hget]
  rw [hcongr, Fintype.sum_prod_type]
  have h_inner : ∀ j : Fin T.edges.length,
      (∑ k : Fin 5, ((qB 6 (by decide) T.edges[j.val]
        ⟨posAt T5 0 (k.val * T.edges.length + j.val), qO (by decide) T5 0 _⟩).filter (·.isShort)).length) =
        if T.edges[j.val].isShort then 6 else 0 := by
    intro j
    rw [Fintype.sum_bijective
      (fun k : Fin 5 => (⟨posAt T5 0 (k.val * T.edges.length + j.val), qO (by decide) T5 0 _⟩ : Fin 5))
      (qq T hdelta j.isLt.le) _
      (fun p : Fin 5 => ((qB 6 (by decide) T.edges[j.val] p).filter (·.isShort)).length) (fun _ => rfl)]
    simp_rw [zc 6 (by decide) T.edges[j.val]]
    by_cases hs : T.edges[j.val].isShort
    · simp only [hs, ↓reduceIte]; exact qg 6 (by decide) T.edges[j.val]
    · simp [hs]
  simp_rw [h_inner]
  rw [Fin.sum_univ_def]
  change ((List.finRange T.edges.length).map (fun j : Fin T.edges.length =>
    (fun e : SelSlice 6 => if e.isShort then 6 else 0) (T.edges.get j))).sum = 6 * T.shortCount
  rw [qk T.edges (fun e => if e.isShort then 6 else 0)]
  rw [SelTrail.shortCount, ← Nat.mul_comm _ 6, ← smul_eq_mul, ← List.sum_replicate,
    ← List.map_const', ← zr T.edges (·.isShort) (fun _ => 6)]

theorem zN (T : SelTrail 6) (hdelta : T.totalDelta = -12) :
    (qa T hdelta).totalDelta = 6 * T.totalDelta := by
  let T5 := qK T 5 (by decide)
  have hdiv : ((6 - 1 : ℕ) : ℤ) ∣ T5.totalDelta := by
    rw [show T5 = qK T 5 (by decide) from rfl, qb, hdelta]
    exact ⟨-12, by norm_num⟩
  rcases totalDelta_transport 6 (by decide) T5 hdiv ⟨0, by decide⟩ with ⟨q, hq1, hq2⟩
  have hT5_tot : T5.totalDelta = 5 * (-12) := by
    rw [show T5 = qK T 5 (by decide) from rfl, qb, hdelta]
    norm_num
  have hq_val : q = -12 := by omega
  rw [show (qa T hdelta).totalDelta =
      (qE 6 (by decide) T5 hdiv ⟨0, by decide⟩).totalDelta from rfl, hq2, hq_val, hdelta]
  norm_num

theorem qj (T : SelTrail 6) (hdelta : T.totalDelta = -12)
    (j : Fin T.edges.length) (p : Fin 5) :
    ∀ f ∈ qB 6 (by decide) T.edges[j.val] p,
      f ∈ (qa T hdelta).edges := by
  intro f hf
  rcases (qq T hdelta j.isLt.le).2 p with ⟨k, hk⟩
  let T5 := qK T 5 (by decide)
  have hlt : k.val * T.edges.length + j.val < T5.edges.length := by
    rw [qn]
    exact Nat.add_lt_of_lt_sub' (by
      have : 5 - k.val ≥ 1 := by omega
      calc j.val < T.edges.length := j.isLt
        _ ≤ (5 - k.val) * T.edges.length := Nat.le_mul_of_pos_left _ this
        _ = 5 * T.edges.length - k.val * T.edges.length := by rw [Nat.sub_mul])
  have hsplit : T5.edges = T5.edges.take (k.val * T.edges.length + j.val) ++
      T5.edges[k.val * T.edges.length + j.val]'hlt ::
      T5.edges.drop (k.val * T.edges.length + j.val + 1) := by
    conv_lhs => rw [← List.take_append_drop (k.val * T.edges.length + j.val) T5.edges]
    congr 1
    exact List.cons_getElem_drop_succ.symm
  change f ∈ qC 6 (by decide) T5.edges 0
  rw [hsplit, qc]
  refine List.mem_append_right _ ?_
  have hpos : (T5.edges.take (k.val * T.edges.length + j.val)).foldl
      (fun q e => stepPos (6 - 1) q e.isShort) (0 % (6 - 1)) =
      posAt T5 0 (k.val * T.edges.length + j.val) := rfl
  rw [hpos]
  simp only [qC]
  refine List.mem_append_left _ ?_
  have hget : T5.edges[k.val * T.edges.length + j.val]'hlt = T.edges[j.val] :=
    qv T 5 (by decide) k.isLt j.isLt
  have hk_val : posAt T5 0 (k.val * T.edges.length + j.val) = p.val := congrArg Fin.val hk
  have hfin : (⟨posAt T5 0 (k.val * T.edges.length + j.val) % (6 - 1), Nat.mod_lt _ (by omega)⟩ : Fin 5) = p := by
    ext; simp only [Nat.mod_eq_of_lt (qO (by decide) T5 0 _)]; exact hk_val
  rw [hget, hfin]
  exact hf

/-- Descendant cycle list for one parent connector cycle `cyc` of length `m - 1`. -/
def zd {m : ℕ} (cyc : List (Fin (m + 2))) : List (List (Fin (m + 3))) :=
  (List.finRange cyc.length).map (fun i => qA (cyc.map Fin.castSucc) i.val (Fin.last (m + 2)))

theorem transportCycle_length {m : ℕ} (cyc : List (Fin (m + 2))) :
    (zd cyc).length = cyc.length := by
  simp [zd]

theorem transportCycle_mem_len {m : ℕ} {cyc : List (Fin (m + 2))}
    {c' : List (Fin (m + 3))} (hc' : c' ∈ zd cyc) :
    c'.length = cyc.length + 1 := by
  rcases List.mem_map.mp hc' with ⟨i, _, rfl⟩
  simp

theorem posAt_transport_step (m : ℕ) (hm : 7 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) (b : Fin m)
    {j : ℕ} (hj : j ≤ T.edges.length) :
    (posAt (qE m (by omega) T hdiv a) b.val (qP m (by omega) T a j) : ℤ) =
      ((b.val : ℤ) + (posAt T a.val j : ℤ) - (a.val : ℤ)) % (m : ℤ) := by
  set T' := qE m (by omega) T hdiv a
  have hm' : 6 ≤ m + 1 := by omega
  have h1 := ql hm' T' b.val (qP m (by omega) T a j)
  rw [show ((m + 1 - 1 : ℕ) : ℤ) = (m : ℤ) by omega] at h1
  rw [prefixDelta_transport m (by omega) T hdiv a hj] at h1
  set x : ℤ := (a.val : ℤ) + T.prefixDelta j
  set h : ℤ := ((m - 1 : ℕ) : ℤ)
  have hh : 0 < h := by omega
  have hx : x = h * (x / h) + (x % h) := (Int.mul_ediv_add_emod x h).symm
  have hpos_a : (posAt T a.val j : ℤ) = x % h := ql (by omega) T a.val j
  have hmod_id : (b.val : ℤ) + (T.prefixDelta j + x / h) =
      ((b.val : ℤ) + (posAt T a.val j : ℤ) - (a.val : ℤ)) + (x / h) * (m : ℤ) := by
    have hm_eq : (m : ℤ) = h + 1 := by omega
    rw [hm_eq]
    have hx_sub : T.prefixDelta j = x - (a.val : ℤ) := by ring
    rw [hx_sub, hpos_a]
    linarith [hx]
  rw [h1, hmod_id, Int.add_mul_emod_self_right]

/-- Relating anchored vertex after embedding + insertion to the transported trail's anchored vertex. -/
theorem zM (m : ℕ) (hm : 7 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) (b : Fin m)
    (c : Fin (m - 1)) (q : ℕ) {j : ℕ} (hj : j < T.edges.length)
    (hlt : qP m (by omega) T a j < (qE m (by omega) T hdiv a).edges.length) :
    qA ((qM T c.val j hj).map Fin.castSucc) q (Fin.last (m + 2)) =
        qA (qA ((selHead T.edges[j]).map (Fin.castSucc ∘ embed)) (posAt T c.val j) (1 : Fin (m + 3))) q (Fin.last (m + 2)) ∧
      qM (qE m (by omega) T hdiv a) b.val (qP m (by omega) T a j) hlt =
        qA (qA ((selHead T.edges[j]).map (Fin.castSucc ∘ embed)) (posAt T a.val j) (Fin.last (m + 2)))
          (posAt (qE m (by omega) T hdiv a) b.val (qP m (by omega) T a j))
          (1 : Fin (m + 3)) := by
  have hcast_one : Fin.castSucc (1 : Fin (m + 2)) = (1 : Fin (m + 3)) := by
    ext
    simp
  have hembed_last : embed (Fin.last m) = Fin.last (m + 2) := rfl
  refine ⟨?_, ?_⟩
  · simp only [qM, zi, List.map_map, hcast_one]
  · simp only [qM, stepStart_selHead m (by omega) T hdiv a hj,
      zi, List.map_map, hembed_last]
    rfl

/-- Core 4-case anchor hitting theorem across a single transport step `m → m + 1`. -/
theorem anchor_insert_hits_descendant (m : ℕ) (hm : 7 ≤ m) (T : SelTrail m)
    (hdiv : ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) (a : Fin (m - 1)) (b : Fin m) :
    ∃ c : Fin (m - 1), ∀ (j : ℕ) (hj : j < T.edges.length),
      ∃ q : ℕ, q ≤ m - 1 ∧
        let hlt := zS m (by omega) T hdiv a hj
        qA ((qM T c.val j hj).map Fin.castSucc) q (Fin.last (m + 2)) =
          qM (qE m (by omega) T hdiv a) b.val (qP m (by omega) T a j) hlt := by
  have hm6 : 6 ≤ m := by omega
  rcases le_or_gt b.val a.val with hba | hab
  · -- Case 1: b.val ≤ a.val -> c := ⟨b.val, ...⟩
    let c : Fin (m - 1) := ⟨b.val, by omega⟩
    refine ⟨c, fun j hj => ?_⟩
    have hlt := zS m (by omega) T hdiv a hj
    set base := (selHead T.edges[j]).map (Fin.castSucc ∘ embed)
    have hbase_len : base.length = m - 2 := by simp [base, qf hm6]
    set p_a := posAt T a.val j
    set p_c := posAt T c.val j
    set p_b := posAt (qE m (by omega) T hdiv a) b.val (qP m (by omega) T a j)
    have hpa : p_a < m - 1 := qO hm6 T a.val j
    have hpc : p_c < m - 1 := qO hm6 T c.val j
    have hpb : p_b < m := qO (by omega : 6 ≤ m + 1) _ b.val _
    have hpb_mod := posAt_transport_step m hm T hdiv a b hj.le
    have hdiff_mod : ((p_a : ℤ) - (p_c : ℤ)) % ((m - 1 : ℕ) : ℤ) = (a.val : ℤ) - (b.val : ℤ) := by
      rw [show (p_a : ℤ) = ((a.val : ℤ) + T.prefixDelta j) % ((m - 1 : ℕ) : ℤ) from ql hm6 T a.val j,
        show (p_c : ℤ) = ((c.val : ℤ) + T.prefixDelta j) % ((m - 1 : ℕ) : ℤ) from ql hm6 T c.val j,
        ← Int.sub_emod]
      have hsub_eq : ((a.val : ℤ) + T.prefixDelta j) - ((c.val : ℤ) + T.prefixDelta j) =
          (a.val : ℤ) - (b.val : ℤ) := by simp [c]
      rw [hsub_eq, Int.emod_eq_of_lt (by omega) (by omega)]
    rcases le_or_gt p_c p_a with hle | hlt_ca
    · -- Subcase 1a: p_c ≤ p_a -> q := p_a + 1 > p_c, p_b = p_c
      have hpa_eq : (p_a : ℤ) - (p_c : ℤ) = (a.val : ℤ) - (b.val : ℤ) := by
        rw [← hdiff_mod]; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have hpb_eq : p_b = p_c := by
        have h1 : ((b.val : ℤ) + (p_a : ℤ) - (a.val : ℤ)) = (p_c : ℤ) := by linarith
        rw [h1, Int.emod_eq_of_lt (by omega) (by omega)] at hpb_mod
        omega
      refine ⟨p_a + 1, by omega, ?_⟩
      dsimp only
      have heqs := zM m hm T hdiv a b c (p_a + 1) hj hlt
      rw [heqs.1, heqs.2]
      change qA (qA base p_c (1 : Fin (m + 3))) (p_a + 1) (Fin.last (m + 2)) =
        qA (qA base p_a (Fin.last (m + 2))) p_b (1 : Fin (m + 3))
      rw [insertAt_comm_gt base (by omega : p_c < p_a + 1) (by rw [hbase_len]; omega),
        Nat.add_sub_cancel, hpb_eq]
    · -- Subcase 1b: p_a < p_c -> q := p_a ≤ p_c, p_b = p_c + 1
      have hmod2 : ((p_a : ℤ) - (p_c : ℤ) + ((m - 1 : ℕ) : ℤ)) % ((m - 1 : ℕ) : ℤ) =
          ((p_a : ℤ) - (p_c : ℤ)) % ((m - 1 : ℕ) : ℤ) := by
        rw [show (p_a : ℤ) - (p_c : ℤ) + ((m - 1 : ℕ) : ℤ) =
            ((p_a : ℤ) - (p_c : ℤ)) + 1 * ((m - 1 : ℕ) : ℤ) by ring,
          Int.add_mul_emod_self_right]
      have hpa_eq : (p_a : ℤ) - (p_c : ℤ) + ((m - 1 : ℕ) : ℤ) = (a.val : ℤ) - (b.val : ℤ) := by
        rw [← hdiff_mod, ← hmod2]
        exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have hpb_eq : p_b = p_c + 1 := by
        have h1 : ((b.val : ℤ) + (p_a : ℤ) - (a.val : ℤ)) = ((p_c : ℤ) + 1) + (-1) * (m : ℤ) := by
          have hm1 : (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by omega
          linarith
        rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)] at hpb_mod
        omega
      refine ⟨p_a, by omega, ?_⟩
      dsimp only
      have heqs := zM m hm T hdiv a b c p_a hj hlt
      rw [heqs.1, heqs.2]
      change qA (qA base p_c (1 : Fin (m + 3))) p_a (Fin.last (m + 2)) =
        qA (qA base p_a (Fin.last (m + 2))) p_b (1 : Fin (m + 3))
      rw [insertAt_comm_le base (by omega : p_a ≤ p_c) (by rw [hbase_len]; omega), hpb_eq]
  · -- Case 2: a.val < b.val -> c := ⟨b.val - 1, ...⟩
    let c : Fin (m - 1) := ⟨b.val - 1, by omega⟩
    have hc_val : (c.val : ℤ) = (b.val : ℤ) - 1 := by
      change ((b.val - 1 : ℕ) : ℤ) = (b.val : ℤ) - 1
      omega
    refine ⟨c, fun j hj => ?_⟩
    have hlt := zS m (by omega) T hdiv a hj
    set base := (selHead T.edges[j]).map (Fin.castSucc ∘ embed)
    have hbase_len : base.length = m - 2 := by simp [base, qf hm6]
    set p_a := posAt T a.val j
    set p_c := posAt T c.val j
    set p_b := posAt (qE m (by omega) T hdiv a) b.val (qP m (by omega) T a j)
    have hpa : p_a < m - 1 := qO hm6 T a.val j
    have hpc : p_c < m - 1 := qO hm6 T c.val j
    have hpb : p_b < m := qO (by omega : 6 ≤ m + 1) _ b.val _
    have hpb_mod := posAt_transport_step m hm T hdiv a b hj.le
    have hdiff_mod : ((p_c : ℤ) - (p_a : ℤ)) % ((m - 1 : ℕ) : ℤ) = (c.val : ℤ) - (a.val : ℤ) := by
      rw [show (p_c : ℤ) = ((c.val : ℤ) + T.prefixDelta j) % ((m - 1 : ℕ) : ℤ) from ql hm6 T c.val j,
        show (p_a : ℤ) = ((a.val : ℤ) + T.prefixDelta j) % ((m - 1 : ℕ) : ℤ) from ql hm6 T a.val j,
        ← Int.sub_emod]
      have hsub_eq : ((c.val : ℤ) + T.prefixDelta j) - ((a.val : ℤ) + T.prefixDelta j) =
          (c.val : ℤ) - (a.val : ℤ) := by ring
      rw [hsub_eq, Int.emod_eq_of_lt (by omega) (by omega)]
    rcases le_or_gt p_a p_c with hle | hlt_ac
    · -- Subcase 2a: p_a ≤ p_c -> q := p_a ≤ p_c, p_b = p_c + 1
      have hpc_eq : (p_c : ℤ) - (p_a : ℤ) = (c.val : ℤ) - (a.val : ℤ) := by
        rw [← hdiff_mod]; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have hpb_eq : p_b = p_c + 1 := by
        have h1 : ((b.val : ℤ) + (p_a : ℤ) - (a.val : ℤ)) = (p_c : ℤ) + 1 := by linarith
        have hlt_m : (p_c : ℤ) + 1 < (m : ℤ) := by omega
        rw [h1, Int.emod_eq_of_lt (by omega) hlt_m] at hpb_mod
        omega
      refine ⟨p_a, by omega, ?_⟩
      dsimp only
      have heqs := zM m hm T hdiv a b c p_a hj hlt
      rw [heqs.1, heqs.2]
      change qA (qA base p_c (1 : Fin (m + 3))) p_a (Fin.last (m + 2)) =
        qA (qA base p_a (Fin.last (m + 2))) p_b (1 : Fin (m + 3))
      rw [insertAt_comm_le base hle (by rw [hbase_len]; omega), hpb_eq]
    · -- Subcase 2b: p_c < p_a -> q := p_a + 1 > p_c, p_b = p_c
      have hmod2 : ((p_c : ℤ) - (p_a : ℤ) + ((m - 1 : ℕ) : ℤ)) % ((m - 1 : ℕ) : ℤ) =
          ((p_c : ℤ) - (p_a : ℤ)) % ((m - 1 : ℕ) : ℤ) := by
        rw [show (p_c : ℤ) - (p_a : ℤ) + ((m - 1 : ℕ) : ℤ) =
            ((p_c : ℤ) - (p_a : ℤ)) + 1 * ((m - 1 : ℕ) : ℤ) by ring,
          Int.add_mul_emod_self_right]
      have hpc_eq : (p_c : ℤ) - (p_a : ℤ) + ((m - 1 : ℕ) : ℤ) = (c.val : ℤ) - (a.val : ℤ) := by
        rw [← hdiff_mod, ← hmod2]
        exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have hpb_eq : p_b = p_c := by
        have hm1 : (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by omega
        have h1 : ((b.val : ℤ) + (p_a : ℤ) - (a.val : ℤ)) = (p_c : ℤ) + 1 * (m : ℤ) := by linarith
        have hlt_m : (p_c : ℤ) < (m : ℤ) := by omega
        rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hlt_m] at hpb_mod
        omega
      refine ⟨p_a + 1, by omega, ?_⟩
      dsimp only
      have heqs := zM m hm T hdiv a b c (p_a + 1) hj hlt
      rw [heqs.1, heqs.2]
      change qA (qA base p_c (1 : Fin (m + 3))) (p_a + 1) (Fin.last (m + 2)) =
        qA (qA base p_a (Fin.last (m + 2))) p_b (1 : Fin (m + 3))
      rw [insertAt_comm_gt base (by omega : p_c < p_a + 1) (by rw [hbase_len]; omega),
        Nat.add_sub_cancel, hpb_eq]

private theorem zu {α β : Type*} (l : List α) (P : α → Prop)
    (hp : ∀ a ∈ l, P a) (f : (a : α) → P a → β) (g : α → β)
    (hfg : ∀ (a : α) (ha : P a), f a ha = g a) :
    (l.attach.map (fun x => f x.1 (hp x.1 x.2))) = l.map g := by
  refine List.ext_getElem (by simp) ?_
  intro i hi _
  simp [hfg]

private theorem list_map_add_sum {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem list_map_mul_sum {α : Type*} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

/-- Inductive invariant at alphabet size parameter `m ≥ 7` (`n = m + 2`). -/
structure GoodState (m : ℕ) where
  hm : 7 ≤ m
  trails : List (SelTrail m)
  div_inv : ∀ T ∈ trails, ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta
  total_slices : (trails.map (·.edges.length)).sum = (m - 1).factorial
  total_short : 5 * (trails.map (·.shortCount)).sum = 2 * (m - 1).factorial
  covers : ∀ r : List (Fin m), r.length = m → r.Nodup →
    ∃ e ∈ (trails.map (·.edges)).flatten, qx r e.x
  cycles : List (List (Fin (m + 2)))
  cycles_len : ∀ c ∈ cycles, c.length = m - 1
  cycles_count : 40 * cycles.length = (m - 2).factorial
  hits_all : ∀ (ti : Fin trails.length) (c : Fin (m - 1)),
    ∃ ci : Fin cycles.length, ∃ r : Fin (m - 1), ∃ j : Fin trails[ti.val].edges.length,
      (cycles[ci.val]).rotate r.val = qM trails[ti.val] c.val j.val j.isLt

/-- Advance one inductive step `GoodState m → GoodState (m + 1)`. -/
def GoodState.step {m : ℕ} (S : GoodState m) : GoodState (m + 1) :=
  let hm7 : 7 ≤ m := S.hm
  let hm6 : 6 ≤ m := by omega
  let hm1 : 1 ≤ m - 1 := by omega
  let trails' : List (SelTrail (m + 1)) :=
    (S.trails.attach.map (fun ⟨T, hT⟩ =>
      (List.finRange (m - 1)).map (fun a : Fin (m - 1) =>
        qE m hm6 T (S.div_inv T hT) a))).flatten
  let cycles' : List (List (Fin (m + 3))) :=
    (S.cycles.map zd).flatten
  { hm := by omega
    trails := trails'
    div_inv := by
      intro T' hT'
      rcases List.mem_flatten.mp hT' with ⟨l, hl, hTl⟩
      rcases List.mem_map.mp hl with ⟨⟨T, hT⟩, _, rfl⟩
      rcases List.mem_map.mp hTl with ⟨a, _, rfl⟩
      simpa using totalDelta_transport_dvd m hm6 T (S.div_inv T hT) a
    total_slices := by
      simp only [trails', List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
      rw [zu S.trails (fun T => ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) S.div_inv
        (fun T hT => ((List.finRange (m - 1)).map (fun a => (qE m hm6 T hT a).edges.length)).sum)
        (fun T => m * T.edges.length)
        (fun T hT => transportTrailDiv_length_sum m hm6 T hT)]
      rw [list_map_mul_sum, S.total_slices]
      rw [show (m + 1 - 1 : ℕ) = (m - 1) + 1 by omega, Nat.factorial_succ]
      have hm_eq : (m - 1) + 1 = m := by omega
      rw [hm_eq]
    total_short := by
      simp only [trails', List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
      rw [zu S.trails (fun T => ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) S.div_inv
        (fun T hT => ((List.finRange (m - 1)).map (fun a => (qE m hm6 T hT a).shortCount)).sum)
        (fun T => m * T.shortCount)
        (fun T hT => transportTrailDiv_shortCount_sum m hm6 T hT)]
      rw [list_map_mul_sum, ← Nat.mul_assoc, Nat.mul_comm 5 m, Nat.mul_assoc, S.total_short]
      rw [show (m + 1 - 1 : ℕ) = (m - 1) + 1 by omega, Nat.factorial_succ]
      have hm_eq : (m - 1) + 1 = m := by omega
      rw [hm_eq]; ring
    covers := by
      intro r' hr_len hr_nd
      rcases transport_covers_cyclic m hm6 (S.trails.map (·.edges)).flatten S.covers r' hr_len hr_nd
        with ⟨e, he_S, p, f, hf_blk, hord⟩
      rcases List.mem_flatten.mp he_S with ⟨es, hes, he_es⟩
      rcases List.mem_map.mp hes with ⟨T, hT, rfl⟩
      rcases List.mem_iff_getElem.mp he_es with ⟨j, hj, rfl⟩
      rcases transportSliceBlock_mem_transportTrailDiv m hm6 T (S.div_inv T hT) ⟨j, hj⟩ p with ⟨a, ha⟩
      refine ⟨f, ?_, hord⟩
      refine List.mem_flatten.mpr ⟨(qE m hm6 T (S.div_inv T hT) a).edges, ?_, ha f hf_blk⟩
      refine List.mem_map.mpr ⟨qE m hm6 T (S.div_inv T hT) a, ?_, rfl⟩
      refine List.mem_flatten.mpr ⟨(List.finRange (m - 1)).map (fun a' => qE m hm6 T (S.div_inv T hT) a'), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach S.trails ⟨T, hT⟩, rfl⟩
      · exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
    cycles := cycles'
    cycles_len := by
      intro c' hc'
      rcases List.mem_flatten.mp hc' with ⟨l, hl, hcl⟩
      rcases List.mem_map.mp hl with ⟨c, hc, rfl⟩
      rw [transportCycle_mem_len hcl, S.cycles_len c hc]
      omega
    cycles_count := by
      simp only [cycles', List.length_flatten, List.map_map, Function.comp_def]
      have hlen_map : S.cycles.map (fun x => (zd x).length) =
          S.cycles.map (fun _ => m - 1) := by
        refine List.map_congr_left (fun c hc => ?_)
        rw [transportCycle_length, S.cycles_len c hc]
      rw [hlen_map, List.map_const', List.sum_replicate, smul_eq_mul]
      rw [show 40 * (S.cycles.length * (m - 1)) = (m - 1) * (40 * S.cycles.length) by ring,
        S.cycles_count, show (m + 1 - 2 : ℕ) = (m - 2) + 1 by omega, Nat.factorial_succ]
      have hm_eq : (m - 2) + 1 = m - 1 := by omega
      rw [hm_eq]
    hits_all := by
      intro ti' b'
      have hT'_mem : trails'[ti'.val] ∈ trails' := List.getElem_mem ti'.isLt
      rcases List.mem_flatten.mp hT'_mem with ⟨l, hl, hTl⟩
      rcases List.mem_map.mp hl with ⟨⟨T, hT⟩, _, rfl⟩
      rcases List.mem_map.mp hTl with ⟨a, _, heqT'⟩
      rcases List.mem_iff_getElem.mp hT with ⟨ti, hti, rfl⟩
      let b : Fin m := ⟨b'.val, by have := b'.isLt; omega⟩
      rcases anchor_insert_hits_descendant m S.hm S.trails[ti] (S.div_inv _ hT) a b with ⟨c, hhit_c⟩
      rcases S.hits_all ⟨ti, hti⟩ c with ⟨ci, r, j, hrot⟩
      rcases hhit_c j.val j.isLt with ⟨q, hq_le, hanc⟩
      have hcyc_len : (S.cycles[ci.val]).length = m - 1 := S.cycles_len _ (List.getElem_mem ci.isLt)
      have hcyc_map_len : ((S.cycles[ci.val]).map Fin.castSucc).length = m - 1 := by
        simp [hcyc_len]
      have hins_rot_ex := insertAt_rotate_exists hcyc_map_len hm1 r.isLt hq_le (Fin.last (m + 2))
      rcases hins_rot_ex with ⟨i, hi, r', hr', hrot_eq⟩
      let c'_new : List (Fin (m + 3)) := qA ((S.cycles[ci.val]).map Fin.castSucc) i (Fin.last (m + 2))
      have hc'_mem : c'_new ∈ cycles' := by
        refine List.mem_flatten.mpr ⟨zd S.cycles[ci.val], ?_, ?_⟩
        · exact List.mem_map.mpr ⟨S.cycles[ci.val], List.getElem_mem ci.isLt, rfl⟩
        · refine List.mem_map.mpr ⟨⟨i, by rw [hcyc_len]; exact hi⟩, List.mem_finRange _, rfl⟩
      rcases List.mem_iff_getElem.mp hc'_mem with ⟨ci', hci', hc'_eq⟩
      let hlt_st : qP m hm6 S.trails[ti] a j.val <
          (qE m hm6 S.trails[ti] (S.div_inv _ hT) a).edges.length :=
        zS m hm6 S.trails[ti] (S.div_inv _ hT) a j.isLt
      let j' : Fin trails'[ti'.val].edges.length :=
        ⟨qP m hm6 S.trails[ti] a j.val, by rw [← heqT']; exact hlt_st⟩
      refine ⟨⟨ci', hci'⟩, ⟨r', by omega⟩, j', ?_⟩
      rw [hc'_eq]
      change c'_new.rotate r' = _
      rw [← hrot_eq, ← List.map_rotate, hrot]
      have h_lhs_rhs := hanc
      change qA ((qM S.trails[ti] c.val j.val j.isLt).map Fin.castSucc) q (Fin.last (m + 2)) = _
      rw [h_lhs_rhs]
      have h_anc_subst : ∀ (T₁ T₂ : SelTrail (m + 1)) (hT₁₂ : T₁ = T₂) (k : ℕ)
          (hk₁ : k < T₁.edges.length) (hk₂ : k < T₂.edges.length) (b₁ b₂ : ℕ),
          b₁ = b₂ → qM T₁ b₁ k hk₁ = qM T₂ b₂ k hk₂ := by
        rintro T₁ T₂ rfl k hk₁ hk₂ b₁ b₂ rfl; rfl
      exact h_anc_subst _ _ heqT' _ hlt_st j'.isLt b.val b'.val rfl }

/-- Construct an explicit sub-Egan superpermutation on `Fin (m + 2)` from any `GoodState m`. -/
theorem GoodState.toSuperperm {m : ℕ} (S : GoodState m) :
    ∃ word : List (Fin (m + 2)),
      OMA.S_wp_superpermutation.IsSuperpermutation word ∧
      word.length < OMA.S_wp_superpermutation.eganBound (m + 2) := by
  have hm7 : 7 ≤ m := S.hm
  have hm6 : 6 ≤ m := by omega
  have hm1 : 1 ≤ m - 1 := by omega
  let ctrails : List (ClosedTrail (Fin (m + 2)) (m - 1)) :=
    (S.trails.attach.map (fun ⟨T, hT⟩ =>
      (List.finRange (m - 1)).map (fun c : Fin (m - 1) =>
        qQ m hm6 T (S.div_inv T hT) c))).flatten
  have hhits : ∀ C ∈ ctrails, ∃ ci : Fin S.cycles.length, ∃ r : Fin (m - 1),
      (S.cycles[ci.val]).rotate r.val ∈ C.edges.map (·.src) := by
    intro C hC
    rcases List.mem_flatten.mp hC with ⟨l, hl, hCl⟩
    rcases List.mem_map.mp hl with ⟨⟨T, hT⟩, _, rfl⟩
    rcases List.mem_map.mp hCl with ⟨c, _, rfl⟩
    rcases List.mem_iff_getElem.mp hT with ⟨ti, hti, rfl⟩
    rcases S.hits_all ⟨ti, hti⟩ c with ⟨ci, r, j, hrot⟩
    refine ⟨ci, r, ?_⟩
    rw [hrot]
    exact zp hm6 _ _ c j
  rcases assembleFromTrails hm1 ctrails S.cycles S.cycles_len hhits with ⟨word, hword_in, hword_len⟩
  refine ⟨word, ?_, ?_⟩
  · refine complete_covers m hm6 word (S.trails.map (·.edges)).flatten S.covers ?_
    intro e he p edge hedge
    rcases List.mem_flatten.mp he with ⟨es, hes, he_es⟩
    rcases List.mem_map.mp hes with ⟨T, hT, rfl⟩
    rcases List.mem_iff_getElem.mp he_es with ⟨j, hj, rfl⟩
    rcases completeSliceBlock_mem_completeTrailDiv hm6 T (S.div_inv T hT) ⟨j, hj⟩ p with ⟨c, hc⟩
    have hC_mem : qQ m hm6 T (S.div_inv T hT) c ∈ ctrails := by
      refine List.mem_flatten.mpr ⟨(List.finRange (m - 1)).map (fun c' => qQ m hm6 T (S.div_inv T hT) c'), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach S.trails ⟨T, hT⟩, rfl⟩
      · exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
    exact hword_in _ hC_mem edge (hc edge hedge)
  · have hctrails_len : (ctrails.map (fun C => qF C.edges)).sum =
        (S.trails.map (·.edges.length)).sum * (m * ((m + 3) * (m + 1) + 1)) +
          2 * (S.trails.map (·.shortCount)).sum := by
      simp only [ctrails, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
      rw [zu S.trails (fun T => ((m - 1 : ℕ) : ℤ) ∣ T.totalDelta) S.div_inv
        (fun T hT => ((List.finRange (m - 1)).map (fun c => qF (qQ m hm6 T hT c).edges)).sum)
        (fun T => T.edges.length * (m * ((m + 3) * (m + 1) + 1)) + 2 * T.shortCount)
        (fun T hT => completeTrailDiv_bodyLen_sum hm6 T hT)]
      rw [list_map_add_sum]
      congr 1
      · induction S.trails with
        | nil => simp
        | cons x xs ih => simp [ih]; ring
      · exact list_map_mul_sum S.trails 2 (·.shortCount)
    rw [hword_len, hctrails_len, S.total_slices]
    have hmain_term : (m - 1).factorial * (m * ((m + 3) * (m + 1) + 1)) =
        (m + 2).factorial + (m + 1).factorial + m.factorial := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have hfac1 : (m - 1).factorial * m = m.factorial := by
        conv_rhs => rw [hm_eq, Nat.factorial_succ]
        rw [← hm_eq]; ring
      rw [← Nat.mul_assoc, hfac1, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      ring
    have hpos : 0 < (m - 1).factorial := Nat.factorial_pos (m - 1)
    have hleftover : 2 * (S.trails.map (·.shortCount)).sum + (2 * (m - 1) - 1) * S.cycles.length <
        (m - 1).factorial := by
      have h_cyc_bound : 20 * ((2 * (m - 1) - 1) * S.cycles.length) ≤
          (m - 1) * (40 * S.cycles.length) := by
        calc 20 * ((2 * (m - 1) - 1) * S.cycles.length)
          _ ≤ 20 * ((2 * (m - 1)) * S.cycles.length) := by gcongr; omega
          _ = (m - 1) * (40 * S.cycles.length) := by ring
      have h_fac_m1 : (m - 1) * (m - 2).factorial = (m - 1).factorial := by
        have hm2 : m - 1 = (m - 2) + 1 := by omega
        conv_rhs => rw [hm2, Nat.factorial_succ]
        rw [← hm2]
      have h20 : 20 * (2 * (S.trails.map (·.shortCount)).sum + (2 * (m - 1) - 1) * S.cycles.length) ≤
          17 * (m - 1).factorial := by
        calc 20 * (2 * (S.trails.map (·.shortCount)).sum + (2 * (m - 1) - 1) * S.cycles.length)
          _ = 8 * (5 * (S.trails.map (·.shortCount)).sum) + 20 * ((2 * (m - 1) - 1) * S.cycles.length) := by ring
          _ ≤ 8 * (2 * (m - 1).factorial) + (m - 1) * (40 * S.cycles.length) := by
            rw [S.total_short]; gcongr
          _ = 16 * (m - 1).factorial + (m - 1) * (m - 2).factorial := by
            rw [S.cycles_count]; ring
          _ = 17 * (m - 1).factorial := by rw [h_fac_m1]; ring
      omega
    have hegan_eq : OMA.S_wp_superpermutation.eganBound (m + 2) =
        (m + 2).factorial + (m + 1).factorial + m.factorial + (m - 1).factorial + (m + 2 - 3) := by
      unfold OMA.S_wp_superpermutation.eganBound
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 2 - 3 = m - 1 by omega]
      omega
    rw [hegan_eq, hmain_term]
    omega

end OMA.P_wp_superperm_M3

namespace OMA.P_wp_superperm_M4

open List OMA.P_wp_superperm_M1 OMA.P_wp_superperm_M2 OMA.P_wp_superperm_M3

/-- Base `k = 7` (`m = 6`) closed trail 0 (`60` slices, `24` short, `totalDelta = -12`). -/
def qU : List (List ℕ × Bool) :=
  [([0, 1, 2, 4, 5, 3], false), ([1, 2, 4, 5, 0, 3], true), ([3, 1, 2, 4, 0, 5], true), ([5, 3, 1, 2, 0, 4], true),
   ([4, 5, 3, 1, 0, 2], false), ([5, 3, 1, 0, 4, 2], false), ([3, 1, 0, 4, 5, 2], true), ([2, 3, 1, 0, 5, 4], false),
   ([3, 1, 0, 5, 2, 4], false), ([1, 0, 5, 2, 3, 4], false), ([0, 5, 2, 3, 1, 4], true), ([4, 0, 5, 2, 1, 3], false),
   ([0, 5, 2, 1, 4, 3], false), ([5, 2, 1, 4, 0, 3], false), ([2, 1, 4, 0, 5, 3], true), ([3, 2, 1, 4, 5, 0], false),
   ([2, 1, 4, 5, 3, 0], true), ([0, 2, 1, 4, 3, 5], true), ([5, 0, 2, 1, 3, 4], true), ([4, 5, 0, 2, 3, 1], false),
   ([5, 0, 2, 3, 4, 1], false), ([0, 2, 3, 4, 5, 1], false), ([2, 3, 4, 5, 0, 1], true), ([1, 2, 3, 4, 0, 5], false),
   ([2, 3, 4, 0, 1, 5], false), ([3, 4, 0, 1, 2, 5], true), ([5, 3, 4, 0, 2, 1], false), ([3, 4, 0, 2, 5, 1], false),
   ([4, 0, 2, 5, 3, 1], false), ([0, 2, 5, 3, 4, 1], true), ([1, 0, 2, 5, 4, 3], false), ([0, 2, 5, 4, 1, 3], true),
   ([3, 0, 2, 5, 1, 4], true), ([4, 3, 0, 2, 1, 5], true), ([5, 4, 3, 0, 1, 2], false), ([4, 3, 0, 1, 5, 2], false),
   ([3, 0, 1, 5, 4, 2], true), ([2, 3, 0, 1, 4, 5], false), ([3, 0, 1, 4, 2, 5], false), ([0, 1, 4, 2, 3, 5], false),
   ([1, 4, 2, 3, 0, 5], true), ([5, 1, 4, 2, 0, 3], false), ([1, 4, 2, 0, 5, 3], false), ([4, 2, 0, 5, 1, 3], false),
   ([2, 0, 5, 1, 4, 3], true), ([3, 2, 0, 5, 4, 1], false), ([2, 0, 5, 4, 3, 1], true), ([1, 2, 0, 5, 3, 4], true),
   ([4, 1, 2, 0, 3, 5], true), ([5, 4, 1, 2, 3, 0], false), ([4, 1, 2, 3, 5, 0], false), ([1, 2, 3, 5, 4, 0], false),
   ([2, 3, 5, 4, 1, 0], true), ([0, 2, 3, 5, 1, 4], false), ([2, 3, 5, 1, 0, 4], false), ([3, 5, 1, 0, 2, 4], true),
   ([4, 3, 5, 1, 2, 0], false), ([3, 5, 1, 2, 4, 0], false), ([5, 1, 2, 4, 3, 0], false), ([1, 2, 4, 3, 5, 0], true)]

/-- Base `k = 7` (`m = 6`) closed trail 1 (`60` slices, `24` short, `totalDelta = -12`). -/
def qT : List (List ℕ × Bool) :=
  [([0, 1, 3, 5, 4, 2], false), ([1, 3, 5, 4, 0, 2], true), ([2, 1, 3, 5, 0, 4], true), ([4, 2, 1, 3, 0, 5], true),
   ([5, 4, 2, 1, 0, 3], false), ([4, 2, 1, 0, 5, 3], false), ([2, 1, 0, 5, 4, 3], true), ([3, 2, 1, 0, 4, 5], false),
   ([2, 1, 0, 4, 3, 5], false), ([1, 0, 4, 3, 2, 5], false), ([0, 4, 3, 2, 1, 5], true), ([5, 0, 4, 3, 1, 2], false),
   ([0, 4, 3, 1, 5, 2], false), ([4, 3, 1, 5, 0, 2], false), ([3, 1, 5, 0, 4, 2], true), ([2, 3, 1, 5, 4, 0], false),
   ([3, 1, 5, 4, 2, 0], true), ([0, 3, 1, 5, 2, 4], true), ([4, 0, 3, 1, 2, 5], true), ([5, 4, 0, 3, 2, 1], false),
   ([4, 0, 3, 2, 5, 1], false), ([0, 3, 2, 5, 4, 1], false), ([3, 2, 5, 4, 0, 1], true), ([1, 3, 2, 5, 0, 4], false),
   ([3, 2, 5, 0, 1, 4], false), ([2, 5, 0, 1, 3, 4], true), ([4, 2, 5, 0, 3, 1], false), ([2, 5, 0, 3, 4, 1], false),
   ([5, 0, 3, 4, 2, 1], false), ([0, 3, 4, 2, 5, 1], true), ([1, 0, 3, 4, 5, 2], false), ([0, 3, 4, 5, 1, 2], true),
   ([2, 0, 3, 4, 1, 5], true), ([5, 2, 0, 3, 1, 4], true), ([4, 5, 2, 0, 1, 3], false), ([5, 2, 0, 1, 4, 3], false),
   ([2, 0, 1, 4, 5, 3], true), ([3, 2, 0, 1, 5, 4], false), ([2, 0, 1, 5, 3, 4], false), ([0, 1, 5, 3, 2, 4], false),
   ([1, 5, 3, 2, 0, 4], true), ([4, 1, 5, 3, 0, 2], false), ([1, 5, 3, 0, 4, 2], false), ([5, 3, 0, 4, 1, 2], false),
   ([3, 0, 4, 1, 5, 2], true), ([2, 3, 0, 4, 5, 1], false), ([3, 0, 4, 5, 2, 1], true), ([1, 3, 0, 4, 2, 5], true),
   ([5, 1, 3, 0, 2, 4], true), ([4, 5, 1, 3, 2, 0], false), ([5, 1, 3, 2, 4, 0], false), ([1, 3, 2, 4, 5, 0], false),
   ([3, 2, 4, 5, 1, 0], true), ([0, 3, 2, 4, 1, 5], false), ([3, 2, 4, 1, 0, 5], false), ([2, 4, 1, 0, 3, 5], true),
   ([5, 2, 4, 1, 3, 0], false), ([2, 4, 1, 3, 5, 0], false), ([4, 1, 3, 5, 2, 0], false), ([1, 3, 5, 2, 4, 0], true)]

def rawAll6 : List (List ℕ × Bool) := qU ++ qT

/-- Single connector cycle for `n = 8`. -/
def rawCyc8 : List ℕ := [1, 5, 3, 2, 6]

/-- Three connector cycles for `n = 9` (`m = 7`, `40 * 3 = 120 = 5!`). -/
def zF : List (List ℕ) :=
  [[2, 7, 4, 5, 1, 3], [2, 3, 7, 1, 5, 8], [3, 5, 7, 6, 1, 4]]

/-- Explicit `(ci, r, j)` hitting witnesses for `(ti ∈ 0..1, c ∈ 0..5)` at `n = 9`. -/
def wits9 : List (ℕ × ℕ × ℕ) :=
  [(0, 5, 153), (0, 4, 153), (0, 3, 11), (0, 2, 225), (1, 4, 329), (1, 3, 329),
   (2, 5, 3), (2, 4, 3), (2, 3, 217), (2, 2, 75), (1, 5, 332), (1, 0, 192)]

/-- Lift a `List ℕ` into `List (Fin m)` via modulo. -/
def zk {m : ℕ} (hm : 0 < m) (l : List ℕ) : List (Fin m) :=
  l.map (fun k => ⟨k % m, Nat.mod_lt k hm⟩)

theorem mkFinList_length {m : ℕ} (hm : 0 < m) (l : List ℕ) :
    (zk hm l).length = l.length := by
  simp [zk]

theorem qi {m : ℕ} (hm : 0 < m) (l : List ℕ) (hl : ∀ a ∈ l, a < m) :
    (zk hm l).map Fin.val = l := by
  simp only [zk, List.map_map]
  conv_rhs => rw [← List.map_id' l]
  exact List.map_congr_left (fun a ha => Nat.mod_eq_of_lt (hl a ha))

theorem qu {m : ℕ} {l₁ l₂ : List (Fin m)}
    (h : l₁.map Fin.val = l₂.map Fin.val) : l₁ = l₂ :=
  List.map_injective_iff.mpr Fin.val_injective h

/-- Computable `Nodup` check on `List ℕ`. -/
def nodupNat : List ℕ → Bool
  | [] => true
  | a :: l => l.all (fun b => b != a) && nodupNat l

theorem zo : ∀ l : List ℕ, nodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [nodupNat, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    rw [List.nodup_cons]
    refine ⟨fun ha => h.1 a ha rfl, zo l h.2⟩

theorem mkFinList_nodup {m : ℕ} (hm : 0 < m) (l : List ℕ) (hl : ∀ a ∈ l, a < m)
    (hnd : nodupNat l = true) : (zk hm l).Nodup := by
  refine List.Nodup.of_map Fin.val ?_
  rw [qi hm l hl]
  exact zo l hnd

def qw (p : List ℕ × Bool) : Bool :=
  p.1.length == 6 && p.1.all (· < 6) && nodupNat p.1

def rawHead6 (p : List ℕ × Bool) : List ℕ := p.1.take 4

def rawTail6 (p : List ℕ × Bool) : List ℕ :=
  if p.2 then (p.1.rotate 5).take 4 else (p.1.drop 1).take 4

def zC (raw : List (List ℕ × Bool)) : Bool :=
  if h : 0 < raw.length then
    raw.all qw &&
      (List.finRange raw.length).all (fun j =>
        rawTail6 raw[j.val] == rawHead6 (raw[(j.val + 1) % raw.length]'(Nat.mod_lt _ h)))
  else false

def mkSlice6 (p : List ℕ × Bool) (hp : qw p = true) : SelSlice 6 :=
  have hp' : (p.1.length = 6 ∧ ∀ a ∈ p.1, a < 6) ∧ nodupNat p.1 = true := by
    simpa [qw] using hp
  { x := zk (by decide : 0 < 6) p.1
    isShort := p.2
    hlen := by rw [mkFinList_length]; exact hp'.1.1
    hnodup := mkFinList_nodup (by decide) p.1 hp'.1.2 hp'.2 }

def ze (raw : List (List ℕ × Bool)) (hok : zC raw = true) : SelTrail 6 :=
  have hpos_r : 0 < raw.length := by
    by_cases h : 0 < raw.length
    · exact h
    · simp [zC, h] at hok
  have hne : raw ≠ [] := List.length_pos_iff_ne_nil.mp hpos_r
  have hall : ∀ (j : ℕ) (hj : j < raw.length), qw raw[j] = true := by
    intro j hj
    simp only [zC, hpos_r, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.1 raw[j] (List.getElem_mem hj)
  have hch : ∀ j : Fin raw.length,
      rawTail6 raw[j.val] = rawHead6 (raw[(j.val + 1) % raw.length]'(Nat.mod_lt _ hpos_r)) := by
    intro j
    simp only [zC, hpos_r, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
    exact hok.2 j (List.mem_finRange j)
  let mkE : Fin raw.length → SelSlice 6 := fun j => mkSlice6 raw[j.val] (hall j.val j.isLt)
  let es := (List.finRange raw.length).map mkE
  have hlen_es : es.length = raw.length := by simp [es]
  { edges := es
    nonempty := by rw [← List.length_pos_iff_ne_nil, hlen_es]; exact hpos_r
    chain := by
      intro j
      have hj_lt : j.val < raw.length := by rw [← hlen_es]; exact j.isLt
      have hj1_lt : (j.val + 1) % es.length < raw.length :=
        calc (j.val + 1) % es.length < es.length := Nat.mod_lt _ (by rw [hlen_es]; exact hpos_r)
          _ = raw.length := hlen_es
      have hj1_r : (j.val + 1) % raw.length < raw.length := Nat.mod_lt _ hpos_r
      have he1 : es[j.val]'j.isLt = mkE ⟨j.val, hj_lt⟩ := by
        simp [es]
      have he2 : es[(j.val + 1) % es.length]'(Nat.mod_lt _ (by rw [hlen_es]; exact hpos_r)) =
          mkE ⟨(j.val + 1) % raw.length, hj1_r⟩ := by
        simp [es, hlen_es]
      refine qu ?_
      change (selTail (es[j.val]'j.isLt)).map Fin.val =
        (selHead (es[(j.val + 1) % es.length]'(Nat.mod_lt _ (by rw [hlen_es]; exact hpos_r)))).map Fin.val
      rw [he1, he2]
      have hx1 : (mkE ⟨j.val, hj_lt⟩).x.map Fin.val = raw[j.val].1 := by
        have hp := hall j.val hj_lt
        simp only [qw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hp
        exact qi (by decide) raw[j.val].1 hp.1.2
      have hx2 : (mkE ⟨(j.val + 1) % raw.length, hj1_r⟩).x.map Fin.val =
          (raw[(j.val + 1) % raw.length]'hj1_r).1 := by
        have hp := hall ((j.val + 1) % raw.length) hj1_r
        simp only [qw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hp
        exact qi (by decide) (raw[(j.val + 1) % raw.length]'hj1_r).1 hp.1.2
      have hshort1 : (mkE ⟨j.val, hj_lt⟩).isShort = raw[j.val].2 := rfl
      have hl_tail : (selTail (mkE ⟨j.val, hj_lt⟩)).map Fin.val = rawTail6 raw[j.val] := by
        simp only [selTail, hshort1, rawTail6]
        split_ifs
        · rw [show 6 - 2 = 4 from rfl, show 6 - 1 = 5 from rfl, List.map_take, List.map_rotate, hx1]
        · rw [show 6 - 2 = 4 from rfl, List.map_take, List.map_drop, hx1]
      have hl_head : (selHead (mkE ⟨(j.val + 1) % raw.length, hj1_r⟩)).map Fin.val =
          rawHead6 (raw[(j.val + 1) % raw.length]'hj1_r) := by
        simp only [selHead, rawHead6, show 6 - 2 = 4 from rfl, List.map_take, hx2]
      rw [hl_tail, hl_head]
      exact hch ⟨j.val, hj_lt⟩ }

theorem mkTrail6_length (raw : List (List ℕ × Bool)) (hok : zC raw = true) :
    (ze raw hok).edges.length = raw.length := by
  simp [ze]

theorem qo (raw : List (List ℕ × Bool)) (hok : zC raw = true) :
    (ze raw hok).edges.map (fun e => (e.x.map Fin.val, e.isShort)) = raw := by
  have hpos_r : 0 < raw.length := by
    by_cases h : 0 < raw.length
    · exact h
    · simp [zC, h] at hok
  have hall : ∀ (j : ℕ) (hj : j < raw.length), qw raw[j] = true := by
    intro j hj
    simp only [zC, hpos_r, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.1 raw[j] (List.getElem_mem hj)
  refine List.ext_getElem (by simp [ze]) ?_
  intro i hi _
  have hi' : i < raw.length := by simp [ze] at hi; exact hi
  simp only [ze, List.getElem_map, List.getElem_finRange]
  have hp := hall i hi'
  simp only [qw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hp
  exact Prod.ext (qi (by decide) raw[i].1 hp.1.2) rfl

theorem zU (raw : List (List ℕ × Bool)) (hok : zC raw = true) :
    (ze raw hok).edges.map (·.isShort) = raw.map (·.2) := by
  have h := congrArg (List.map Prod.snd) (qo raw hok)
  simpa [List.map_map, Function.comp_def] using h

theorem mkTrail6_shortCount (raw : List (List ℕ × Bool)) (hok : zC raw = true) :
    (ze raw hok).shortCount = (raw.filter (·.2)).length := by
  rw [SelTrail.shortCount]
  have h1 : ∀ l : List (SelSlice 6), (l.filter (·.isShort)).length = ((l.map (·.isShort)).filter id).length := by
    intro l; induction l with | nil => rfl | cons x xs ih => by_cases hx : x.isShort <;> simp [hx, ih]
  have h2 : ∀ l : List (List ℕ × Bool), (l.filter (·.2)).length = ((l.map (·.2)).filter id).length := by
    intro l; induction l with | nil => rfl | cons x xs ih => by_cases hx : x.2 <;> simp [hx, ih]
  rw [h1, h2, zU raw hok]

theorem mkTrail6_totalDelta (raw : List (List ℕ × Bool)) (hok : zC raw = true) :
    (ze raw hok).totalDelta = (raw.map (fun p => qr p.2)).sum := by
  have hmap : ((ze raw hok).edges.map (fun e => qr e.isShort)) =
      ((ze raw hok).edges.map (·.isShort)).map qr := by
    rw [List.map_map]; rfl
  rw [SelTrail.totalDelta, SelTrail.prefixDelta, List.take_length, hmap,
    zU raw hok, List.map_map]
  rfl

def qW : SelTrail 6 := ze qU (by decide)
def qV : SelTrail 6 := ze qT (by decide)

theorem trail6_0_len : qW.edges.length = 60 := by rw [qW, mkTrail6_length]; rfl
theorem trail6_1_len : qV.edges.length = 60 := by rw [qV, mkTrail6_length]; rfl

theorem trail6_0_short : qW.shortCount = 24 := by
  rw [qW, mkTrail6_shortCount]; decide
theorem trail6_1_short : qV.shortCount = 24 := by
  rw [qV, mkTrail6_shortCount]; decide

theorem zB : qW.totalDelta = -12 := by
  rw [qW, mkTrail6_totalDelta]; decide
theorem zA : qV.totalDelta = -12 := by
  rw [qV, mkTrail6_totalDelta]; decide

/-- Standard factorial base and Lehmer code on `List ℕ`. -/
def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def lehmerNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.countP (· < x) * factNat xs.length + lehmerNat xs

def zK : List (List ℕ) := rawAll6.map (fun p => p.1.rotate (p.1.idxOf 0))

def lehmerCode6 (w : List ℕ) : ℕ := lehmerNat (w.tail.map (· - 1))

def zT : List ℕ := zK.map lehmerCode6

set_option maxRecDepth 4096 in
theorem rawAll6_ok :
    rawAll6.all (fun p => qw p && p.1.any (· == 0)) = true := by
  decide

set_option maxRecDepth 4096 in
theorem rawLehmerAll_ok :
    (zT.length == 120 && nodupNat zT) = true := by
  decide

/-- Surjectivity of base slices `(trail6_0, trail6_1)` onto cyclic orders of `Fin 6`. -/
theorem base6_covers :
    ∀ r : List (Fin 6), r.length = 6 → r.Nodup →
      ∃ e ∈ qW.edges ++ qV.edges, qx r e.x := by
  have hall_len : rawAll6.length = 120 := by decide
  have hnorm_len : zK.length = 120 := by simp [zK, hall_len]
  have hleh_len : zT.length = 120 := by simp [zT, hnorm_len]
  have hleh_nd : zT.Nodup := by
    have h := rawLehmerAll_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact zo zT h.2
  have hmap_all : (qW.edges ++ qV.edges).map (fun e => (e.x.map Fin.val, e.isShort)) = rawAll6 := by
    rw [List.map_append, qW, qV, qo, qo]; rfl
  let phi : Equiv.Perm (Fin 5) → List (Fin 6) :=
    fun σ => (0 : Fin 6) :: (List.ofFn σ).map Fin.succ
  have hphi_inj : Function.Injective phi := by
    intro σ₁ σ₂ h
    have htl : (List.ofFn σ₁).map Fin.succ = (List.ofFn σ₂).map Fin.succ := by
      simpa [phi] using h
    have hof : List.ofFn σ₁ = List.ofFn σ₂ := List.map_injective_iff.mpr (@Fin.succ_injective 5) htl
    refine Equiv.ext (fun i => ?_)
    have hk := congrArg (fun l : List (Fin 5) => l.drop i.val) hof
    fin_cases i <;> simpa using congrArg List.head? hk
  have himg_phi_card : (Finset.univ.image phi).card = 120 := by
    rw [Finset.card_image_of_injective Finset.univ hphi_inj, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    decide
  let g : Fin 120 → List (Fin 6) := fun idx =>
    zk (by decide : 0 < 6) (zK[idx.val]'(by rw [hnorm_len]; exact idx.isLt))
  have hidx_spec : ∀ idx : Fin 120,
      qw (rawAll6[idx.val]'(by rw [hall_len]; exact idx.isLt)) = true ∧
        (0 : ℕ) ∈ (rawAll6[idx.val]'(by rw [hall_len]; exact idx.isLt)).1 := by
    intro idx
    have h := (List.all_eq_true.mp rawAll6_ok) _ (List.getElem_mem (by rw [hall_len]; exact idx.isLt))
    simpa [Bool.and_eq_true, beq_iff_eq] using h
  have hg_len : ∀ idx : Fin 120, (g idx).length = 6 := by
    intro idx
    have hok := (hidx_spec idx).1
    simp only [qw, Bool.and_eq_true, beq_iff_eq] at hok
    simp [g, mkFinList_length, zK, hok.1.1]
  have hg_props : ∀ idx : Fin 120,
      (g idx).Nodup ∧ (g idx)[0]'(by rw [hg_len idx]; omega) = (0 : Fin 6) ∧
        lehmerCode6 ((g idx).map Fin.val) = zT[idx.val]'(by rw [hleh_len]; exact idx.isLt) := by
    intro idx
    rcases hidx_spec idx with ⟨hok, h0mem⟩
    have hsl : ((rawAll6[idx.val]'(by rw [hall_len]; exact idx.isLt)).1.length = 6 ∧
        ∀ a ∈ (rawAll6[idx.val]'(by rw [hall_len]; exact idx.isLt)).1, a < 6) ∧
        nodupNat (rawAll6[idx.val]'(by rw [hall_len]; exact idx.isLt)).1 = true := by
      simpa [qw] using hok
    have hnorm_eq : zK[idx.val]'(by rw [hnorm_len]; exact idx.isLt) =
        (rawAll6[idx.val]'(by rw [hall_len]; exact idx.isLt)).1.rotate
          ((rawAll6[idx.val]'(by rw [hall_len]; exact idx.isLt)).1.idxOf 0) := by
      simp [zK]
    have hmem_n : ∀ a ∈ zK[idx.val]'(by rw [hnorm_len]; exact idx.isLt), a < 6 := by
      intro a ha
      rw [hnorm_eq, List.mem_rotate] at ha
      exact hsl.1.2 a ha
    have hmap_g : (g idx).map Fin.val = zK[idx.val]'(by rw [hnorm_len]; exact idx.isLt) :=
      qi (by decide) _ hmem_n
    have hnd_g : (g idx).Nodup := by
      refine List.Nodup.of_map Fin.val ?_
      rw [hmap_g, hnorm_eq, List.nodup_rotate]
      exact zo _ hsl.2
    have hidx0_lt : (rawAll6[idx.val]'(by rw [hall_len]; exact idx.isLt)).1.idxOf 0 <
        (rawAll6[idx.val]'(by rw [hall_len]; exact idx.isLt)).1.length :=
      List.idxOf_lt_length_iff.mpr h0mem
    have hhd0 : (zK[idx.val]'(by rw [hnorm_len]; exact idx.isLt))[0]'(by
        rw [hnorm_eq, List.length_rotate, hsl.1.1]; omega) = 0 := by
      have hget0 : ∀ (l₁ l₂ : List ℕ) (h : l₁ = l₂) (h1 : 0 < l₁.length) (h2 : 0 < l₂.length),
          l₁[0]'h1 = l₂[0]'h2 := by rintro l₁ l₂ rfl _ _; rfl
      rw [hget0 _ _ hnorm_eq _ (by rw [List.length_rotate, hsl.1.1]; omega), List.getElem_rotate]
      simp only [hsl.1.1, Nat.zero_add, Nat.mod_eq_of_lt (by rw [hsl.1.1] at hidx0_lt; exact hidx0_lt)]
      exact List.getElem_idxOf hidx0_lt
    refine ⟨hnd_g, ?_, ?_⟩
    · simp only [g, zk, List.getElem_map]
      ext
      have hhd_val : (zK[idx.val]'(by rw [hnorm_len]; exact idx.isLt))[0]'(by
          rw [hnorm_eq, List.length_rotate, hsl.1.1]; omega) % 6 = 0 := by
        rw [hhd0]
      exact hhd_val
    · rw [hmap_g]; simp [zT]
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ heq
    have h1 := (hg_props i₁).2.2
    have h2 := (hg_props i₂).2.2
    rw [← heq, h1] at h2
    rw [List.Nodup.getElem_inj_iff hleh_nd] at h2
    exact Fin.ext h2
  have himg_g_card : (Finset.univ.image g).card = 120 := by
    rw [Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hmem_phi : ∀ (w : List (Fin 6)) (hw_len : w.length = 6), w.Nodup →
      w[0]'(by omega) = (0 : Fin 6) → w ∈ Finset.univ.image phi := by
    intro w hw_len hw_nd hw0
    cases hw_eq : w with
    | nil => simp [hw_eq] at hw_len
    | cons hd tl =>
      have hhd : hd = 0 := by simpa [hw_eq] using hw0
      subst hhd
      have htl_len : tl.length = 5 := by simp [hw_eq] at hw_len; exact hw_len
      have htl_nd : tl.Nodup := (List.nodup_cons.mp (hw_eq ▸ hw_nd)).2
      have h0_nmem : (0 : Fin 6) ∉ tl := (List.nodup_cons.mp (hw_eq ▸ hw_nd)).1
      have htl_pos : ∀ a ∈ tl, 1 ≤ a.val := by
        intro a ha
        have hne : a ≠ 0 := fun h => h0_nmem (h ▸ ha)
        have hv : a.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      let v : List (Fin 5) := tl.map (fun a => ⟨a.val - 1, by have := a.isLt; omega⟩)
      have hv_len : v.length = 5 := by simp [v, htl_len]
      have hv_map : v.map Fin.succ = tl := by
        simp only [v, List.map_map]
        conv_rhs => rw [← List.map_id' tl]
        exact List.map_congr_left (fun a ha => by
          have hp := htl_pos a ha
          ext; simp; omega)
      have hv_nd : v.Nodup := List.Nodup.of_map Fin.succ (hv_map ▸ htl_nd)
      let f : Fin 5 → Fin 5 := fun i => v[i.val]'(by rw [hv_len]; exact i.isLt)
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ heq
        have hget : v[i₁.val]'(by rw [hv_len]; exact i₁.isLt) = v[i₂.val]'(by rw [hv_len]; exact i₂.isLt) := heq
        rw [List.Nodup.getElem_inj_iff hv_nd] at hget
        exact Fin.ext hget
      have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
      let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f hf_bij
      refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
      have hof : List.ofFn σ = v := by
        refine List.ext_getElem (by simp [hv_len]) ?_
        intro i hi _
        rw [List.getElem_ofFn]; rfl
      dsimp only [phi]
      rw [hof, hv_map]
  have hsub : Finset.univ.image g ⊆ Finset.univ.image phi := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨idx, _, rfl⟩
    have hgi := hg_props idx
    exact hmem_phi (g idx) (hg_len idx) hgi.1 hgi.2.1
  have himg_eq : Finset.univ.image g = Finset.univ.image phi :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro r hr_len hr_nd
  have hr_set : r.toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup hr_nd, hr_len, Fintype.card_fin]
  have h0_mem : (0 : Fin 6) ∈ r := by
    rw [← List.mem_toFinset, hr_set]; exact Finset.mem_univ _
  set idx_r := r.idxOf (0 : Fin 6)
  have hidx_r_lt : idx_r < 6 := by rw [← hr_len]; exact List.idxOf_lt_length_iff.mpr h0_mem
  set r0 := r.rotate idx_r
  have hr0_len : r0.length = 6 := by simp [r0, hr_len]
  have hr0_nd : r0.Nodup := List.nodup_rotate.mpr hr_nd
  have hr0_hd : r0[0]'(by omega) = (0 : Fin 6) := by
    simp only [r0, List.getElem_rotate, hr_len, Nat.zero_add, Nat.mod_eq_of_lt hidx_r_lt]
    exact List.getElem_idxOf (by rw [hr_len]; exact hidx_r_lt)
  have hr0_mem_phi : r0 ∈ Finset.univ.image phi := hmem_phi r0 hr0_len hr0_nd hr0_hd
  rw [← himg_eq] at hr0_mem_phi
  rcases Finset.mem_image.mp hr0_mem_phi with ⟨idx, _, hidx_eq⟩
  have h_all_len : (qW.edges ++ qV.edges).length = 120 := by
    have h1 := congrArg List.length hmap_all
    rw [List.length_map, hall_len] at h1
    exact h1
  have hidx_es : idx.val < (qW.edges ++ qV.edges).length := by omega
  have hidx_raw : idx.val < rawAll6.length := by rw [hall_len]; exact idx.isLt
  let e := (qW.edges ++ qV.edges)[idx.val]'hidx_es
  have he_mem : e ∈ qW.edges ++ qV.edges := List.getElem_mem hidx_es
  have he_map : (e.x.map Fin.val, e.isShort) = rawAll6[idx.val]'hidx_raw := by
    have hget := congrArg (fun l => l[idx.val]?) hmap_all
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx_es,
      List.getElem?_eq_getElem hidx_raw, Option.map_some, Option.some.injEq] at hget
    exact hget
  have hgx : g idx = e.x.rotate ((rawAll6[idx.val]'hidx_raw).1.idxOf 0) := by
    refine qu ?_
    have hex_val : e.x.map Fin.val = (rawAll6[idx.val]'hidx_raw).1 := congrArg Prod.fst he_map
    have hnorm_eq : zK[idx.val]'(by rw [hnorm_len]; exact idx.isLt) =
        (rawAll6[idx.val]'hidx_raw).1.rotate ((rawAll6[idx.val]'hidx_raw).1.idxOf 0) := by
      simp [zK]
    have hmem_n : ∀ a ∈ zK[idx.val]'(by rw [hnorm_len]; exact idx.isLt), a < 6 := by
      intro a ha
      rw [hnorm_eq, List.mem_rotate, ← hex_val] at ha
      rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
      exact b.isLt
    have h1 : (g idx).map Fin.val = zK[idx.val]'(by rw [hnorm_len]; exact idx.isLt) :=
      qi (by decide) _ hmem_n
    rw [h1, hnorm_eq, List.map_rotate, hex_val]
  rcases qp r idx_r (by omega) with ⟨rb, hrb⟩
  have hr_eq : r = e.x.rotate ((rawAll6[idx.val]'hidx_raw).1.idxOf 0 + rb) := by
    rw [← hrb]
    change r0.rotate rb = _
    rw [← hidx_eq, hgx, List.rotate_rotate]
  refine ⟨e, he_mem, ((rawAll6[idx.val]'hidx_raw).1.idxOf 0 + rb) % e.x.length, Nat.mod_lt _ (by rw [e.hlen]; omega), ?_⟩
  rw [hr_eq, List.rotate_mod]

/-- Pure `ℕ` mirror of `posAt`. -/
def rawPosAt (h : ℕ) (raw : List (List ℕ × Bool)) (a j : ℕ) : ℕ :=
  (raw.take j).foldl (fun q p => stepPos h q p.2) (a % h)

theorem zn {m : ℕ} (T : SelTrail m) (raw : List (List ℕ × Bool))
    (hshort : T.edges.map (·.isShort) = raw.map (·.2)) (a j : ℕ) :
    posAt T a j = rawPosAt (m - 1) raw a j := by
  simp only [posAt, rawPosAt]
  have htake : (T.edges.take j).map (·.isShort) = (raw.take j).map (fun p : List ℕ × Bool => p.2) := by
    rw [List.map_take, List.map_take, hshort]
  have hfold : ∀ {α β : Type} (l₁ : List α) (l₂ : List β) (f₁ : α → Bool) (f₂ : β → Bool)
      (st : ℕ → Bool → ℕ) (init : ℕ),
      l₁.map f₁ = l₂.map f₂ →
      l₁.foldl (fun q x => st q (f₁ x)) init = l₂.foldl (fun q y => st q (f₂ y)) init := by
    intro α β l₁ l₂ f₁ f₂ st init hmap
    induction l₁ generalizing l₂ init with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hmap
    | cons x xs ih =>
      cases l₂ with
      | nil => simp at hmap
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        simp only [List.foldl_cons, hmap.1]
        exact ih ys _ hmap.2
  exact hfold (T.edges.take j) (raw.take j) (fun e : SelSlice m => e.isShort) (fun p : List ℕ × Bool => p.2) (stepPos (m - 1)) (a % (m - 1)) htake

theorem repeatTrail_map_isShort {m : ℕ} (T : SelTrail m) (laps : ℕ) (hlaps : 1 ≤ laps)
    (raw : List (List ℕ × Bool)) (hshort : T.edges.map (·.isShort) = raw.map (·.2)) :
    (qK T laps hlaps).edges.map (·.isShort) =
      ((List.replicate laps raw).flatten).map (·.2) := by
  simp only [qK, List.map_flatten, List.map_replicate, hshort]

theorem anchorVertex6_map_val (T : SelTrail 6) (raw : List (List ℕ × Bool))
    (hraw : T.edges.map (fun e => (e.x.map Fin.val, e.isShort)) = raw)
    (c j : ℕ) (hj : j < T.edges.length) :
    (qM T c j hj).map Fin.val =
      qA (((raw[j]'(by rw [← hraw]; simp [hj])).1.take 4).map (· + 2))
        (rawPosAt 5 raw c j) 1 := by
  have hshort : T.edges.map (·.isShort) = raw.map (·.2) := by
    have h := congrArg (List.map Prod.snd) hraw
    simpa [List.map_map, Function.comp_def] using h
  have hj_r : j < raw.length := by rw [← hraw, List.length_map]; exact hj
  have hx_val : T.edges[j].x.map Fin.val = raw[j].1 := by
    have h := congrArg (fun l => l[j]?) hraw
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj_r,
      Option.map_some, Option.some.injEq] at h
    exact congrArg Prod.fst h
  simp only [qM, zi]
  rw [zn T raw hshort c j]
  have hhead_val : ((selHead T.edges[j]).map embed).map Fin.val =
      ((raw[j]'hj_r).1.take 4).map (· + 2) := by
    simp only [selHead, show 6 - 2 = 4 from rfl, List.map_take, List.map_map, ← hx_val]
    congr 1
  rw [hhead_val]
  rfl

set_option maxRecDepth 4096 in
theorem case_8_wit0 :
    (rawCyc8.rotate 0) =
      qA (((qU[6]!).1.take 4).map (· + 2))
        (rawPosAt 5 (List.replicate 5 qU).flatten 0 (0 * qU.length + 6)) 1 := by
  decide

set_option maxRecDepth 4096 in
theorem case_8_wit1 :
    (rawCyc8.rotate 2) =
      qA (((qT[9]!).1.take 4).map (· + 2))
        (rawPosAt 5 (List.replicate 5 qT).flatten 0 (3 * qT.length + 9)) 1 := by
  decide

/-- Sub-Egan superpermutation construction for `n = 8`. -/
theorem case_8 :
    ∃ s : List (Fin 8),
      OMA.S_wp_superpermutation.IsSuperpermutation s ∧
      s.length < OMA.S_wp_superpermutation.eganBound 8 := by
  let C0 := qe qW zB
  let C1 := qe qV zA
  let cyc8 : List (Fin 8) := zk (by decide : 0 < 8) rawCyc8
  have hcyc8_len : cyc8.length = 5 := by simp [cyc8, mkFinList_length, rawCyc8]
  have hcyc8_map : cyc8.map Fin.val = rawCyc8 :=
    qi (by decide) rawCyc8 (by decide)
  have hcycs : ∀ c ∈ [cyc8], c.length = 5 := by
    intro c hc; simp at hc; subst hc; exact hcyc8_len
  have hhits : ∀ C ∈ [C0, C1], ∃ ci : Fin ([cyc8].length), ∃ r : Fin 5,
      ([cyc8][ci.val]).rotate r.val ∈ C.edges.map (·.src) := by
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
      have hj : 6 < qW.edges.length := by rw [trail6_0_len]; decide
      have hmem := zV qW zB ⟨0, by decide⟩ ⟨6, hj⟩
      have heq : cyc8.rotate 0 = qA ((selHead qW.edges[6]).map embed)
          (posAt (qK qW 5 (by decide)) 0 (0 * qW.edges.length + 6)) 1 := by
        refine qu ?_
        have hraw0 : qW.edges.map (fun e => (e.x.map Fin.val, e.isShort)) = qU :=
          qo qU _
        have hshort0 : qW.edges.map (·.isShort) = qU.map (·.2) :=
          zU qU _
        have hshort5 := repeatTrail_map_isShort qW 5 (by decide) qU hshort0
        have hx6 : qW.edges[6].x.map Fin.val = qU[6]!.1 := by
          have h := congrArg (fun l => l[6]?) hraw0
          simp only [List.getElem?_map, List.getElem?_eq_getElem hj] at h
          have h6r : 6 < qU.length := by decide
          rw [List.getElem?_eq_getElem h6r] at h
          have h6eq := Option.some.inj h
          rw [getElem!_pos qU 6 h6r]
          exact congrArg Prod.fst h6eq
        have hanc_val : (qA ((selHead qW.edges[6]).map embed)
            (posAt (qK qW 5 (by decide)) 0 (0 * qW.edges.length + 6)) (1 : Fin 8)).map Fin.val =
            qA (((qU[6]!).1.take 4).map (· + 2))
              (rawPosAt 5 (List.replicate 5 qU).flatten 0 (0 * qU.length + 6)) 1 := by
          rw [zi, zn _ _ hshort5, trail6_0_len]
          have hmap_head : ((selHead qW.edges[6]).map embed).map Fin.val =
              ((qU[6]!).1.take 4).map (· + 2) := by
            simp only [selHead, show 6 - 2 = 4 from rfl, List.map_take, List.map_map, ← hx6]
            congr 1
          have hlen60 : (60 : ℕ) = qU.length := rfl
          have hsub6 : (6 - 1 : ℕ) = 5 := rfl
          have hone8 : ((1 : Fin 8).val : ℕ) = 1 := rfl
          rw [hmap_head, hsub6, hlen60, hone8]
        rw [List.map_rotate, hcyc8_map, hanc_val]
        exact case_8_wit0
      simp only [List.getElem_cons_zero]
      rw [heq]
      exact hmem
    · refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ?_⟩
      have hj : 9 < qV.edges.length := by rw [trail6_1_len]; decide
      have hmem := zV qV zA ⟨3, by decide⟩ ⟨9, hj⟩
      have heq : cyc8.rotate 2 = qA ((selHead qV.edges[9]).map embed)
          (posAt (qK qV 5 (by decide)) 0 (3 * qV.edges.length + 9)) 1 := by
        refine qu ?_
        have hraw1 : qV.edges.map (fun e => (e.x.map Fin.val, e.isShort)) = qT :=
          qo qT _
        have hshort1 : qV.edges.map (·.isShort) = qT.map (·.2) :=
          zU qT _
        have hshort5 := repeatTrail_map_isShort qV 5 (by decide) qT hshort1
        have hx9 : qV.edges[9].x.map Fin.val = qT[9]!.1 := by
          have h := congrArg (fun l => l[9]?) hraw1
          simp only [List.getElem?_map, List.getElem?_eq_getElem hj] at h
          have h9r : 9 < qT.length := by decide
          rw [List.getElem?_eq_getElem h9r] at h
          have h9eq := Option.some.inj h
          rw [getElem!_pos qT 9 h9r]
          exact congrArg Prod.fst h9eq
        have hanc_val : (qA ((selHead qV.edges[9]).map embed)
            (posAt (qK qV 5 (by decide)) 0 (3 * qV.edges.length + 9)) (1 : Fin 8)).map Fin.val =
            qA (((qT[9]!).1.take 4).map (· + 2))
              (rawPosAt 5 (List.replicate 5 qT).flatten 0 (3 * qT.length + 9)) 1 := by
          rw [zi, zn _ _ hshort5, trail6_1_len]
          have hmap_head : ((selHead qV.edges[9]).map embed).map Fin.val =
              ((qT[9]!).1.take 4).map (· + 2) := by
            simp only [selHead, show 6 - 2 = 4 from rfl, List.map_take, List.map_map, ← hx9]
            congr 1
          have hlen60 : (60 : ℕ) = qT.length := rfl
          have hsub6 : (6 - 1 : ℕ) = 5 := rfl
          have hone8 : ((1 : Fin 8).val : ℕ) = 1 := rfl
          rw [hmap_head, hsub6, hlen60, hone8]
        rw [List.map_rotate, hcyc8_map, hanc_val]
        exact case_8_wit1
      simp only [List.getElem_cons_zero]
      rw [heq]
      exact hmem
  rcases assembleFromTrails (by decide : 1 ≤ 5) [C0, C1] [cyc8] hcycs hhits with ⟨word, hword_in, hword_len⟩
  refine ⟨word, ?_, ?_⟩
  · refine complete_covers 6 (by decide) word (qW.edges ++ qV.edges) base6_covers ?_
    intro e he p edge hedge
    rcases List.mem_append.mp he with h0 | h1
    · rcases List.mem_iff_getElem.mp h0 with ⟨j, hj, rfl⟩
      exact hword_in C0 (by simp) edge (qs qW zB ⟨j, hj⟩ p edge hedge)
    · rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, rfl⟩
      exact hword_in C1 (by simp) edge (qs qV zA ⟨j, hj⟩ p edge hedge)
  · have hlen0 : qF C0.edges = 23088 :=
      zh qW trail6_0_len trail6_0_short zB
    have hlen1 : qF C1.edges = 23088 :=
      zh qV trail6_1_len trail6_1_short zA
    have hegan8 : OMA.S_wp_superpermutation.eganBound 8 = 46205 := by
      unfold OMA.S_wp_superpermutation.eganBound
      decide
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, Nat.zero_add, hlen0, hlen1] at hword_len
    omega

/-- Pure `ℕ` mirrors of `transportSliceBlock 6` and `transportTrailCoprime5`. -/
def rawTransportBlock6 (e : List ℕ × Bool) (p : ℕ) : List (List ℕ × Bool) :=
  if e.2 = false then
    if p = 0 then [(qA e.1 0 6, false), (qA e.1 5 6, false)]
    else [(qA e.1 p 6, false)]
  else
    if p = 4 then [(qA e.1 4 6, true), ((qA e.1 5 6).rotate 6, true)]
    else [(qA e.1 p 6, true)]

def zv : List (List ℕ × Bool) → ℕ → List (List ℕ × Bool)
  | [], _ => []
  | e :: es, p =>
      let p' := p % 5
      rawTransportBlock6 e p' ++ zv es (stepPos 5 p' e.2)

def rawT7 (raw : List (List ℕ × Bool)) : List (List ℕ × Bool) :=
  zv (List.replicate 5 raw).flatten 0

theorem transportSliceBlock6_map_raw (e : SelSlice 6) (p : Fin 5) :
    (qB 6 (by decide) e p).map (fun f => (f.x.map Fin.val, f.isShort)) =
      rawTransportBlock6 (e.x.map Fin.val, e.isShort) p.val := by
  have hcast : ∀ (l : List (Fin 6)) (q : ℕ),
      (qA (l.map Fin.castSucc) q (Fin.last 6)).map Fin.val =
        qA (l.map Fin.val) q 6 := by
    intro l q
    simp only [zi, List.map_map]
    congr 1
  unfold qB rawTransportBlock6
  by_cases hs : e.isShort = false
  · simp only [hs, ↓reduceIte]
    by_cases hp0 : p.val = 0
    · simp only [hp0, ↓reduceIte, List.map_cons, List.map_nil, hcast]
    · simp only [hp0, ↓reduceIte, List.map_cons, List.map_nil, hcast]
  · have hs' : e.isShort = true := Bool.eq_true_of_not_eq_false hs
    simp only [hs', Bool.true_eq_false, ↓reduceIte]
    by_cases hpm : p.val = 4
    · simp only [hpm, ↓reduceIte, List.map_cons, List.map_nil, hcast, List.map_rotate]
    · simp only [hpm, ↓reduceIte, List.map_cons, List.map_nil, hcast]

theorem transportEdgesAux6_map_raw (es : List (SelSlice 6)) (raw : List (List ℕ × Bool))
    (hraw : es.map (fun e => (e.x.map Fin.val, e.isShort)) = raw) (q : ℕ) :
    (qC 6 (by decide) es q).map (fun f => (f.x.map Fin.val, f.isShort)) =
      zv raw q := by
  induction es generalizing raw q with
  | nil =>
    cases raw with
    | nil => rfl
    | cons _ _ => simp at hraw
  | cons e es ih =>
    cases raw with
    | nil => simp at hraw
    | cons r rs =>
      simp only [List.map_cons, List.cons.injEq] at hraw
      simp only [qC, zv, List.map_append]
      congr 1
      · rw [transportSliceBlock6_map_raw, hraw.1]
      · have hs_eq : e.isShort = r.2 := congrArg Prod.snd hraw.1
        simp only [show 6 - 1 = 5 from rfl, hs_eq]
        exact ih rs hraw.2 (stepPos 5 (q % 5) r.2)

theorem zb (T : SelTrail 6) (hdelta : T.totalDelta = -12)
    (raw : List (List ℕ × Bool)) (hraw : T.edges.map (fun e => (e.x.map Fin.val, e.isShort)) = raw) :
    (qa T hdelta).edges.map (fun f => (f.x.map Fin.val, f.isShort)) = rawT7 raw := by
  change (qC 6 (by decide) (qK T 5 (by decide)).edges 0).map
      (fun f => (f.x.map Fin.val, f.isShort)) = rawT7 raw
  refine transportEdgesAux6_map_raw _ _ ?_ 0
  simp only [qK, List.map_flatten, List.map_replicate, hraw]

def checkWit9 (raw : List (List ℕ × Bool)) (c ci r j : ℕ) : Bool :=
  raw.length == 360 && j < 360 && ci < 3 &&
    ((zF[ci]!).rotate r ==
      qA (((raw[j]!).1.take 5).map (· + 2)) (rawPosAt 6 raw c j) 1)

set_option maxRecDepth 4096 in
theorem wits9_ok_0 :
    (let raw := rawT7 qU
     (List.finRange 6).all (fun c =>
       let w := wits9[c.val]!
       checkWit9 raw c.val w.1 w.2.1 w.2.2)) = true := by
  decide

set_option maxRecDepth 4096 in
theorem wits9_ok_1 :
    (let raw := rawT7 qT
     (List.finRange 6).all (fun c =>
       let w := wits9[6 + c.val]!
       checkWit9 raw c.val w.1 w.2.1 w.2.2)) = true := by
  decide

theorem rawCycs9_ok :
    zF.all (fun a => a.length == 6 && a.all (· < 9)) = true := by
  decide

/-- Base inductive state at `m = 7` (`n = 9`). -/
def baseState7 : GoodState 7 :=
  let T7_0 := qa qW zB
  let T7_1 := qa qV zA
  let cycs9 : List (List (Fin 9)) := zF.map (zk (by decide : 0 < 9))
  have hlen7_0 : T7_0.edges.length = 360 := by
    dsimp [T7_0]; rw [zg, trail6_0_len]
  have hlen7_1 : T7_1.edges.length = 360 := by
    dsimp [T7_1]; rw [zg, trail6_1_len]
  have hshort7_0 : T7_0.shortCount = 144 := by
    dsimp [T7_0]; rw [zO, trail6_0_short]
  have hshort7_1 : T7_1.shortCount = 144 := by
    dsimp [T7_1]; rw [zO, trail6_1_short]
  have hdel7_0 : T7_0.totalDelta = -72 := by
    dsimp [T7_0]; rw [zN, zB]; norm_num
  have hdel7_1 : T7_1.totalDelta = -72 := by
    dsimp [T7_1]; rw [zN, zA]; norm_num
  have hcycs_len_raw : ∀ a ∈ zF, a.length = 6 ∧ ∀ x ∈ a, x < 9 := by
    intro a ha
    have h := (List.all_eq_true.mp rawCycs9_ok) a ha
    simpa [Bool.and_eq_true, beq_iff_eq] using h
  { hm := le_refl 7
    trails := [T7_0, T7_1]
    div_inv := by
      intro T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · exact ⟨-12, by rw [hdel7_0]; norm_num⟩
      · exact ⟨-12, by rw [hdel7_1]; norm_num⟩
    total_slices := by
      simp [hlen7_0, hlen7_1]
      decide
    total_short := by
      simp [hshort7_0, hshort7_1]
      decide
    covers := by
      intro r hr_len hr_nd
      rcases transport_covers_cyclic 6 (by decide) (qW.edges ++ qV.edges) base6_covers r hr_len hr_nd
        with ⟨e, he_S, p, f, hf_blk, hord⟩
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      rcases List.mem_append.mp he_S with h0 | h1
      · rcases List.mem_iff_getElem.mp h0 with ⟨j, hj, rfl⟩
        exact ⟨f, List.mem_append_left _ (qj qW zB ⟨j, hj⟩ p f hf_blk), hord⟩
      · rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, rfl⟩
        exact ⟨f, List.mem_append_right _ (qj qV zA ⟨j, hj⟩ p f hf_blk), hord⟩
    cycles := cycs9
    cycles_len := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
      rw [mkFinList_length]
      exact (hcycs_len_raw a ha).1
    cycles_count := by
      simp [cycs9, zF]
      decide
    hits_all := by
      intro ti c
      have hcycs_len : cycs9.length = 3 := by simp [cycs9, zF]
      have hmap_anc : ∀ (T : SelTrail 7) (raw : List (List ℕ × Bool))
          (hraw : T.edges.map (fun e => (e.x.map Fin.val, e.isShort)) = raw)
          (c' j : ℕ) (hj : j < T.edges.length),
          (qM T c' j hj).map Fin.val =
            qA (((raw[j]'(by rw [← hraw]; simp [hj])).1.take 5).map (· + 2))
              (rawPosAt 6 raw c' j) 1 := by
        intro T raw hraw c' j hj
        have hshort : T.edges.map (·.isShort) = raw.map (·.2) := by
          have h := congrArg (List.map Prod.snd) hraw
          simpa [List.map_map, Function.comp_def] using h
        have hj_r : j < raw.length := by rw [← hraw, List.length_map]; exact hj
        have hx_val : T.edges[j].x.map Fin.val = raw[j].1 := by
          have h := congrArg (fun l => l[j]?) hraw
          simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj_r,
            Option.map_some, Option.some.injEq] at h
          exact congrArg Prod.fst h
        simp only [qM, zi]
        rw [zn T raw hshort c' j]
        have hhead_val : ((selHead T.edges[j]).map embed).map Fin.val =
            ((raw[j]'hj_r).1.take 5).map (· + 2) := by
          simp only [selHead, show 7 - 2 = 5 from rfl, List.map_take, List.map_map, ← hx_val]
          congr 1
        rw [hhead_val]
        rfl
      have check_branch : ∀ (T : SelTrail 7) (raw : List (List ℕ × Bool))
          (hraw : T.edges.map (fun e => (e.x.map Fin.val, e.isShort)) = raw)
          (w : ℕ × ℕ × ℕ) (hw : checkWit9 raw c.val w.1 w.2.1 w.2.2 = true) (hlenT : T.edges.length = 360),
          ∃ ci : Fin cycs9.length, ∃ r : Fin 6, ∃ j : Fin T.edges.length,
            (cycs9[ci.val]).rotate r.val = qM T c.val j.val j.isLt := by
        intro T raw hraw w hw hlenT
        simp only [checkWit9, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
        rcases hw with ⟨⟨⟨hraw_len, hj_360⟩, hci_3⟩, heq⟩
        have hci_cycs : w.1 < cycs9.length := by rw [hcycs_len]; exact hci_3
        have hj_T : w.2.2 < T.edges.length := by omega
        have hj_raw : w.2.2 < raw.length := by omega
        have hci_raw : w.1 < zF.length := by simp [zF]; exact hci_3
        refine ⟨⟨w.1, hci_cycs⟩, ⟨w.2.1 % 6, Nat.mod_lt _ (by decide)⟩, ⟨w.2.2, hj_T⟩, ?_⟩
        refine qu ?_
        have hcyc_map : (cycs9[w.1]'hci_cycs).map Fin.val = zF[w.1]'hci_raw := by
          simp only [cycs9, List.getElem_map]
          exact qi (by decide) _ (hcycs_len_raw _ (List.getElem_mem hci_raw)).2
        have hcyc_len_raw : (zF[w.1]'hci_raw).length = 6 :=
          (hcycs_len_raw _ (List.getElem_mem hci_raw)).1
        have hrot_eq : (zF[w.1]'hci_raw).rotate (w.2.1 % 6) =
            (zF[w.1]'hci_raw).rotate w.2.1 := by
          conv_lhs => rw [← hcyc_len_raw]
          exact List.rotate_mod _ w.2.1
        have hci_get! : zF[w.1]! = zF[w.1]'hci_raw := getElem!_pos zF _ hci_raw
        have hj_get! : raw[w.2.2]! = raw[w.2.2]'hj_raw := getElem!_pos raw _ hj_raw
        rw [List.map_rotate, hcyc_map, hmap_anc T raw hraw c.val w.2.2 hj_T]
        change (zF[w.1]'hci_raw).rotate (w.2.1 % 6) =
          qA (((raw[w.2.2]'hj_raw).1.take 5).map (· + 2)) (rawPosAt 6 raw c.val w.2.2) 1
        rw [hrot_eq, ← hci_get!, ← hj_get!]
        exact heq
      have hti : ti.val = 0 ∨ ti.val = 1 := by have := ti.isLt; simp at this; omega
      rcases hti with h0 | h1
      · have heqT : ([T7_0, T7_1] : List (SelTrail 7))[ti.val] = T7_0 := by
          simp [h0]
        have hraw0 := zb qW zB qU (qo qU _)
        have hw0 : checkWit9 (rawT7 qU) c.val (wits9[c.val]!).1 (wits9[c.val]!).2.1 (wits9[c.val]!).2.2 = true :=
          (List.all_eq_true.mp wits9_ok_0) c (List.mem_finRange c)
        rcases check_branch T7_0 (rawT7 qU) hraw0 wits9[c.val]! hw0 hlen7_0 with ⟨ci, r, j, hrot⟩
        refine ⟨ci, r, ⟨j.val, by rw [heqT]; exact j.isLt⟩, ?_⟩
        rw [hrot]
        have h_anc_subst : ∀ (A B : SelTrail 7) (hAB : A = B) (k : ℕ) (hk1 : k < A.edges.length) (hk2 : k < B.edges.length),
            qM A c.val k hk1 = qM B c.val k hk2 := by
          rintro A B rfl k hk1 hk2; rfl
        exact h_anc_subst _ _ heqT.symm j.val j.isLt _
      · have heqT : ([T7_0, T7_1] : List (SelTrail 7))[ti.val] = T7_1 := by
          simp [h1]
        have hraw1 := zb qV zA qT (qo qT _)
        have hw1 : checkWit9 (rawT7 qT) c.val (wits9[6 + c.val]!).1 (wits9[6 + c.val]!).2.1 (wits9[6 + c.val]!).2.2 = true :=
          (List.all_eq_true.mp wits9_ok_1) c (List.mem_finRange c)
        rcases check_branch T7_1 (rawT7 qT) hraw1 wits9[6 + c.val]! hw1 hlen7_1 with ⟨ci, r, j, hrot⟩
        refine ⟨ci, r, ⟨j.val, by rw [heqT]; exact j.isLt⟩, ?_⟩
        rw [hrot]
        have h_anc_subst : ∀ (A B : SelTrail 7) (hAB : A = B) (k : ℕ) (hk1 : k < A.edges.length) (hk2 : k < B.edges.length),
            qM A c.val k hk1 = qM B c.val k hk2 := by
          rintro A B rfl k hk1 hk2; rfl
        exact h_anc_subst _ _ heqT.symm j.val j.isLt _ }

/-- Recursive tower of `GoodState (7 + d)` for all `n = d + 9 ≥ 9`. -/
def stateOf : (d : ℕ) → GoodState (7 + d)
  | 0 => baseState7
  | d + 1 => (stateOf d).step

/-- Main theorem: for all `n > 7`, there exists a superpermutation strictly shorter than `eganBound n`. -/
theorem main_proof :
    ∀ n : ℕ, 7 < n → ∃ s : List (Fin n),
      OMA.S_wp_superpermutation.IsSuperpermutation s ∧
      s.length < OMA.S_wp_superpermutation.eganBound n := by
  intro n hn
  rcases eq_or_lt_of_le (by omega : 8 ≤ n) with rfl | hn9
  · exact case_8
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, n = (7 + d) + 2 := ⟨n - 9, by omega⟩
    subst hd
    exact (stateOf d).toSuperperm

end OMA.P_wp_superperm_M4

theorem OMA.solution : type_of% @OMA.S_wp_superpermutation.main :=
  OMA.P_wp_superperm_M4.main_proof
