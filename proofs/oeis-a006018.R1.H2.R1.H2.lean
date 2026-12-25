import OMAReductions.R_oeis_a006018_R1_H2_R1

/-!
Tripod Nim, third exterior row. Credit to @science-prince (#272252) for
involutions, confinement and transport of the first two rows, and to
@romechenko and @ilpoli for the array and central band. See also Hennessey,
Tree and Tripod Nim, §9 (arXiv:2401.07943).

A skip is a third-row edge of length m+2. It propagates along the unused
edges of the first two rows. We index the resulting alternating strands by
an integer rank which identifies adjacent sites joined by two successive
strand edges. An odd rank change along the skip orbit would trap the lifted
rank behind two consecutive forbidden levels. Even changes, on the other
hand, force odd runs in an antiperiodic word of even half-period.
-/

open OMA.R_oeis_a006018_R1_H2_R1

namespace ThirdExterior

/-- An injection from a set into its past misses only finitely
many elements of the set. Otherwise some finite prefix loses more than B elements. -/
private lemma onto_tail (D : ℕ → Prop) (T : ℕ → ℕ) (B : ℕ)
    (step : ∀ x ≥ B, D x → T x < x ∧ D (T x))
    (inj : ∀ x ≥ B, ∀ y ≥ B, T x = T y → x = y) :
    ∃ A ≥ B, ∀ x ≥ A, D x → ∃ y ≥ B, D y ∧ T y = x := by
  classical
  let M := fun x => D x ∧ ¬ ∃ y ≥ B, D y ∧ T y = x
  let S := fun n => (Finset.range n).filter D
  let E := fun n => (Finset.range n).filter M
  have bd (n : ℕ) : (E n).card ≤ B := by
    let L := (S n).filter (B ≤ ·)
    have small : (S n) ⊆ L ∪ Finset.range B := by
      intro x hx
      simp only [L, Finset.mem_union, Finset.mem_filter, Finset.mem_range, hx, true_and]
      omega
    have cont : L.image T ∪ E n ⊆ S n := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hx, hb⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx, dx⟩ := Finset.mem_filter.mp hx
        have ht := step x hb dx
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ht.1.trans (Finset.mem_range.mp hx)), ht.2⟩
      · obtain ⟨hz, dz, _⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hz, dz⟩
    have dis : Disjoint (L.image T) (E n) := by
      apply Finset.disjoint_left.mpr
      intro z hz he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hx, hb⟩ := Finset.mem_filter.mp hx
      exact (Finset.mem_filter.mp he).2.2 ⟨x, hb, (Finset.mem_filter.mp hx).2, rfl⟩
    have hh : Set.InjOn T ↑L := by
      intro x hx y hy
      exact inj x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2
    have k := (Finset.card_le_card cont).trans ((Finset.card_le_card small).trans
      (Finset.card_union_le L (Finset.range B)))
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn hh, Finset.card_range] at k
    omega
  by_contra h
  push Not at h
  have grow (r : ℕ) : ∃ n, r ≤ (E n).card := by
    induction r with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ r ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨x, hx, dx, miss⟩ := h (B+n) (by omega)
      have lt : E n ⊂ E (x+1) := by
        refine ⟨Finset.filter_subset_filter _ (Finset.range_mono (by omega)), ?_⟩
        intro ht
        have mx : M x := by
          refine ⟨dx, ?_⟩
          rintro ⟨y, hy, dy, ey⟩
          exact miss y hy dy ey
        have mem := ht (show x ∈ E (x+1) from Finset.mem_filter.mpr ⟨by simp, mx⟩)
        have := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
        omega
      exact ⟨x+1, lt_of_le_of_lt hn (Finset.card_lt_card lt)⟩
  obtain ⟨n, hn⟩ := grow (B+1)
  exact (Nat.not_succ_le_self B) (hn.trans (bd n))

/-- A binary word read at steps of one or two. A step of two inserts the
AND of the endpoint signs when they differ or are both positive, and a
single isolated one is also allowed between two negative endpoints.
Every positive run is odd. -/
private lemma odd_word (f : ℕ → Prop) (m B : ℕ) (hm : 0 < m) (ev : m % 2 = 0)
    (flip : ∀ x ≥ B, f (x+m) ↔ ¬ f x)
    (A : ℕ → Prop) (start : A B)
    (tiles : ∀ x ≥ B, A x →
      (A (x+1) ∧ ¬ f x ∧ ¬ f (x+1)) ∨
      (A (x+2) ∧ ((f x ∨ f (x+2)) → (f (x+1) ↔ f x ∧ f (x+2))))) : False := by
  classical
  -- p x is the parity of the positive run ending just before x.
  let p : ℕ → Prop := Nat.rec False fun n b => B ≤ n ∧ f n ∧ ¬ b
  have ps (x : ℕ) (hx : B ≤ x) : p (x+1) ↔ f x ∧ ¬p x := by
    change (B ≤ x ∧ f x ∧ ¬p x) ↔ _
    simp [hx]
  have pb : ¬p B := by
    rcases B with _|B
    · exact id
    exact fun h => Nat.not_succ_le_self B h.1
  have good (z : ℕ) (hz : B+1 ≤ z) (h : f z) (hn : ¬ f (z+1)) : ¬ p z := by
    suffices ∀ n x : ℕ, B ≤ x → A x → x ≤ z → z ≤ x+n → (f x → ¬p x) → ¬p z from
      this z B le_rfl start (by omega) (by omega) (fun _ => pb)
    intro n
    induction n with
    | zero => intro x _ _ _ _ e; rw [show z=x by omega] at h ⊢; exact e h
    | succ n ih =>
      intro x hx ax hxz hnz v
      by_cases eq : x = z
      · subst x; exact v h
      rcases tiles x hx ax with ⟨an, _, fn⟩ | ⟨an, next⟩
      · exact ih _ (by omega) an (by omega) (by omega) (fun e => (fn e).elim)
      by_cases mid : z=x+1
      · subst z
        rw [ps _ hx]
        exact fun hp => hn ((next (Or.inl hp.1)).mp h).2
      apply ih (x+2) (by omega) an (by omega) (by omega)
      intro f2 bad
      obtain ⟨f1, bad⟩ := (ps _ (by omega)).mp bad
      have fx := ((next (Or.inr f2)).mp f1).1
      exact bad ((ps _ (by omega)).mpr ⟨fx, v fx⟩)
  let F := fun x => (f x ∧ p x) ∨ (¬ f x ∧ ¬ p (x+m))
  have neg (x : ℕ) (hx : B+1 ≤ x) : F (x+1) ↔ ¬ F x := by
    have f0 := flip x (by omega)
    have f1 := flip (x+1) (by omega)
    rw [show x+1+m=x+m+1 by omega] at f1
    have g0 := good x hx
    have g1 := good (x+m) (by omega)
    unfold F
    rw [ps x (by omega), show x+1+m=x+m+1 by omega, ps (x+m) (by omega)]
    by_cases u : f x <;> by_cases v : f (x+1)
    · simp [u,v]
    · simp [u,v,g0 u v,f0]
    · simp [u,v,f0,g1 (f0.mpr u) (fun e => f1.mp e v)]
    · simp [u,v,f0]
  have rep (x r : ℕ) (hx : B+1 ≤ x) : F (x+2*r) ↔ F x := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, show x+(2*r+2) = x+2*r+1+1 by omega,
        neg (x+2*r+1) (by omega), neg (x+2*r) (by omega), not_not, ih]
  have force (x : ℕ) (hx : B+1 ≤ x) (h : f x) : f (x+1) := by
    by_contra hn
    have h1 := good x hx h hn
    have h2 := flip x (by omega)
    have h3 := flip (x+1) (by omega)
    rw [show x+1+m=x+m+1 by omega] at h3
    have h4 := flip (x+m) (by omega)
    have h5 := flip (x+m+1) (by omega)
    rw [show x+m+1+m=x+m+m+1 by omega] at h5
    have h6 := good (x+m+m) (by omega) (by tauto) (by tauto)
    have e := rep x (m/2) hx
    rw [show 2*(m/2)=m by omega] at e
    unfold F at e
    simp [h,h1,h2,h6] at e
  obtain ⟨x, hx, fx⟩ : ∃ x ≥ B+1, f x := by
    by_cases u : f (B+1)
    · exact ⟨_,le_rfl,u⟩
    exact ⟨B+1+m, by omega, (flip _ (by omega)).mpr u⟩
  have all (d : ℕ) : f (x+d) := by
    induction d with
    | zero => exact fx
    | succ d ih => exact force (x+d) (by omega) ih
  exact ((flip x (by omega)).mp (all m)) fx

/-- Positive and negative long-edge origins in the second exterior row.
The coordinates used below are translated far enough along the tail. -/
private structure Band (m : ℕ) where
  hm : 0 < m
  ev : m % 2 = 0
  f : ℕ → Prop
  O : ℕ → Prop
  c : ℕ → Prop
  D : ℕ → Prop
  flip : ∀ x, f (x+m) ↔ ¬f x
  apart : ∀ x, O x → ¬O (x+(m+1))
  mark : ∀ x, (O (x+1) ∧ f (x+1)) ∨ (O (x+(2*m+1)) ∧ ¬f (x+1)) ↔ O x
  unused : ∀ x, (O x ∧ f x) ∨ (O (x+m) ∧ ¬f (x+m)) → ¬ O x ∨ ¬ O (x+m)
  along : ∀ x, ¬ O x → (c (x+(m+1)) ↔ ¬ c x)
  across : ∀ x, (O x ∧ f x) ∨ (O (x+m) ∧ ¬f (x+m)) → (c (x+m) ↔ ¬ c x)
  W : ℕ → ℕ
  move : ∀ x, ¬O x → ¬O (W x) ∧
    (W x = x+(m+1) ∨
    (O (x+(m+1)) ∧ f (x+(m+1)) ∧ W x = x+(m+1)+m) ∨
    (O (x+(m+1)) ∧ ¬f (x+(m+1)) ∧ W x = x+1))
  loop : ∀ x, ¬O x → (W^[2*m]) x = x+2*m*(m+1)
  source : ∀ x, D x → c x
  go : ∀ x, D x →
    (¬ O (x+1) ∧ D (x+1)) ∨
    (O (x+1) ∧ f (x+2) ∧ D (x+2)) ∨
    (O (x+1) ∧ ¬f (x+2) ∧ D (x+2*(m+1)))

namespace Band

variable {m : ℕ} (b : Band m)

open scoped Classical

private noncomputable def N (x : ℕ) : ℤ := if b.O x ∧ ¬ b.f x then 1 else 0
private noncomputable def P (x : ℕ) : ℤ := if b.O x ∧ b.f x then 1 else 0
private noncomputable def R : ℕ → ℤ := Nat.rec 0 fun x z => z + (1 - b.N x - b.N (x+(m+1)))
private noncomputable def K : ℤ := b.R (m+1) - b.R 0 + b.N 0 - b.P 1

private theorem rep (x : ℕ) : b.f (x+2*m) ↔ b.f x := by
  rw [show x+2*m=x+m+m by omega, b.flip, b.flip, not_not]

private theorem bit (x : ℕ) : b.N x = 0 ∨ b.N x = 1 := by
  unfold N; split <;> simp

private theorem cancel (x : ℕ) : b.P (x+1) + b.N (x+(2*m+1)) = b.P x + b.N x := by
  have e := b.mark x
  unfold N P
  rw [show x+(2*m+1)=x+1+2*m by omega, eq_iff_iff.mpr (b.rep (x+1))]
  rw [show x+(2*m+1)=x+1+2*m by omega] at e
  split_ifs <;> grind only

private theorem rs (x : ℕ) : b.R (x+1) = b.R x + (1 - b.N x - b.N (x+(m+1))) := rfl

private theorem rl (x : ℕ) : b.R (x+(m+1)) = b.R x + b.K + b.P (x+1) - b.N x := by
  induction x with
  | zero => simp [K]; ring
  | succ x ih =>
    have h := b.cancel (x+1)
    rw [show x+1+(2*m+1)=x+(m+1)+(m+1) by omega] at h
    rw [show x.succ+(m+1)=x+(m+1)+1 by omega, b.rs (x+(m+1)), b.rs x, ih]
    omega

private theorem skip (x : ℕ) (h : ¬ b.O x) : b.R (x+(m+1)) = b.R x + b.K := by
  have bad : ¬(b.O (x+1) ∧ b.f (x+1)) := fun g => h ((b.mark x).mp (.inl g))
  rw [b.rl]; simp [N,P,h,bad]

private theorem advance (x : ℕ) (h : b.O x ∧ b.f x) : b.R (x+m) = b.R x + b.K := by
  have no := (b.unused x (.inl h)).resolve_left (not_not.mpr h.1)
  have z := b.cancel x
  have a := b.rl x
  rw [←Nat.add_assoc, b.rs (x+m)] at a
  rw [show x+m+(m+1)=x+(2*m+1) by omega] at a
  have l : b.N (x+m)=0 := by simp [N,no]
  have n : b.N x=0 := by simp [N,h.2]
  have p : b.P x=1 := by simp [P,h.1,h.2]
  omega

private theorem reverse_short (x : ℕ) (h : b.O (x+m) ∧ ¬b.f (x+m)) :
    b.R (x+m)=b.R x+b.K := by
  have no := (b.unused x (.inr h)).resolve_right (not_not.mpr h.1)
  have s := b.skip x no
  rw [←Nat.add_assoc, b.rs (x+m)] at s
  have n : b.N (x+m)=1 := by simp [N,h.1,h.2]
  have a : b.N (x+m+(m+1))=0 := by simp [N,b.apart _ h.1]
  omega

private theorem delta (x : ℕ) : b.N x + b.N (x+(m+1)) ≤ 1 := by
  have := b.apart x
  unfold N; split_ifs <;> grind only

private theorem mono : Monotone b.R := by
  apply monotone_nat_of_le_succ
  intro x
  rw [b.rs]; have := b.delta x; omega

private theorem tie (x : ℕ) (hx : m ≤ x) (e : b.R (x+1) = b.R x) :
    b.c (x+1) ↔ b.c x := by
  rw [b.rs] at e
  by_cases a : b.O x ∧ ¬b.f x
  · obtain ⟨j, rfl⟩ : ∃ j, x=j+m := ⟨x-m, by omega⟩
    have u := (b.unused j (.inr a)).resolve_right (not_not.mpr a.1)
    rw [Nat.add_assoc, b.along j u, b.across j (.inr a)]
  · have n : b.N x = 0 := by simp [N,a]
    have h : b.N (x+(m+1)) = 1 := by omega
    have g : b.O (x+1+m) ∧ ¬b.f (x+1+m) := by
      rw [show x+1+m=x+(m+1) by omega]
      simpa [N] using h
    have u : ¬ b.O x := fun o => b.apart x o (by rw [show x+(m+1)=x+1+m by omega]; exact g.1)
    have t := b.across (x+1) (.inr g)
    rw [show x+1+m=x+(m+1) by omega, b.along x u] at t
    exact (not_iff_not.mp t).symm

private theorem eq_color (x y : ℕ) (hx : m ≤ x) (hy : m ≤ y) (e : b.R x = b.R y) :
    b.c x ↔ b.c y := by
  wlog h : x ≤ y generalizing x y
  · exact (this y x hy hx e.symm (by omega)).symm
  induction y, h using Nat.le_induction with
  | base => rfl
  | succ y h ih =>
    have e1 := b.mono h
    have e2 : b.R y ≤ b.R (y+1) := b.mono (Nat.le_succ y)
    exact (ih (by omega) (by omega)).trans (b.tie y (by omega) (by omega)).symm

private theorem mate (x : ℕ) (hx : m ≤ x) :
    ∃ y ≥ m, b.R y = b.R x + b.K ∧ (b.c y ↔ ¬ b.c x) := by
  have move (n : ℕ) (hn : ¬ b.O (x+n)) :
      ∃ y ≥ m, b.R y = b.R x + b.K ∧ (b.c y ↔ ¬ b.c x) := by
    induction n generalizing x with
    | zero => exact ⟨x+(m+1), by omega, b.skip x hn, b.along x hn⟩
    | succ n ih =>
      by_cases a : b.O x ∧ ¬b.f x
      · have h : b.R (x+1) = b.R x := by
          rw [b.rs]; simp [N, a.1, a.2, b.apart x a.1]
        rw [show x+n.succ=x+1+n by omega] at hn
        obtain ⟨y, hy, eq, c⟩ := ih (x+1) (by omega) hn
        exact ⟨y, hy, by omega, c.trans (not_congr (b.tie x hx h))⟩
      by_cases o : b.O x
      · have u : b.O x ∧ b.f x := ⟨o, by by_contra g; exact a ⟨o,g⟩⟩
        exact ⟨x+m, by omega, b.advance x u, b.across x (.inl u)⟩
      exact ⟨x+(m+1), by omega, b.skip x o, b.along x o⟩
  by_cases o : b.O x
  · exact move _ (b.apart x o)
  exact move 0 o

private theorem pos : 0 < b.K := by
  obtain ⟨y, hy, e, h⟩ := b.mate m le_rfl
  have := b.mono hy
  by_contra hn
  have eq := b.eq_color y m hy le_rfl (by omega)
  exact (iff_not_self (eq.symm.trans h))

private theorem separated (x y : ℕ) (hx : m ≤ x) (hy : m ≤ y)
    (n : ℕ) (e : b.R y = b.R x + n*b.K) :
    b.c y ↔ if n % 2 = 0 then b.c x else ¬b.c x := by
  induction n generalizing x with
  | zero => simpa using b.eq_color y x hy hx (by simpa using e)
  | succ n ih =>
    obtain ⟨w, hw, rw, cw⟩ := b.mate x hx
    rw [Nat.cast_succ, add_mul, one_mul] at e
    rw [ih w hw (by omega), cw]
    split_ifs <;> simp_all only [not_not] <;> omega

/-- On a contracted strand, moves of sizes 1, m+1, 2m+1 give rank
increments 0, K, 2K respectively. -/
private theorem circuit (x : ℕ) (hx : ¬b.O x) (n : ℕ) :
    ¬b.O ((b.W^[n]) x) ∧
    (m:ℤ) * (b.R ((b.W^[n]) x) - b.R x) =
      b.K * ((((b.W^[n]) x:ℕ):ℤ) - x - n) := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    let z := (b.W^[n]) x
    obtain ⟨a, e⟩ := ih
    obtain ⟨h, mv⟩ := b.move z a
    refine ⟨h, ?_⟩
    have gain : (m:ℤ) * (b.R (b.W z) - b.R z) = b.K * ((b.W z:ℤ) - z - 1) := by
      have hz := b.skip z a
      rcases mv with g | ⟨o, f, g⟩ | ⟨o, f, g⟩
      · rw [g, hz]; push_cast; ring
      · rw [g, b.advance _ ⟨o, f⟩, hz]; push_cast; ring
      · have r := b.reverse_short (z+1) (by rw [show z+1+m=z+(m+1) by omega]; exact ⟨o, f⟩)
        rw [show z+1+m=z+(m+1) by omega] at r
        rw [g, show b.R (z+1)=b.R z by omega]; push_cast; ring
    unfold z at gain
    linarith only [e, gain]

private theorem lap (x : ℕ) (hx : ¬b.O x) (n : ℕ) :
    ¬ b.O (x+2*m*(m+1)*n) ∧
    b.R (x+2*m*(m+1)*n) = b.R x + (2*m*n:ℕ)*b.K := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    obtain ⟨a, e⟩ := ih
    have t := b.circuit _ a (2*m)
    rw [b.loop _ a] at t
    rw [Nat.mul_succ (2*m*(m+1)), ← Nat.add_assoc]
    refine ⟨t.1, ?_⟩
    apply mul_left_cancel₀ (show (m:ℤ) ≠ 0 by have := b.hm; omega)
    have g := t.2
    rw [e] at g
    push_cast at g ⊢
    linarith only [g]

private noncomputable def drift (x : ℕ) := b.R (x+(m+1)+1) - b.R x - b.K

private theorem bound (x : ℕ) : -1 ≤ b.drift x ∧ b.drift x ≤ 2 := by
  unfold drift
  rw [b.rs, b.rl]
  have n := b.delta x
  have t := b.bit (x+(m+1)+(m+1))
  have a := b.bit x
  have k := b.bit (x+(m+1))
  have e : b.P (x+1)=0 ∨ b.P (x+1)=1 := by unfold P; split <;> simp
  omega

private theorem rise (x : ℕ) (hx : b.D x) :
    (∃ y, x < y ∧ y ≤ x+2 ∧ b.D y ∧ b.R y = b.R x + b.drift x) ∨
    (b.D (x+2*(m+1)) ∧ ¬b.f (x+2) ∧ b.R (x+2*(m+1)) = b.R x + b.drift x + 2*b.K) := by
  unfold drift
  rcases b.go x hx with ⟨no, d⟩ | ⟨o, f, d⟩ | ⟨o, f, d⟩
  · have z := b.skip _ no
    rw [show x+1+(m+1)=x+(m+1)+1 by omega] at z
    exact Or.inl ⟨x+1, by omega, by omega, d, by omega⟩
  · have a := (b.mark _).mpr o
    have p : b.O (x+2) := by
      rcases a with h | h
      · exact h.1
      · exact False.elim (h.2 f)
    have z := b.advance (x+2) ⟨p,f⟩
    rw [show x+2+m=x+(m+1)+1 by omega] at z
    exact Or.inl ⟨x+2, by omega, by omega, d, by omega⟩
  · have a := (b.mark _).mpr o
    have n : b.O (x+(m+1)+1+m) ∧ ¬b.f (x+(m+1)+1+m) := by
      rw [show x+(m+1)+1+m=x+2+2*m by omega, eq_iff_iff.mpr (b.rep (x+2))]
      refine ⟨?_, f⟩
      rw [show x+2+2*m=x+1+(2*m+1) by omega]
      exact (a.resolve_left (fun h => f h.2)).1
    have z := b.reverse_short (x+(m+1)+1) n
    rw [show x+(m+1)+1+m=x+2*(m+1) by omega] at z
    exact Or.inr ⟨d, f, by omega⟩

/-- If two consecutive levels were unavailable at every turn, then a
skip path (upward jumps at most two) would stay below them. Each long
move costs exactly one turn of the rank and moves 2(m+1) sites. The
half-turn sign reversal prevents a tail made only of these long moves. -/
private theorem no_wall (x : ℕ) (dx : b.D x) (A : ℤ) (a : b.R x < A)
    (wall : ∀ y ≥ x, b.D y → ∀ n : ℕ,
      b.R y ≠ A+2*n*b.K ∧ b.R y ≠ A+2*n*b.K+1) : False := by
  let Q := fun y (n : ℕ) => x ≤ y ∧ b.D y ∧ b.R y < A+2*n*b.K
  have pass (z n : ℕ) (hz : x ≤ z) (d : b.D z) (r : b.R z < A+2*n*b.K+2) : Q z n := by
    have := wall z hz d n
    exact ⟨hz, d, by omega⟩
  have progress (d : ℕ) : ∃ y n : ℕ, Q y n ∧ d+2*(m+1)*n ≤ y := by
    induction d with
    | zero => exact ⟨x, 0, ⟨le_rfl, dx, by simpa using a⟩, by simp⟩
    | succ d ih =>
      obtain ⟨y, n, q, g⟩ := ih
      by_contra blocked
      have onlyLong (z k : ℕ) (u : Q z k) (v : d+2*(m+1)*k ≤ z) :
          Q (z+2*(m+1)) (k+1) ∧ ¬b.f (z+2) := by
        obtain ⟨j, h, w⟩ := u
        have l := (b.bound z).2
        rcases b.rise z h with ⟨y', lt, _, hy, r⟩ | ⟨hy, f, r⟩
        · exact (blocked ⟨y', k, pass y' k (by omega) hy (by omega), by omega⟩).elim
        · refine ⟨pass _ _ (by omega) hy ?_, f⟩
          rw [Nat.cast_succ, mul_add (2:ℤ), add_mul, mul_one]
          omega
      have repeatLong (t : ℕ) :
          Q (y+2*(m+1)*t) (n+t) ∧ ¬b.f (y+2+2*t) := by
        have inc : d+2*(m+1)*(n+t) ≤ y+2*(m+1)*t := by rw [Nat.mul_add]; omega
        have q' : Q (y+2*(m+1)*t) (n+t) := by
          clear inc
          induction t with
          | zero => simpa using q
          | succ t ih =>
            rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc]
            exact (onlyLong _ _ ih (by rw [Nat.mul_add]; omega)).1
        refine ⟨q', ?_⟩
        have ff := (onlyLong _ _ q' inc).2
        have same (s : ℕ) : b.f (y+2+2*t+2*m*s) ↔ b.f (y+2+2*t) := by
          induction s with
          | zero => simp
          | succ s ih => rw [Nat.mul_succ, ←Nat.add_assoc, b.rep, ih]
        rw [show y+2*(m+1)*t+2=y+2+2*t+2*m*t by ring, same] at ff
        exact ff
      have p := (repeatLong 0).2
      have r := (repeatLong (m/2)).2
      rw [show 2*(m/2)=m by have := b.ev; omega, b.flip] at r
      exact r p
  obtain ⟨i, hi⟩ : ∃ i, ¬ b.O i := by
    by_cases h : b.O 0
    · exact ⟨_, b.apart _ h⟩
    · exact ⟨0,h⟩
  let v := (A - b.R i).toNat + 1
  obtain ⟨y,n,⟨_,_,lt⟩,ge⟩ := progress (i+2*m*(m+1)*(v+1))
  have add : i+2*m*(m+1)*(v+1+n/m) ≤ y := by
    apply le_trans _ ge
    have h := Nat.mul_le_mul_left (2*(m+1)) (Nat.mul_div_le n m)
    rw [Nat.mul_add, ← Nat.add_assoc]
    apply Nat.add_le_add_left
    convert h using 1; ring
  have low := b.mono add
  rw [(b.lap i hi _).2] at low
  have hm := b.hm
  have e : 2*n+v ≤ 2*m*(v+1+n/m) := by
    have rem := Nat.mod_add_div n m
    have h := Nat.mod_lt n hm
    have hv := Nat.mul_le_mul_right v (show 1 ≤ m by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_assoc]
    omega
  have p := b.pos
  have t := mul_le_mul_of_nonneg_right (show (2:ℤ)*n+v ≤ ((2*m*(v+1+n/m):ℕ):ℤ)
    by exact_mod_cast e) p.le
  rw [add_mul] at t
  have vv : (v:ℤ) ≤ v*b.K := by nlinarith
  have va : A - b.R i < (v:ℤ) := by unfold v; omega
  omega

private theorem forbidden (x y : ℕ) (hx : m ≤ x) (hy : m ≤ y) (dx : b.D x) (dy : b.D y)
    (n : ℕ) : b.R y ≠ b.R x + (2*n+1:ℤ)*b.K := by
  intro e
  have h := b.separated x y hx hy (2*n+1) (by push_cast; exact e)
  rw [if_neg (by omega)] at h
  exact h.mp (b.source y dy) (b.source x dx)

private theorem parity (x : ℕ) (hx : m ≤ x) (dx : b.D x) : b.drift x = 0 ∨ b.drift x = 2 := by
  by_contra hn
  have k := b.pos
  have bd := b.bound x
  obtain ⟨z,hz,dz,r⟩ : ∃ z ≥ m, b.D z ∧
      (b.R z = b.R x + b.drift x ∨ b.R z = b.R x + b.drift x + 2*b.K) := by
    rcases b.rise x dx with ⟨y,lt,_,d,e⟩ | ⟨d,_,e⟩
    · exact ⟨y, by omega, d, .inl e⟩
    · exact ⟨_, by omega, d, .inr e⟩
  apply b.no_wall x dx (b.R x + 3*b.K + min (b.drift x) 0) (by omega)
  intro y hy dy n
  have a := b.forbidden x y hx (by omega) dx dy (n+1)
  have c := b.forbidden z y hz (by omega) dz dy (n+1)
  have d := b.forbidden z y hz (by omega) dz dy n
  rw [Nat.cast_succ, mul_add, mul_one, add_mul, add_mul, one_mul] at a c
  rw [add_mul, one_mul] at d
  omega

private def safe (x : ℕ) := b.D x ∧ (b.O x ∨ (¬b.f x ∧ b.N (x+(m+1)) = 0))

private theorem guard_next (x : ℕ) (hx : m ≤ x) (o : b.O x) (f : ¬b.f x)
    (g : ¬b.f (x+1)) : b.N (x+1+(m+1)) = 0 := by
  obtain ⟨i,rfl⟩ : ∃ i, x=i+m := ⟨x-m,by omega⟩
  have v : b.f (i+1) := by
    rw [show i+m+1=i+1+m by omega, b.flip] at g
    exact not_not.mp g
  unfold N
  apply if_neg
  rintro ⟨h, v2⟩
  rw [show i+m+1+(m+1)=i+1+(2*m+1) by omega] at h
  rw [show i+m+1+(m+1)=i+2+2*m by omega, b.rep] at v2
  have no := (b.unused i (.inr ⟨o,f⟩)).resolve_right (not_not.mpr o)
  exact no ((b.mark i).mp (.inl ⟨(b.mark (i+1)).mp (.inr ⟨h,v2⟩),v⟩))

private theorem hop (x : ℕ) (hx : m ≤ x) (s : b.safe x) :
    (b.safe (x+1) ∧ ¬ b.f x ∧ ¬ b.f (x+1)) ∨
    ((b.safe (x+2) ∨ b.safe (x+2+2*m)) ∧
      ((b.f x ∨ b.f (x+2)) → (b.f (x+1) ↔ b.f x ∧ b.f (x+2)))) := by
  have bal := b.parity x hx s.1
  have e := b.mark x
  have mid : b.N (x+(m+1))=0 := by
    rcases s.2 with o | o
    · simp [N,b.apart x o]
    exact o.2
  have trans := b.mark (x+1)
  have l : b.N (x+(m+1)+(m+1)) = if b.O (x+1) ∧ ¬b.f (x+2) then 1 else 0 := by
    unfold N
    rw [show x+(m+1)+(m+1)=x+2+2*m by omega, eq_iff_iff.mpr (b.rep (x+2))]
    rw [show x+1+(2*m+1)=x+2+2*m by omega] at trans
    split_ifs <;> grind only
  have formula : b.drift x = 1 + b.P (x+1) - b.N x - b.N (x+(m+1)+(m+1)) := by
    unfold drift
    rw [b.rs, b.rl, mid]; ring
  rw [formula,l] at bal
  by_cases u : b.O (x+1)
  · right
    constructor
    · rcases b.go x s.1 with h | ⟨_,g,h⟩ | ⟨_,g,h⟩
      · exact (h.1 u).elim
      · exact .inl ⟨h, .inl ((trans.mpr u).resolve_right (fun t => t.2 g)).1⟩
      · rw [show x+2+2*m=x+1+(2*m+1) by omega]
        rw [show x+2*(m+1)=x+1+(2*m+1) by omega] at h
        exact .inr ⟨h,.inl ((trans.mpr u).resolve_left (fun t => g t.2)).1⟩
    · have sf : ¬b.O x → ¬b.f x := fun hn => (s.2.resolve_left hn).1
      unfold P N at bal
      split_ifs at bal <;> grind only
  · left
    have d : b.D (x+1) := by rcases b.go x s.1 with h | h | h <;> tauto
    have n : b.O x ∧ ¬b.f x := by
      unfold P N at bal
      split_ifs at bal <;> grind only
    have g := ((e.mpr n.1).resolve_left (fun t => u t.1)).2
    exact ⟨⟨d, .inr ⟨g,b.guard_next x hx n.1 n.2 g⟩⟩,n.2,g⟩

private theorem impossible (x : ℕ) (hx : m ≤ x) (dx : b.D x) : False := by
  obtain ⟨B,hB,start⟩ : ∃ B ≥ x, b.safe B := by
    by_contra! lost
    have never (i : ℕ) : b.D (x+i) ∧ ¬ b.O (x+i) := by
      induction i with
      | zero => exact ⟨dx, fun o => lost x le_rfl ⟨dx, .inl o⟩⟩
      | succ i ih =>
        rcases b.go _ ih.1 with h | ⟨o,f,d⟩ | ⟨o,f,d⟩
        · exact ⟨h.2,h.1⟩
        · have oo := (((b.mark _).mpr o).resolve_right (fun t => t.2 f)).1
          exact (lost _ (by omega) ⟨d,.inl oo⟩).elim
        · have oo := (((b.mark _).mpr o).resolve_left (fun t => f t.2)).1
          rw [show x+i+1+(2*m+1)=x+i+2*(m+1) by omega] at oo
          exact (lost _ (by omega) ⟨d,.inl oo⟩).elim
    have off (y : ℕ) (hy : x ≤ y) : ¬ b.O y := by simpa [Nat.add_sub_of_le hy] using (never (y-x)).2
    have u := b.parity x hx dx
    unfold drift at u
    rw [b.rs, b.skip x (off _ le_rfl)] at u
    have n (z : ℕ) (h : x ≤ z) : b.N z = 0 := by simp [N,off z h]
    rw [n _ (by omega), n _ (by omega)] at u
    omega
  let A := fun j => ∃ i : ℕ, b.safe (j+2*m*i)
  have signs (j i : ℕ) : b.f (j+2*m*i) ↔ b.f j := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ, ← Nat.add_assoc, b.rep, ih]
  apply odd_word b.f m B b.hm b.ev (fun j _ => b.flip j) A ⟨0,by simpa using start⟩
  rintro z hz ⟨i,u⟩
  rcases b.hop (z+2*m*i) (by omega) u with ⟨a,f,g⟩ | ⟨a,rule⟩
  · rw [show z+2*m*i+1=z+1+2*m*i by omega] at a g
    exact Or.inl ⟨⟨i,a⟩,mt (signs z i).mpr f,mt (signs _ _).mpr g⟩
  right
  rw [show z+2*m*i+1=z+1+2*m*i by omega, show z+2*m*i+2=z+2+2*m*i by omega,
    signs, signs, signs] at rule
  refine ⟨?_,rule⟩
  rcases a with a | a
  · exact ⟨i, by rwa [show z+2+2*m*i=z+2*m*i+2 by omega]⟩
  · exact ⟨i+1, by rwa [Nat.mul_succ, show z+2+(2*m*i+2*m)=z+2*m*i+2+2*m by omega]⟩

end Band

/-- Every third-row long skip forces a previous one. At a large enough
site, the converse follows from finite loss. This supplies the alternating
orientation even at points touched by skips. -/
private theorem propagates (m B : ℕ) (H U V : ℕ → ℕ) (inv : ∀ x, H (H x) = x)
    (rangeU : ∀ x ≥ B, x ≤ U x + m ∧ U x ≤ x+(m+1))
    (rev : ∀ x ≥ B, V (U x) = x)
    (later : ∀ x ≥ B, x < U (U x))
    (menu : ∀ x ≥ B, H x = U x ∨ H x = V x ∨ H x = x+(m+2) ∨ H x+(m+2) = x)
    (greedy : ∀ x ≥ B, H x = x+(m+2) → H (U x) < x) :
    ∃ A ≥ B, ∃ c : ℕ → Prop, (∀ x ≥ A, c (U x) ↔ ¬ c x) ∧
      (∀ x, H x = x+(m+2) → c x) ∧
      (∀ x ≥ A, H x = x+(m+2) → ∃ y ≥ B, H y = y+(m+2) ∧ U y=x+(m+2)) := by
  let D := fun x => H x = x+(m+2)
  let T := fun x => U x - (m+2)
  let J := B+2*m+2
  have st (x : ℕ) (hx : J ≤ x) : B ≤ U x ∧ m+2 ≤ U x ∧ U x ≤ x+(m+1) := by
    unfold J at hx
    have := rangeU x (by omega)
    omega
  have back (x : ℕ) (hx : J ≤ x) (dx : D x) : H (U x)+(m+2)=U x := by
    unfold J at hx
    obtain ⟨j,r,_⟩ := st x hx
    have low := rangeU x (by omega)
    have g := greedy x (by omega) dx
    have v := rev x (by omega)
    have t := later x (by omega)
    have := menu (U x) j
    omega
  have inj (x : ℕ) (hx : J ≤ x) (y : ℕ) (hy : J ≤ y) (e : T x=T y) : x=y := by
    have a := st x hx
    have b := st y hy
    unfold J at hx hy
    unfold T at e
    have h := congrArg V (show U x=U y by omega)
    rwa [rev x (by omega), rev y (by omega)] at h
  have step (x : ℕ) (hx : J ≤ x) (dx : D x) : T x < x ∧ D (T x) := by
    have a := st x hx
    have e := back x hx dx
    have h := inv (U x)
    rw [show H (U x)=T x by unfold T; omega] at h
    unfold D T at *
    omega
  obtain ⟨A, ha, forward⟩ := onto_tail D T J step inj
  have go (x : ℕ) (hx : A ≤ x) (dx : D x) : ∃ y ≥ J, D y ∧ U y = x+(m+2) := by
    obtain ⟨y, hy, dy, e⟩ := forward x hx dx
    have a := st y hy
    exact ⟨y,hy,dy,by unfold T at e; omega⟩
  let c := fun x => H x = U x ∨ D x
  refine ⟨A+2*m+2, by unfold J at ha; omega, c, ?_, fun _ h => .inr h, ?_⟩
  · intro x hx
    have hj : J ≤ x := by omega
    have a := st x hj
    have jb : B ≤ x := by unfold J at hj; omega
    have h0 : H (U x)=x ↔ H x=U x := by
      constructor
      · intro h; simpa only [inv] using (congrArg H h).symm
      · intro h; simpa only [inv] using (congrArg H h).symm
    have h1 : H (U x)+(m+2)=U x ↔ D x := by
      refine ⟨fun h => ?_,back x hj⟩
      have e := inv (U x)
      rw [show H (U x)=T x by unfold T; omega] at e
      have ht : D (T x) := by unfold D; rw [e]; unfold T; omega
      have atx : A ≤ T x := by unfold T; have := rangeU x jb; omega
      obtain ⟨y,hy,dy,f⟩ := go _ atx ht
      have eq := inj y hy x hj (by unfold T at *; omega)
      exact eq ▸ dy
    have low := rangeU x jb
    have l := later x jb
    have v := rev x jb
    have h := menu (U x) a.1
    have r := rangeU (U x) a.1
    change H (U x) = U (U x) ∨ H (U x) = U x+(m+2) ↔ ¬(H x=U x ∨ D x)
    rw [← h0, ← h1]
    omega
  · intro x hx dx
    obtain ⟨y,hy,dy,e⟩ := go x (by omega) dx
    exact ⟨y,by unfold J at hy; omega,dy,e⟩

private theorem no_skips (m B : ℕ) (hm : 0 < m) (ev : m%2=0)
    (S U V W H : ℕ → ℕ) (O : ℕ → Prop) [DecidablePred O]
    (shape : ∀ x ≥ B, S x + m=x ∨ S x=x+m)
    (flip : ∀ x ≥ B, S (x+m)+S x=2*x+m)
    (apart : ∀ x ≥ B, O x → ¬O (x+(m+1)))
    (mark : ∀ x ≥ B, O (S (x+(m+1))) ↔ O x)
    (out : ∀ x ≥ B, O x → ¬O (U x) ∧ x ≤ U x + m)
    (ue : ∀ x, U x = if O x then S x else x+(m+1))
    (we : ∀ x, W x = if O x then x else if O (x+(m+1)) then S (x+(m+1)) else x+(m+1))
    (loop : ∀ x ≥ B, ¬O x → (W^[2*m]) x=x+2*m*(m+1))
    (rev : ∀ x ≥ B, V (U x) = x)
    (inv : ∀ x, H (H x) = x)
    (menu : ∀ x ≥ B, H x = U x ∨ H x = V x ∨ H x = x+(m+2) ∨ H x+(m+2) = x)
    (greedy : ∀ x ≥ B, H x = x+(m+2) → H (U x) < x) :
    ∃ J, ∀ x ≥ J, H x ≠ x+(m+2) := by
  have rangeU (x : ℕ) (hx : B ≤ x) : x ≤ U x + m ∧ U x ≤ x+(m+1) := by
    have := shape x hx
    rw [ue]; split <;> omega
  have later (x : ℕ) (hx : B ≤ x) : x < U (U x) := by
    by_cases o : O x
    · rw [ue (U x), if_neg (out x hx o).1]
      have := rangeU x hx
      omega
    rw [ue x, if_neg o, ue]
    have := shape (x+(m+1)) (by omega)
    split <;> omega
  obtain ⟨A,hA,c,hc,src,go⟩ := propagates m B H U V inv rangeU rev later menu greedy
  let f := fun x => S x = x+m
  have fg (x : ℕ) (hx : B ≤ x) : f (x+m) ↔ ¬f x := by
    have := shape x hx
    have := flip x hx
    unfold f; omega
  have twice (x : ℕ) (hx : B ≤ x) : f (x+2*m) ↔ f x := by
    rw [show x+2*m=x+m+m by omega, fg _ (by omega),fg x hx,not_not]
  have key (x : ℕ) (hx : B ≤ x) :
      (O (x+1) ∧ f (x+1)) ∨ (O (x+(2*m+1)) ∧ ¬f (x+1)) ↔ O x := by
    have a := mark x hx
    have sh := shape (x+1) (by omega)
    have t := flip (x+1) (by omega)
    rw [show x+1+m=x+(m+1) by omega] at t
    by_cases h : f (x+1)
    · rw [show S (x+(m+1))=x+1 by unfold f at h; omega] at a
      simp [h,a]
    · rw [show S (x+(m+1))=x+(2*m+1) by unfold f at h; omega] at a
      simp [h,a]
  have nondec (x : ℕ) (hx : B ≤ x) : x ≤ W x := by
    have := shape (x+(m+1)) (by omega)
    rw [we]; split_ifs <;> omega
  let w := fun x => W (A+x)-A
  have lift (x : ℕ) : A+w x=W (A+x) := by
    unfold w; have := nondec (A+x) (by omega); omega
  let b : Band m := {
    hm := hm
    ev := ev
    f := fun x => f (A+x)
    O := fun x => O (A+x)
    c := fun x => c (A+x)
    D := fun x => H (A+x)=A+x+(m+2)
    flip := by intro x; simp only [←Nat.add_assoc]; exact fg _ (by omega)
    apart := by intro x; rw [←Nat.add_assoc]; exact apart _ (by omega)
    mark := by
      intro x
      rw [←Nat.add_assoc A x 1, ←Nat.add_assoc A x (2*m+1)]
      exact key _ (by omega)
    unused := by
      intro x
      rw [←Nat.add_assoc]
      rintro (⟨o,g⟩|⟨o,g⟩)
      · right
        have h := (out _ (by omega) o).1
        rwa [ue, if_pos o, g] at h
      · left
        have h := (out _ (by omega) o).1
        have sh := shape (A+x+m) (by omega)
        rwa [ue, if_pos o, show S (A+x+m)=A+x by unfold f at g; omega] at h
    along := by
      intro x h
      rw [←Nat.add_assoc, ←show U (A+x)=A+x+(m+1) by rw [ue, if_neg h]]
      exact hc _ (by omega)
    across := by
      intro x
      rw [←Nat.add_assoc]
      rintro (⟨o,g⟩|⟨o,g⟩)
      · have h := hc (A+x) (by omega)
        rwa [ue,if_pos o,g] at h
      · have h := hc (A+x+m) (by omega)
        have sh := shape (A+x+m) (by omega)
        rw [ue, if_pos o, show S (A+x+m)=A+x by unfold f at g; omega] at h
        exact iff_not_comm.mp h
    W := w
    move := by
      intro x hx
      rw [lift]
      have d := lift x
      rw [we, if_neg hx] at d ⊢
      by_cases o : O (A+x+(m+1))
      · rw [if_pos o, mark (A+x) (by omega)]
        rw [if_pos o] at d
        refine ⟨hx, .inr ?_⟩
        rw [← Nat.add_assoc A x (m+1)]
        by_cases g : f (A+x+(m+1))
        · exact .inl ⟨o, g, by unfold f at g; omega⟩
        have := shape (A+x+(m+1)) (by omega)
        exact .inr ⟨o, g, by unfold f at g; omega⟩
      · rw [if_neg o] at d ⊢
        exact ⟨o, .inl (by omega)⟩
    loop := by
      intro x hx
      have l (n : ℕ) : A+(w^[n]) x = (W^[n]) (A+x) := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lift, ih]
      have ee := l (2*m)
      rw [loop _ (by omega) hx] at ee
      omega
    source := fun x => src _
    go := by
      intro x dx
      obtain ⟨y,hy,dy,r⟩ := go (A+x) (by omega) dx
      have h := shape y hy
      by_cases o : O y
      · rw [ue, if_pos o] at r
        right
        rw [←Nat.add_assoc A x 1, ←Nat.add_assoc A x 2, ←Nat.add_assoc A x (2*(m+1))]
        rcases h with h | h
        · have ey : y=A+x+2*(m+1) := by omega
          have g : ¬ f (A+x+2) := by
            rw [←twice (A+x+2) (by omega), show A+x+2+2*m=y by omega]
            unfold f; omega
          have k := key (A+x+1) (by omega)
          exact .inr ⟨k.mp (.inr ⟨by rwa [show A+x+1+(2*m+1)=y by omega],g⟩),g,by rwa [←ey]⟩
        · have ey : y=A+x+2 := by omega
          have g : f (A+x+2) := by rw [←ey]; exact h
          exact .inl ⟨(key (A+x+1) (by omega)).mp (.inl ⟨by rwa [←ey],g⟩), g, by rwa [←ey]⟩
      · rw [ue, if_neg o] at r
        left
        rw [← Nat.add_assoc, show A+x+1=y by omega]
        exact ⟨o,dy⟩ }
  refine ⟨A+m, fun j hj e => b.impossible (j-A) (by omega) ?_⟩
  change H (A+(j-A)) = A+(j-A)+(m+2)
  rwa [Nat.add_sub_of_le (by omega : A ≤ j)]

/-- Recover the oriented strands from the short and long edges. The setup
through `crossing` and the reversal calculation follow @science-prince,
#272252, whose `automatic` returns only the final period paths. We also
need the contracted one-lap map and the exact mark propagation here. -/
private theorem exterior (F G H : ℕ → ℕ) (D m P : ℕ) (hm : 0 < m) (ev : m%2=0) (pd : P=2*m*(m+1))
    (hd : m+1 ≤ D)
    (invF : ∀ x, F (F x)=x) (invG : ∀ x, G (G x)=x)
    (edge : ∀ j ≥ D, F j + m = j ∨ F j = j+m)
    (menu : ∀ j ≥ D, (G j + (m+1) = j ∨ G j = j+(m+1) ∨ G j+m=j ∨ G j=j+m) ∧ G j ≠ F j)
    (prefer : ∀ j ≥ D, ∀ y, (y+m=j ∨ y=j+m) → y ≠ F j → j < G y → G j ≤ y)
    (pf : ∀ x ≥ D, F (x+P) = F x+P)
    (pg : ∀ x ≥ D, G (x+P) = G x+P)
    (invH : ∀ x, H (H x)=x)
    (hmnu : ∀ x ≥ D, (H x+m ≤ x ∨ x+m ≤ H x) ∧ x ≤ H x + (m+2) ∧
        H x ≤ x + (m+2) ∧ H x ≠ F x ∧ H x ≠ G x)
    (legal : ∀ x ≥ D, ∀ y, (y+m=x ∨ y=x+m ∨ y=x+(m+1)) → y ≠ F x → y ≠ G x →
        x ≤ H y → H x ≤ y) : ∃ J, ∀ x ≥ J, H x ≠ x+(m+2) := by
  let U := fun x => if G x = x+(m+1) then 2*x-F x else x+(m+1)
  let V := fun x => if G x+(m+1) = x then 2*x-F x else x-(m+1)
  have ue (j : ℕ) : U j = if G j = j+(m+1) then 2*j-F j else j+(m+1) := rfl
  have ve (j : ℕ) : V j = if G j+(m+1) = j then 2*j-F j else j-(m+1) := rfl
  let S := fun x => 2*x-F x
  let O := fun x => G x = x+(m+1)
  let W := fun x => if O x then x else if O (x+(m+1)) then S (x+(m+1)) else x+(m+1)
  let B := D + m
  let E := B + 2*m + 1
  have alt (x : ℕ) (hx : D ≤ x) : F (x+m)+F x=2*x+m := by
    rcases edge x hx with e | e
    · rcases edge (x+m) (by omega) with a | a
      · have h := invF (x+m)
        rw [show F (x+m)=x by omega] at h
        omega
      · omega
    · have h := invF x
      rw [e] at h
      omega
  have shape (x : ℕ) (hx : D ≤ x) : S x + m=x ∨ S x=x+m := by
    unfold S
    have := edge x hx
    omega
  have flip (x : ℕ) (hx : D ≤ x) : S (x+m)+S x=2*x+m := by
    have a := alt x hx
    have b := edge x hx
    unfold S
    omega
  have pair (x : ℕ) (hx : B ≤ x) : S (S x) = x := by
    unfold B at hx
    rcases shape x (by omega) with e | e
    · have h := flip (S x) (by omega)
      rw [e] at h
      omega
    · have h := flip x (by omega)
      rw [show S (S x) = S (x+m) from congrArg S e]
      omega
  have sp (x : ℕ) (hx : B ≤ x) : S (x+P)=S x+P := by
    unfold B at hx
    have := edge x (by omega)
    unfold S
    rw [pf x (by omega)]
    omega
  have op (x : ℕ) (hx : B ≤ x) : O (x+P) ↔ O x := by
    unfold B at hx
    unfold O
    rw [pg x (by omega)]
    omega
  have iffI (y : ℕ) (hy : m+1 ≤ y) : G y + (m+1) = y ↔ O (y-(m+1)) := by
    unfold O
    constructor
    · intro h
      have := invG y
      rw [show G y = y-(m+1) by omega] at this
      omega
    · intro h
      have := invG (y-(m+1))
      rw [show G (y-(m+1))=y by omega] at this
      omega
  have apart (x : ℕ) (hx : B ≤ x) (ox : O x) : ¬O (x+(m+1)) := by
    unfold O at ox ⊢
    have := invG x
    rw [ox] at this
    omega
  have imp (x : ℕ) (hx : B ≤ x) (o : O (S (x+(m+1)))) : O x := by
    unfold B at hx
    let j := x+(m+1)
    have hj : D ≤ j := by unfold j; omega
    change O (S j) at o
    have e := edge j hj
    have menu' := menu j hj
    have sh := shape j hj
    have ne : S j ≠ F j := by unfold S; omega
    unfold O at o
    have le := prefer j hj (S j) sh ne (by omega)
    have bad : G j ≠ S j := by
      intro h
      have := invG j
      rw [h] at this
      omega
    have hi : G j+(m+1)=j := by omega
    have h := (iffI j (by unfold j; omega)).mp hi
    rw [show j-(m+1)=x by unfold j; omega] at h
    exact h
  obtain ⟨mark, closed⟩ := crossing P B m hm pd S W O
    (fun x hx => shape x (le_trans (Nat.le_add_right D m) hx))
    (fun x hx => flip x (le_trans (Nat.le_add_right D m) hx))
    pair sp op imp apart (fun _ => rfl)
  have rev (x : ℕ) (hx : E ≤ x) : V (U x) = x := by
    unfold E at hx
    have hB : B ≤ x := by omega
    have sh := shape x (le_trans (Nat.le_add_right D m) hB)
    by_cases ox : O x
    · have u : U x=S x := by rw [ue x, if_pos ox]
      have go : O (S x-(m+1)) := by
        apply (mark _ (by omega)).mp
        rw [show S x-(m+1)+(m+1)=S x by omega, pair x hB]
        exact ox
      rw [u, ve, if_pos ((iffI (S x) (by omega)).mpr go)]
      exact pair x hB
    · rw [ue, if_neg ox, ve]
      have no : G (x+(m+1))+(m+1) ≠ x+(m+1) := by
        intro h
        have h' := (iffI (x+(m+1)) (by omega)).mp h
        rw [Nat.add_sub_cancel] at h'
        exact ox h'
      rw [if_neg no, Nat.add_sub_cancel]
  have out (x : ℕ) (hx : E ≤ x) (ox : O x) : ¬O (U x) ∧ x ≤ U x + m := by
    unfold E at hx
    have hB : B ≤ x := by omega
    have sh := shape x (le_trans (Nat.le_add_right D m) hB)
    have u : U x = S x := by rw [ue, if_pos ox]
    rw [u]
    refine ⟨?_, by omega⟩
    intro e
    have p := (mark (x-(m+1)) (by omega)).mp
    rw [show x-(m+1)+(m+1)=x by omega] at p
    have h := apart _ (by omega) (p e)
    rw [show x-(m+1)+(m+1)=x by omega] at h
    exact h ox
  have hE : D ≤ E := by unfold E B; omega
  have hEB : B ≤ E := by unfold E; omega
  apply no_skips m E hm ev S U V W H O
    (fun x hx => shape x (by omega)) (fun x hx => flip x (by omega))
    (fun x hx => apart x (by omega)) (fun x hx => mark x (by omega)) out ue
    (fun _ => rfl) (by rw [pd] at closed; exact fun x hx => closed x (by omega)) rev invH
  · intro x hx
    obtain ⟨e, l, u, a, b⟩ := hmnu x (by omega)
    by_cases h : H x = x+(m+2) ∨ H x+(m+2) = x
    · exact .inr (.inr h)
    have t := survivors m x _ _ _ hm (by omega) (edge x (by omega)) (menu x (by omega)) e
      (by omega) (by omega) a b
    exact t.2.imp_right Or.inl
  · intro x hx h
    by_contra! hn
    have a := edge x (by omega)
    have g := menu x (by omega)
    have r := legal x (by omega) (U x)
    rw [ue] at hn r
    by_cases o : G x = x+(m+1)
    · rw [if_pos o] at hn r
      specialize r (by omega) (by omega) (by omega) hn
      omega
    rw [if_neg o] at hn r
    specialize r (by omega) (by omega) (by omega) hn
    omega

end ThirdExterior

open ThirdExterior

theorem OMA.solution : OMA.R_oeis_a006018_R1_H2_R1.H2 := by
  intro C hC k hk
  have pair := rows_pair C hC.1 hC.2
  let m := 4*k
  let t := 8*k-1
  let P := 2*m*(m+1)
  have hm : 0 < m := by unfold m; omega
  have ht : 0 < t := by unfold t; omega
  have htm : t+1 = 2*m := by unfold t m; omega
  change (∃ N, ∀ a < t, ∀ j, N ≤ C a j → C a j < j+m) →
    ∃ B, ∀ j, B ≤ C (t+1+1) j → C (t+1+1) j ≤ j+(m+1)
  rintro ⟨N,upper⟩
  obtain ⟨J, hJ, edge, step⟩ := period_of_band C hC.2 pair m t N ht htm upper
  obtain ⟨D, hD, shift, menu, prefer⟩ := next_period C hC.2 pair m t N J htm upper hJ edge
  have shiftF (j : ℕ) (hj : J ≤ j) (d : ℕ) :
      C t (j+2*m*d) = C t j + 2*m*d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc j, step _ (by omega), ih]
      omega
  have prev (a j : ℕ) (ha : a<t) (hj : D ≤ j) : j < C a j + m ∧ C a j < j+m := by
    have lo := upper a ha (C a j) (by rw [pair]; omega)
    rw [pair] at lo
    by_cases h : N ≤ C a j
    · exact ⟨lo,upper a ha j h⟩
    · omega
  have free (a j : ℕ) (ha : a<t+1+1) (hj : D ≤ j) : j < C a j + (m+2) := by
    by_cases e : a=t+1
    · subst a; have := menu j hj; omega
    by_cases e : a=t
    · subst a; have := edge j (by omega); omega
    have := prev a j (by omega) hj
    omega
  obtain ⟨K,hK,lo⟩ := free_edge C hC.2 pair (m+2) (t+1+1) D (by omega) free
  have up (j : ℕ) (hj : K ≤ j) : C (t+1+1) j ≤ j+(m+2) := by
    by_contra h
    have := lo (C (t+1+1) j) (by omega)
    rw [pair] at this
    omega
  have legal (x : ℕ) (hx : K ≤ x) (y : ℕ) (hy : y+m=x ∨ y=x+m ∨ y=x+(m+1))
      (hf : y ≠ C t x) (hg : y ≠ C (t+1) x) (hh : x ≤ C (t+1+1) y) : C (t+1+1) x ≤ y := by
    apply (hC.2 (t+1+1) x (by omega) (by omega)).2
    constructor
    · intro a ha e
      by_cases u : a=t
      · subst a; exact hf e.symm
      by_cases v : a=t+1
      · subst a; exact hg e.symm
      have := prev a x (by omega) (by omega)
      omega
    · intro b hb e
      have eq := pair (t+1+1) b
      rw [e] at eq; omega
  obtain ⟨Z,hZ⟩ := exterior (C t) (C (t+1)) (C (t+1+1)) K m P hm (by unfold m; omega) rfl
    (by omega) (pair _) (pair _) (fun x hx => edge x (by omega)) (fun x hx => menu x (by omega))
    (fun x hx => prefer x (by omega)) (fun x hx => shiftF x (by omega) (m+1))
    (fun x hx => shift x (by omega)) (pair _) (fun x hx =>
      ⟨excluded C hC.2 pair m t N htm upper (t+1+1) x (by omega) (by omega), lo x hx, up x hx,
       ((hC.2 (t+1+1) x (by omega) (by omega)).1.1 t (by omega)).symm,
       ((hC.2 (t+1+1) x (by omega) (by omega)).1.1 (t+1) (by omega)).symm⟩) legal
  refine ⟨K+Z+m+3, fun j hj => ?_⟩
  have low := lo _ (show K ≤ C (t+1+1) j by omega)
  rw [pair] at low
  have := hZ j (by omega)
  omega
