import OMAStatements.S_mo_278086

open OMA.S_mo_278086

namespace OMA.P_mo_278086

theorem kup_iter {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (hc : IsKupischSeries c) (i : ZMod n) :
    ∀ j : ℕ, c i ≤ c (i + (j : ZMod n)) + j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h := (hc (i + (j : ZMod n))).2
    have e : i + ((j + 1 : ℕ) : ZMod n) = i + (j : ZMod n) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    rw [e]
    omega

theorem closure {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (hc : IsKupischSeries c)
    (m m' : ZMod n × ℕ) (hm : IsIndec c m) (h : syzygyStep c (some m) = some m') :
    IsIndec c m' := by
  obtain ⟨i, l⟩ := m
  have h1 : 1 ≤ l := by unfold IsIndec at hm; exact hm.1
  have h2 : l ≤ c i := by unfold IsIndec at hm; exact hm.2
  simp only [syzygyStep] at h
  split_ifs at h with hl
  obtain rfl := Option.some.inj h
  have := kup_iter c hc i l
  unfold IsIndec
  refine ⟨?_, ?_⟩
  · show 1 ≤ c i - l
    omega
  · show c i - l ≤ c (i + (l : ZMod n))
    omega

theorem iter_none {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (k : ℕ) :
    (syzygyStep c)^[k] none = none := Function.iterate_fixed rfl k

theorem omega_mono {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (hc : IsKupischSeries c) (k : ℕ)
    (m : ZMod n × ℕ) : InOmegaK c (k + 1) m → InOmegaK c k m := by
  rintro ⟨m0, hm0, h⟩
  rw [Function.iterate_succ_apply] at h
  cases h1 : syzygyStep c (some m0) with
  | none => rw [h1, iter_none] at h; cases h
  | some m1 => exact ⟨m1, closure c hc m0 m1 hm0 h1, by rw [h1] at h; exact h⟩

theorem omega_mono_add {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (hc : IsKupischSeries c) (k j : ℕ)
    (m : ZMod n × ℕ) : InOmegaK c (k + j) m → InOmegaK c k m := by
  induction j with
  | zero => exact id
  | succ j ih => intro h; exact ih (omega_mono c hc (k + j) m h)

theorem omega_succ_iff {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (k : ℕ) (m : ZMod n × ℕ) :
    InOmegaK c (k + 1) m ↔ ∃ m1, InOmegaK c k m1 ∧ syzygyStep c (some m1) = some m := by
  constructor
  · rintro ⟨m0, hm0, h⟩
    rw [Function.iterate_succ_apply'] at h
    cases h2 : (syzygyStep c)^[k] (some m0) with
    | none =>
      have e : syzygyStep c none = none := rfl
      rw [h2, e] at h
      cases h
    | some m1 => exact ⟨m1, ⟨m0, hm0, h2⟩, by rw [h2] at h; exact h⟩
  · rintro ⟨m1, ⟨m0, hm0, h2⟩, h⟩
    exact ⟨m0, hm0, by rw [Function.iterate_succ_apply', h2, h]⟩

theorem stab {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (k : ℕ)
    (H : ∀ m, InOmegaK c (k + 1) m ↔ InOmegaK c k m) :
    ∀ (j : ℕ) (m : ZMod n × ℕ), InOmegaK c (k + j) m ↔ InOmegaK c k m := by
  intro j
  induction j with
  | zero => intro m; exact Iff.rfl
  | succ j ih =>
    intro m
    rw [← Nat.add_assoc, omega_succ_iff, ← H m, omega_succ_iff]
    simp only [ih]

theorem periodic {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (m : ZMod n × ℕ) (p : ℕ)
    (hc : IsKupischSeries c) (hm : IsIndec c m) (hp : 1 ≤ p)
    (hper : (syzygyStep c)^[p] (some m) = some m) :
    (∀ k, InOmegaK c k m) ∧ HasInfinitePdim c m := by
  have hpk : ∀ k, (syzygyStep c)^[p * k] (some m) = some m := by
    intro k
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hper k
  have hle : ∀ k, k ≤ p * k := by
    intro k
    have := Nat.mul_le_mul hp (le_refl k)
    simpa using this
  refine ⟨fun k => ?_, ?_⟩
  · have h : InOmegaK c (k + (p * k - k)) m :=
      ⟨m, hm, by rw [Nat.add_sub_cancel' (hle k)]; exact hpk k⟩
    exact omega_mono_add c hc k _ m h
  · intro k hk
    have := hpk k
    rw [← Nat.sub_add_cancel (hle k), Function.iterate_add_apply, hk, iter_none] at this
    cases this

theorem hull_uniq {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (m e1 e2 : ZMod n × ℕ)
    (h1 : IsInjHull c m e1) (h2 : IsInjHull c m e2) : e1 = e2 := by
  obtain ⟨⟨h1i, h1m⟩, h1s⟩ := h1
  obtain ⟨⟨h2i, h2m⟩, h2s⟩ := h2
  have hs : socle e1 = socle e2 := h1s.trans h2s.symm
  have hl : e1.2 = e2.2 := le_antisymm (h2m e1 h1i hs) (h1m e2 h2i hs.symm)
  have h1 : e1.1 = e2.1 := by
    unfold socle at hs
    rw [hl] at hs
    exact add_right_cancel hs
  exact Prod.ext h1 hl

theorem cosy_uniq {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (m m1 m2 : ZMod n × ℕ)
    (h1 : IsCosyzygy c m m1) (h2 : IsCosyzygy c m m2) : m1 = m2 := by
  obtain ⟨e1, he1, -, rfl⟩ := h1
  obtain ⟨e2, he2, -, rfl⟩ := h2
  rw [hull_uniq c m e1 e2 he1 he2]

theorem inf_of {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (m a : ZMod n × ℕ) (j : ℕ)
    (hj : (syzygyStep c)^[j] (some m) = some a) (ha : syzygyStep c (some a) = some a) :
    HasInfinitePdim c m := by
  intro k hk
  have h1 : (syzygyStep c)^[k + j] (some m) = some a := by
    rw [Function.iterate_add_apply, hj, Function.iterate_fixed ha]
  rw [Nat.add_comm, Function.iterate_add_apply, hk, iter_none] at h1
  cases h1

def L34 : List (ZMod 2 × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (1, 4)]

theorem k34_enum (x : ZMod 2 × ℕ) (hx : IsIndec kupisch34 x) : x ∈ L34 := by
  obtain ⟨i, l⟩ := x
  have h1 : 1 ≤ l := by unfold IsIndec at hx; exact hx.1
  have h2 : l ≤ kupisch34 i := by unfold IsIndec at hx; exact hx.2
  have hb : ∀ i : ZMod 2, kupisch34 i ≤ 4 := by decide +kernel
  have key : ∀ i : ZMod 2, ∀ l : Fin 5, 1 ≤ l.val → l.val ≤ kupisch34 i → (i, l.val) ∈ L34 := by
    decide +kernel
  exact key i ⟨l, by have := hb i; omega⟩ h1 h2

theorem k34_two : ∀ x ∈ L34, (syzygyStep kupisch34)^[2] (some x) = none ∨
    (syzygyStep kupisch34)^[2] (some x) = some (1, 2) := by decide +kernel

theorem k34_fix : syzygyStep kupisch34 (some (1, 2)) = some (1, 2) := by decide +kernel

def L5 : List (ZMod 5 × ℕ) :=
  [(0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]

def hull5 (s : ZMod 5) : ZMod 5 × ℕ :=
  match s.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 2)
  | 3 => (1, 3)
  | _ => (2, 3)

def cosy5 (m : ZMod 5 × ℕ) : Option (ZMod 5 × ℕ) :=
  if m.2 < (hull5 (socle m)).2 then some ((hull5 (socle m)).1, (hull5 (socle m)).2 - m.2)
  else none

def g5 (o : Option (ZMod 5 × ℕ)) : Option (ZMod 5 × ℕ) := o.bind cosy5

theorem enum5 (x : ZMod 5 × ℕ) (hx : IsIndec kupisch23321 x) : x ∈ L5 := by
  obtain ⟨i, l⟩ := x
  have h1 : 1 ≤ l := by unfold IsIndec at hx; exact hx.1
  have h2 : l ≤ kupisch23321 i := by unfold IsIndec at hx; exact hx.2
  have hb : ∀ i : ZMod 5, kupisch23321 i ≤ 3 := by decide +kernel
  have key : ∀ i : ZMod 5, ∀ l : Fin 4, 1 ≤ l.val → l.val ≤ kupisch23321 i →
      (i, l.val) ∈ L5 := by
    decide +kernel
  exact key i ⟨l, by have := hb i; omega⟩ h1 h2

theorem hull5_iff (m e : ZMod 5 × ℕ) : IsInjHull kupisch23321 m e ↔ e = hull5 (socle m) := by
  have D1 : ∀ s, IsIndec kupisch23321 (hull5 s) := by unfold IsIndec; decide +kernel
  have D3 : ∀ s, socle (hull5 s) = s := by decide +kernel
  have D4 : ∀ e ∈ L5, (hull5 (socle e)).2 ≤ e.2 → e = hull5 (socle e) := by decide +kernel
  have D5 : ∀ m ∈ L5, m.2 ≤ (hull5 (socle m)).2 := by decide +kernel
  constructor
  · rintro ⟨⟨hind, hmax⟩, hs⟩
    have := D4 e (enum5 e hind) (hmax _ (D1 _) (D3 _))
    rw [this, hs]
  · rintro rfl
    refine ⟨⟨D1 _, fun x hx hsx => ?_⟩, D3 _⟩
    have := D5 x (enum5 x hx)
    rw [hsx, D3] at this
    exact this

theorem cosy5_iff (m m' : ZMod 5 × ℕ) : IsCosyzygy kupisch23321 m m' ↔ cosy5 m = some m' := by
  unfold IsCosyzygy cosy5
  constructor
  · rintro ⟨e, he, hl, rfl⟩
    rw [hull5_iff] at he
    subst he
    rw [if_pos hl]
  · intro h
    split_ifs at h with hl
    exact ⟨_, (hull5_iff _ _).2 rfl, hl, (Option.some.inj h).symm⟩

theorem pow5_iff (j : ℕ) : ∀ m m' : ZMod 5 × ℕ,
    IsCosyzygyPow kupisch23321 j m m' ↔ g5^[j] (some m) = some m' := by
  induction j with
  | zero =>
    intro m m'
    show m' = m ↔ some m = some m'
    exact ⟨fun h => by rw [h], fun h => (Option.some.inj h).symm⟩
  | succ j ih =>
    intro m m'
    show (∃ mid, IsCosyzygyPow kupisch23321 j m mid ∧ IsCosyzygy kupisch23321 mid m') ↔ _
    rw [Function.iterate_succ_apply']
    constructor
    · rintro ⟨mid, h1, h2⟩
      rw [(ih m mid).1 h1]
      exact (cosy5_iff _ _).1 h2
    · intro h
      cases h2 : g5^[j] (some m) with
      | none => rw [h2] at h; simp [g5] at h
      | some mid => rw [h2] at h; exact ⟨mid, (ih m mid).2 h2, (cosy5_iff _ _).2 h⟩

theorem D6 : ∀ x ∈ L5, (syzygyStep kupisch23321)^[3 + 1] (some x) = none := by decide +kernel

theorem D7 : ∀ i : ZMod 5, g5^[3 + 1] (some (i, kupisch23321 i)) = none := by decide +kernel

end OMA.P_mo_278086

open OMA.P_mo_278086 in
theorem OMA.solution : type_of% @OMA.S_mo_278086.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n hn c hc m m' hm h
    exact closure c hc m m' hm h
  · intro n hn c hc k m h
    exact omega_mono c hc k m h
  · intro n hn c k H j m
    exact stab c k H j m
  · intro n hn c m p hc hm hp hper
    exact periodic c m p hc hm hp hper
  · intro n hn c m e1 e2 h1 h2
    exact hull_uniq c m e1 e2 h1 h2
  · intro n hn c m m1 m2 h1 h2
    exact cosy_uniq c m m1 m2 h1 h2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsKupischSeries; decide +kernel
    · intro m hm
      rcases k34_two m (k34_enum m hm) with h | h
      · left; exact h
      · right; exact inf_of kupisch34 m (1, 2) 2 h k34_fix
    · constructor
      · unfold HasPdimAtMost; decide +kernel
      · unfold HasPdimAtMost; decide +kernel
    · exact ⟨(0, 2), by unfold IsIndec; decide +kernel, by decide +kernel⟩
    · rintro ⟨x, hx, h⟩
      rcases k34_two x (k34_enum x hx) with h' | h' <;> rw [h'] at h
      · cases h
      · exact absurd h (by decide +kernel)
    · intro k hk m
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      constructor
      · rintro ⟨x, hx, h⟩
        rw [Function.iterate_add_apply] at h
        rcases k34_two x (k34_enum x hx) with h' | h' <;> rw [h'] at h
        · rw [iter_none] at h; cases h
        · rw [Function.iterate_fixed k34_fix j] at h; exact (Option.some.inj h).symm
      · rintro rfl
        exact ⟨(1, 2), by unfold IsIndec; decide +kernel, Function.iterate_fixed k34_fix _⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsKupischSeries; decide +kernel
    · intro m hm; unfold HasPdimAtMost; exact D6 m (enum5 m hm)
    · unfold HasPdimAtMost; decide +kernel
    · intro i
      unfold HasIdimAtMost
      rintro ⟨m', h⟩
      rw [pow5_iff, D7 i] at h
      cases h
    · intro e he; unfold HasPdimAtMost; exact D6 e (enum5 e he.1)
    · intro i j hj m e hm he
      obtain rfl : j = 0 := by omega
      rw [pow5_iff] at hm
      have hm' : (i, kupisch23321 i) = m := Option.some.inj hm
      clear hm
      subst hm'
      rw [hull5_iff] at he
      subst he
      unfold HasPdimAtMost
      revert i
      decide +kernel
    · intro h
      have := h 3 1 (by decide) (2, 1) (1, 2) ((pow5_iff 1 _ _).2 (by decide +kernel))
        ((hull5_iff _ _).2 (by decide +kernel))
      revert this
      unfold HasPdimAtMost
      decide +kernel
