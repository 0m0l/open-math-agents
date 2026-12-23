import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1

/-!
# The five-state Černý bound

Every synchronizing automaton on five states admits a reset word of length at most
sixteen. For the hard pair-distance profiles, a finite game certificate is
checked in the kernel. A pair-distance bound of six suffices for the other case.
-/

/-
Pin's short image-compression lemma (1978, Proposition 5).
The proof pulls zero-sum functions on the image of a word back to the state space.
-/

namespace CernyProgress

variable {α Q : Type*} [Fintype Q]

/-- A short word makes the composite from a set of representatives to the fibers
of a surjection noninjective. The representatives may be any states. -/
theorem short_fiber_collision {I : Type*} [Fintype I] (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : Q → I) (hf : Function.Surjective f) (e : I → Q) (hi : 2 ≤ Fintype.card I) :
    ∃ v : List α, v.length ≤ Fintype.card Q - Fintype.card I + 1 ∧
      ¬ Function.Injective (fun i => f (M.evalFrom (e i) v)) := by
  classical
  let Z : (I → ℚ) →ₗ[ℚ] ℚ := ∑ i : I, LinearMap.proj i
  have Z_apply (g : I → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : I, x (e i) = 0 := by
    change Z (LinearMap.funLeft ℚ ℚ e x) = 0 ↔ _
    rw [Z_apply]
    rfl
  let lift : Z.ker →ₗ[ℚ] (Q → ℚ) := (LinearMap.funLeft ℚ ℚ f).comp Z.ker.subtype
  let orbit (v : List α) (g : Z.ker) : Q → ℚ := fun q => g.val (f (M.evalFrom q v))
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α) (g : Z.ker), w.length ≤ k ∧ x = orbit w g}
  have gen (w : List α) (g : Z.ker) {k} (hw : w.length ≤ k) : orbit w g ∈ V k :=
    Submodule.subset_span ⟨w, g, hw, rfl⟩
  have mono {j k : ℕ} (h : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, g, hl, rfl⟩
    exact ⟨w, g, hl.trans h, rfl⟩
  have lift_inj : Function.Injective lift :=
    (LinearMap.funLeft_injective_of_surjective ℚ ℚ f hf).comp Subtype.val_injective
  have lift_le : LinearMap.range lift ≤ V 0 := by
    rintro _ ⟨g, rfl⟩
    exact gen [] g le_rfl
  have dim0 : Fintype.card I ≤ Module.finrank ℚ (V 0) + 1 := by
    have h1 := Submodule.finrank_mono lift_le
    rw [LinearMap.finrank_range_of_inj lift_inj] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker Z
    rw [Module.finrank_pi] at h2
    have h3 := Submodule.finrank_le (LinearMap.range Z)
    rw [Module.finrank_self] at h3
    omega
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp at hzero
    omega
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  let s := f z
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ht⟩ := exists_ne s
  let g₀ : I → ℚ := fun i => (if i = s then 1 else 0) - (if i = t then 1 else 0)
  have hg₀ : g₀ ∈ Z.ker := by
    rw [LinearMap.mem_ker, Z_apply]
    simp [g₀, Finset.sum_sub_distrib]
  have escape : orbit r ⟨g₀, hg₀⟩ ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp [orbit, hz, g₀, s, Ne.symm ht] at hzero
  have ex : ∃ k : ℕ, ¬ V k ≤ H :=
    ⟨r.length, fun h => escape (h (gen r _ le_rfl))⟩
  let d := Nat.find ex
  have bad : ¬ V d ≤ H := Nat.find_spec ex
  have good {j : ℕ} (hj : j < d) : V j ≤ H := by
    by_contra h
    exact Nat.find_min ex hj h
  have strict {j : ℕ} (hj : j < d) : V j < V (j + 1) := by
    refine lt_of_le_of_ne (mono (by omega)) fun eq => ?_
    let T (a : α) := LinearMap.funLeft ℚ ℚ (fun q => M.step q a)
    have step (a : α) (x : Q → ℚ) (hx : x ∈ V j) : T a x ∈ V j := by
      have incl : (V j).map (T a) ≤ V (j+1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨w, g, hl, rfl⟩
        exact gen (a :: w) g (by simp; omega)
      rw [← eq] at incl
      exact incl ⟨x, hx, rfl⟩
    have all (w : List α) (g : Z.ker) : orbit w g ∈ V j := by
      induction w with
      | nil => exact gen [] g (by simp)
      | cons a w ih => exact step a _ ih
    exact escape (good hj (all r _))
  have dim (j : ℕ) (hj : j ≤ d) : Fintype.card I + j ≤ Module.finrank ℚ (V j) + 1 := by
    induction j with
    | zero => simpa using dim0
    | succ j ih =>
      have h := ih (by omega)
      have h' := Submodule.finrank_lt_finrank_of_lt (strict (show j < d by omega))
      omega
  have dlen : d ≤ Fintype.card Q - Fintype.card I + 1 := by
    by_cases hd : d = 0
    · simp [hd]
    have hl := dim (d-1) (by omega)
    have hr := Submodule.finrank_mono (good (show d-1 < d by omega))
    omega
  have witness : ∃ (w : List α) (g : Z.ker), w.length ≤ d ∧ orbit w g ∉ H := by
    by_contra! h
    apply bad
    apply Submodule.span_le.mpr
    rintro _ ⟨w, g, hl, rfl⟩
    exact h w g hl
  obtain ⟨w, g, hw, hbad⟩ := witness
  refine ⟨w, hw.trans dlen, fun hinj => hbad ((memH _).mpr ?_)⟩
  let p : I ≃ I := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hinj)
  calc
    ∑ i, orbit w g (e i) = ∑ i, g.val (p i) := rfl
    _ = ∑ i, g.val i := p.sum_comp _
    _ = 0 := (Z_apply _).symm.trans g.property

end CernyProgress

namespace CernyProgress

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The set of states reached when the initial state is unknown. -/
def outputs (M : DFA α Q) (u : List α) : Finset Q :=
  Finset.univ.image fun q => M.evalFrom q u

/-- Pin's 1978 compression estimate. A word reaching k states can be replaced by
a lower-rank word whose length is at most twice its length plus n - k + 1. -/
theorem pin_image_compression (M : DFA α Q) (hsync : M.IsSynchronizing) (u : List α)
    (hu : 2 ≤ (outputs M u).card) :
    ∃ w : List α, (outputs M w).card < (outputs M u).card ∧
      w.length ≤ 2 * u.length + (Fintype.card Q - (outputs M u).card) + 1 := by
  classical
  let R := outputs M u
  let f (q : Q) : R := ⟨M.evalFrom q u, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht
    exact ⟨q, Subtype.ext hq⟩
  obtain ⟨v, hv, hcoll⟩ := short_fiber_collision M hsync f hsurj Subtype.val (by simpa [R] using hu)
  let step (q : Q) := M.evalFrom (M.evalFrom q v) u
  have hnot : ¬ Set.InjOn step R := by
    intro hinj
    apply hcoll
    intro i j h
    exact Subtype.ext (hinj i.property j.property (congrArg Subtype.val h))
  have heq : outputs M (u ++ v ++ u) = R.image step := by
    ext q
    simp [outputs, R, step, DFA.evalFrom_of_append, Finset.image_image, Function.comp_def]
  refine ⟨u ++ v ++ u, ?_, ?_⟩
  · rw [heq]
    exact lt_of_le_of_ne Finset.card_image_le (fun h => hnot (Finset.injOn_of_card_image_eq h))
  · simp only [Fintype.card_coe] at hv
    simp only [List.length_append]
    change v.length ≤ Fintype.card Q - (outputs M u).card + 1 at hv
    omega

private theorem sync_of_one (M : DFA α Q) {w : List α}
    (h : (outputs M w).card ≤ 1) : M.IsSynchronizingWord w := by
  refine ⟨M.evalFrom M.start w, fun q => ?_⟩
  apply Finset.card_le_one.mp h
  · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨M.start, Finset.mem_univ _, rfl⟩

/-- Starting with a letter of rank at most four, the image reaches at most two
states within 3n - 4 letters. -/
theorem rank_two_from_four (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 4 ≤ Fintype.card Q) (a : α) (ha : (outputs M [a]).card ≤ 4) :
    ∃ v : List α, (outputs M v).card ≤ 2 ∧ v.length ≤ 3 * Fintype.card Q - 4 := by
  have three : ∃ u : List α, (outputs M u).card ≤ 3 ∧ u.length ≤ Fintype.card Q - 1 := by
    by_cases h : (outputs M [a]).card ≤ 3
    · exact ⟨[a], h, by simp; omega⟩
    obtain ⟨u, hr, hu⟩ := pin_image_compression M hsync [a] (by omega)
    simp only [List.length_singleton] at hu
    exact ⟨u, by omega, by omega⟩
  obtain ⟨u, hu, hul⟩ := three
  by_cases h : (outputs M u).card ≤ 2
  · exact ⟨u, h, by omega⟩
  obtain ⟨v, hr, hv⟩ := pin_image_compression M hsync u (by omega)
  exact ⟨v, by omega, by omega⟩

/-- An n-state synchronizing automaton with a letter of rank at most four has a
reset word of length at most 7n - 9 when n is at least four. -/
theorem rank_four_reset (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 4 ≤ Fintype.card Q) (a : α) (ha : (outputs M [a]).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 7 * Fintype.card Q - 9 := by
  obtain ⟨v, hv, hvl⟩ := rank_two_from_four M hsync hn a ha
  by_cases h : (outputs M v).card ≤ 1
  · exact ⟨v, sync_of_one M h, by omega⟩
  obtain ⟨w, hr, hw⟩ := pin_image_compression M hsync v (by omega)
  exact ⟨w, sync_of_one M (by omega), by omega⟩

private theorem cerny_rank_four_of_eight (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 8 ≤ Fintype.card Q) (a : α) (ha : (outputs M [a]).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
  obtain ⟨w, hs, hl⟩ := rank_four_reset M hsync (by omega) a ha
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨w, hs, hl.trans ?_⟩
  rw [hk]
  have h1 : 8 + k - 1 = k + 7 := by omega
  have h2 : 7 * (8 + k) - 9 = 7*k+47 := by omega
  rw [h1, h2]
  nlinarith [Nat.zero_le (k*k)]

end CernyProgress

namespace CernyProgress

variable {α Q : Type*}

/-- Any reachable exit from a finite set is reachable in at most its cardinality
steps, since a shortest exit path visits each interior state at most once. -/
private theorem short_exit {S : Type*} (A : DFA α S) (x : S) (D : Finset S)
    (hex : ∃ w : List α, A.evalFrom x w ∉ D) :
    ∃ w : List α, A.evalFrom x w ∉ D ∧ w.length ≤ D.card := by
  classical
  let P (k : ℕ) := ∃ w : List α, w.length = k ∧ A.evalFrom x w ∉ D
  have ex : ∃ k, P k := by
    obtain ⟨w, h⟩ := hex
    exact ⟨_, w, rfl, h⟩
  obtain ⟨w, hl, hout⟩ := Nat.find_spec ex
  have shortest (u : List α) (hu : A.evalFrom x u ∉ D) : w.length ≤ u.length :=
    hl ▸ Nat.find_min' ex ⟨u, rfl, hu⟩
  let s (i : ℕ) := A.evalFrom x (w.take i)
  have inside (i : ℕ) (hi : i < w.length) : s i ∈ D := by
    by_contra h
    have h' := shortest (w.take i) h
    simp [List.length_take, min_eq_left hi.le] at h'
    omega
  have different {i j : ℕ} (hij : i < j) (hj : j < w.length) : s i ≠ s j := by
    intro eq
    have hu : A.evalFrom x (w.take i ++ w.drop j) ∉ D := by
      rw [DFA.evalFrom_of_append, show A.evalFrom x (w.take i) = A.evalFrom x (w.take j) from eq,
        ← DFA.evalFrom_of_append, List.take_append_drop]
      exact hout
    have h' := shortest _ hu
    simp only [List.length_append, List.length_take, min_eq_left (hij.trans hj).le,
      List.length_drop] at h'
    omega
  have inj : Set.InjOn s ↑(Finset.range w.length) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (different h (Finset.mem_range.mp hj) eq).elim
    · exact h
    · exact (different h (Finset.mem_range.mp hi) eq.symm).elim
  have count := Finset.card_le_card_of_injOn s
    (fun i hi => inside i (Finset.mem_range.mp hi)) inj
  exact ⟨w, hout, by simpa using count⟩

variable [Fintype Q] [DecidableEq Q]

/-- At least n - rank(a) unordered pairs merge in one step under the given letter. -/
private theorem pair_reserve (M : DFA α Q) (a : α) :
    ∃ P : Finset (Finset Q), P.card = Fintype.card Q - (outputs M [a]).card ∧
      P ⊆ Finset.univ.powersetCard 2 ∧
      ∀ p ∈ P, (p.image (fun q => M.step q a)).card ≤ 1 := by
  classical
  let R := outputs M [a]
  let f (q : Q) : R := ⟨M.step q a, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
  have surj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht
    exact ⟨q, Subtype.ext hq⟩
  let g := Function.surjInv surj
  have right : Function.RightInverse g f := Function.rightInverse_surjInv surj
  let reps := Finset.univ.image g
  let rest := Finset.univ \ reps
  let pair (q : Q) : Finset Q := {q, g (f q)}
  have rep_mem (q : Q) : g (f q) ∈ reps := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have different (q : Q) (hq : q ∈ rest) : q ≠ g (f q) := by
    intro eq
    exact (Finset.mem_sdiff.mp hq).2 (eq ▸ rep_mem q)
  have inj : Set.InjOn pair rest := by
    intro p hp q _ eq
    have mem : p ∈ pair q := eq ▸ Finset.mem_insert_self p _
    rcases Finset.mem_insert.mp mem with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp hp).2 (Finset.mem_singleton.mp h ▸ rep_mem q)).elim
  refine ⟨rest.image pair, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn inj, Finset.card_sdiff_of_subset (Finset.subset_univ reps)]
    simp [reps, Finset.card_image_of_injective _ right.injective, R]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (different q hq)⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    have same : M.step (g (f q)) a = M.step q a := congrArg Subtype.val (right (f q))
    simp [pair, same]

/-- From any image containing at most two states, the pair automaton omits at
least n - rank(a) single-letter collisions before its last transition. -/
theorem pair_merge_with_reserve (M : DFA α Q) (hsync : M.IsSynchronizing)
    (a : α) (S : Finset Q) (hS : S.card ≤ 2) :
    ∃ w : List α, (S.image fun q => M.evalFrom q w).card ≤ 1 ∧
      w.length ≤ (Fintype.card Q).choose 2 - (Fintype.card Q - (outputs M [a]).card) + 1 := by
  classical
  obtain ⟨P, hP, hsub, hmerge⟩ := pair_reserve M a
  let D := Finset.univ.powersetCard 2 \ P
  let A : DFA α (Finset Q) := {
    step := fun X c => X.image (fun q => M.step q c)
    start := S
    accept := ∅ }
  have eval (X : Finset Q) (w : List α) : A.evalFrom X w = X.image fun q => M.evalFrom q w := by
    induction w generalizing X with
    | nil => simp
    | cons c w ih =>
      rw [DFA.evalFrom_cons, ih]
      simp [A, Finset.image_image, Function.comp_def]
  obtain ⟨r, z, hr⟩ := hsync
  have exit : A.evalFrom S r ∉ D := by
    intro h
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
    rw [eval] at hc
    have hle : (S.image fun q => M.evalFrom q r).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      rintro x hx y hy
      obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy
      exact (hr x').trans (hr y').symm
    omega
  obtain ⟨w, hw, hl⟩ := short_exit A S D ⟨r, exit⟩
  let X := A.evalFrom S w
  have small : X.card ≤ 2 := by
    rw [show X = _ from eval S w]
    exact Finset.card_image_le.trans hS
  have after : (X.image (fun q => M.step q a)).card ≤ 1 := by
    by_cases h : X.card ≤ 1
    · exact Finset.card_image_le.trans h
    have htwo : X ∈ Finset.univ.powersetCard 2 := Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by omega⟩
    by_contra bad
    exact hw (Finset.mem_sdiff.mpr ⟨htwo, fun hx => bad (hmerge X hx)⟩)
  refine ⟨w ++ [a], ?_, ?_⟩
  · rw [← eval, DFA.evalFrom_of_append]
    exact after
  · simp only [D, Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, Finset.card_univ, hP] at hl
    simp only [List.length_append, List.length_singleton]
    omega


/-- Černý's quadratic bound for every DFA with at least seven states and a
letter of rank at most four. -/
theorem cerny_of_rank_four (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 7 ≤ Fintype.card Q) (a : α) (ha : (outputs M [a]).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
  by_cases h8 : 8 ≤ Fintype.card Q
  · exact cerny_rank_four_of_eight M hsync h8 a ha
  have h7 : Fintype.card Q = 7 := by omega
  obtain ⟨u, hu, hul⟩ := rank_two_from_four M hsync (by omega) a ha
  obtain ⟨w, hw, hwl⟩ := pair_merge_with_reserve M hsync a (outputs M u) hu
  have hcomp : outputs M (u ++ w) = (outputs M u).image fun q => M.evalFrom q w := by
    simp [outputs, Finset.image_image, DFA.evalFrom_of_append, Function.comp_def]
  refine ⟨u ++ w, sync_of_one M (hcomp ▸ hw), ?_⟩
  rw [h7] at hul hwl ⊢
  norm_num [Nat.choose] at hul hwl ⊢
  omega

end CernyProgress

namespace CernyProgress

/-- Iterating Pin's compression estimate from an arbitrary word. The rank
parameter k may be any upper bound on the number of states reached by u. -/
theorem reset_length_of_rank {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hsync : M.IsSynchronizing) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card Q) (u : List α) (hu : (outputs M u).card ≤ k) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length + Fintype.card Q + 1 ≤ 2^(k-1) * (u.length + (Fintype.card Q-k) + 2) := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    by_cases hzero : k = 0
    · subst k
      refine ⟨u, sync_of_one M hu, ?_⟩
      simp
      omega
    have step : ∃ v : List α, (outputs M v).card ≤ k ∧
        v.length ≤ 2*u.length + (Fintype.card Q-(k+1)) + 1 := by
      by_cases small : (outputs M u).card ≤ k
      · exact ⟨u, small, by omega⟩
      obtain ⟨v, hv, hl⟩ := pin_image_compression M hsync u (by omega)
      exact ⟨v, by omega, by omega⟩
    obtain ⟨v, hv, hl⟩ := step
    obtain ⟨w, hw, hlength⟩ := ih (by omega) (by omega) v hv
    refine ⟨w, hw, hlength.trans ?_⟩
    have capacity : v.length + (Fintype.card Q-k) + 2 ≤
        2 * (u.length + (Fintype.card Q-(k+1)) + 2) := by omega
    have exp : 2^k = 2^(k-1)*2 := by
      conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
    simp only [Nat.succ_sub_one, exp, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ capacity

end CernyProgress

/- A checked bridge from a game on pair-distance profiles to the five-state reset bound. -/

namespace FiveState

abbrev Q := Fin 5
abbrev Profile := Q → Q → ℕ

/-- A map can be a letter only if it lowers each pair's merging distance by at most one. -/
def Compatible (d : Profile) (f : Q → Q) : Prop :=
  ∀ i j, d i j ≤ d (f i) (f j) + 1

/-- An action selects a pair. The adversary may play any compatible map lowering
the selected pair's merging distance by one. -/
def Wins (d : Profile) : ℕ → Finset Q → Prop
  | 0, S => S.card ≤ 1
  | t+1, S => Wins d t S ∨ ∃ x y : Q, x ≠ y ∧ ∀ f : Q → Q,
      Compatible d f → d x y = d (f x) (f y) + 1 → Wins d t (S.image f)

theorem wins_sound {A : Type*} (M : DFA A Q) (d : Profile)
    (compat : ∀ a, Compatible d (fun q => M.step q a))
    (move : ∀ x y : Q, x ≠ y → ∃ a, d x y = d (M.step x a) (M.step y a) + 1)
    (t : ℕ) (S : Finset Q) (win : Wins d t S) :
    ∃ w : List A, w.length ≤ t ∧ (S.image fun q => M.evalFrom q w).card ≤ 1 := by
  induction t generalizing S with
  | zero => exact ⟨[], le_rfl, by simpa [Wins] using win⟩
  | succ t ih =>
    rcases win with h | ⟨x, y, hxy, h⟩
    · obtain ⟨w, hw, hs⟩ := ih S h
      exact ⟨w, by omega, hs⟩
    · obtain ⟨a, ha⟩ := move x y hxy
      obtain ⟨w, hw, hs⟩ := ih _ (h _ (compat a) ha)
      exact ⟨a :: w, by simp; omega, by simpa [Finset.image_image, Function.comp_def] using hs⟩

private theorem has_merge {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (x y : Q) :
    ∃ k, ∃ w : List A, w.length = k ∧ M.evalFrom x w = M.evalFrom y w := by
  obtain ⟨w, z, hw⟩ := sync
  exact ⟨_, w, rfl, (hw x).trans (hw y).symm⟩

noncomputable def distance {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (x y : Q) : ℕ := by
  classical
  exact Nat.find (has_merge M sync x y)

theorem dist_spec {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (x y : Q) :
    ∃ w : List A, w.length = distance M sync x y ∧ M.evalFrom x w = M.evalFrom y w := by
  classical
  exact Nat.find_spec (has_merge M sync x y)

theorem dist_le {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) {x y : Q}
    (w : List A) (h : M.evalFrom x w = M.evalFrom y w) : distance M sync x y ≤ w.length := by
  classical
  exact Nat.find_min' (has_merge M sync x y) ⟨w, rfl, h⟩

theorem dist_symm {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (x y : Q) :
    distance M sync x y = distance M sync y x := by
  have le (i j : Q) : distance M sync i j ≤ distance M sync j i := by
    obtain ⟨w, hw, h⟩ := dist_spec M sync j i
    exact hw ▸ dist_le M sync w h.symm
  exact le_antisymm (le x y) (le y x)

theorem dist_eq_zero {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (x y : Q) :
    distance M sync x y = 0 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨w, hw, heq⟩ := dist_spec M sync x y
    have hw' : w = [] := List.length_eq_zero_iff.mp (hw.trans h)
    simpa [hw'] using heq
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (dist_le M sync [] (x := x) rfl)

theorem dist_compatible {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (a : A) :
    Compatible (distance M sync) (fun q => M.step q a) := by
  intro x y
  obtain ⟨w, hw, h⟩ := dist_spec M sync (M.step x a) (M.step y a)
  simpa [hw] using dist_le M sync (x := x) (y := y) (a :: w) h

theorem dist_descent {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing)
    (x y : Q) (hxy : x ≠ y) :
    ∃ a, distance M sync x y = distance M sync (M.step x a) (M.step y a) + 1 := by
  obtain ⟨w, hw, h⟩ := dist_spec M sync x y
  cases w with
  | nil => exact False.elim (hxy h)
  | cons a w =>
    refine ⟨a, le_antisymm (dist_compatible M sync a x y) ?_⟩
    have := dist_le M sync (x := M.step x a) (y := M.step y a) w h
    simp only [List.length_cons] at hw
    omega

/-- The ten unordered pairs in the order used by the certificate generator. -/
def edges : Fin 10 → Q × Q := ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

theorem edges_cover : ∀ x y : Q, x ≠ y →
    ∃ i : Fin 10, edges i = (x,y) ∨ edges i = (y,x) := by decide

structure Feasible (d : Profile) : Prop where
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  step : ∀ x y, x ≠ y → ∃ f : Q → Q, Compatible d f ∧ d x y = d (f x) (f y) + 1

theorem feasible_dist {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) :
    Feasible (distance M sync) := by
  refine ⟨dist_eq_zero M sync, dist_symm M sync, ?_⟩
  intro x y h
  obtain ⟨a, ha⟩ := dist_descent M sync x y h
  exact ⟨_, dist_compatible M sync a, ha⟩

theorem Feasible.all_levels {d : Profile} (F : Feasible d) (x y : Q) (k : ℕ) (hk : k ≤ d x y) :
    ∃ i j : Q, d i j = k := by
  by_cases h : k = d x y
  · exact ⟨x, y, h.symm⟩
  have ne : x ≠ y := fun he => by have := (F.zero x y).mpr he; omega
  obtain ⟨f, _, hf⟩ := F.step x y ne
  exact F.all_levels (f x) (f y) k (by omega)
termination_by d x y

theorem Feasible.bounded {d : Profile} (F : Feasible d) (x y : Q) : d x y ≤ 10 := by
  classical
  let vals := Finset.univ.image (fun i : Fin 10 => d (edges i).1 (edges i).2)
  have sub : Finset.Icc 1 (d x y) ⊆ vals := by
    intro k hk
    obtain ⟨hp, hl⟩ := Finset.mem_Icc.mp hk
    obtain ⟨a, b, hab⟩ := F.all_levels x y k hl
    have ne : a ≠ b := fun he => by have := (F.zero a b).mpr he; omega
    obtain ⟨i, hi|hi⟩ := edges_cover a b ne
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simpa [hi] using hab⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simpa [hi, F.symm b a] using hab⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa [Nat.card_Icc] using h

end FiveState

namespace FiveState

def relabel (d : Profile) (p : Equiv.Perm Q) : Profile := fun x y => d (p x) (p y)

/-- Encode a predicate on the ten unordered pairs as a ten-bit mask. -/
def pairMask (p : Fin 10 → Bool) : ℕ :=
  (List.finRange 10).foldr (fun i rest => if p i then (2^i.val) ||| rest else rest) 0

theorem testBit_pairMask (p : Fin 10 → Bool) (j : ℕ) :
    (pairMask p).testBit j = decide (∃ i : Fin 10, i.val = j ∧ p i) := by
  have aux (xs : List (Fin 10)) : (xs.foldr (fun i rest => if p i then (2^i.val) ||| rest else rest) 0).testBit j =
      decide (∃ i ∈ xs, i.val = j ∧ p i) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      by_cases hp : p i
      · simp [hp, ih, Nat.testBit_or, Nat.testBit_two_pow]
      · simp [hp, ih]
  simpa [pairMask] using aux (List.finRange 10)

def layerMask (d : Profile) (k : Fin 10) : ℕ :=
  pairMask (fun i => decide (d (edges i).1 (edges i).2 = k.val + 1))

/-- No state permutation preserving earlier layers makes the current layer smaller. -/
def Canonical (d : Profile) : Prop :=
  ∀ (p : Equiv.Perm Q) (k : Fin 10),
    (∀ j < k, layerMask d j = layerMask (relabel d p) j) →
      layerMask d k ≤ layerMask (relabel d p) k

theorem exists_canonical (d : Profile) : ∃ p : Equiv.Perm Q, Canonical (relabel d p) := by
  classical
  let key (p : Equiv.Perm Q) : Lex (Fin 10 → ℕ) := toLex (layerMask (relabel d p))
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ key Finset.univ_nonempty
  refine ⟨p, fun q k h => ?_⟩
  have le := hp (q.trans p) (Finset.mem_univ _)
  exact Pi.apply_le_of_toLex le h

theorem Feasible.relabelled {d : Profile} (F : Feasible d) (p : Equiv.Perm Q) :
    Feasible (relabel d p) := by
  refine ⟨fun x y => (F.zero _ _).trans p.injective.eq_iff, fun x y => F.symm _ _, ?_⟩
  intro x y hxy
  obtain ⟨f, h, heq⟩ := F.step (p x) (p y) (p.injective.ne hxy)
  let g (q : Q) := p.symm (f (p q))
  refine ⟨g, fun i j => ?_, ?_⟩
  · simpa [relabel, g] using h (p i) (p j)
  · simpa [relabel, g] using heq

theorem wins_relabel (d : Profile) (p : Equiv.Perm Q) (t : ℕ) (S : Finset Q)
    (h : Wins (relabel d p) t S) : Wins d t (S.image p) := by
  induction t generalizing S with
  | zero => exact Finset.card_image_le.trans h
  | succ t ih =>
    rcases h with old | ⟨x, y, hxy, next⟩
    · exact Or.inl (ih _ old)
    refine Or.inr ⟨p x, p y, p.injective.ne hxy, ?_⟩
    intro f hf heq
    let g (q : Q) := p.symm (f (p q))
    have hcompat : Compatible (relabel d p) g := by
      intro i j
      simpa [relabel, g] using hf (p i) (p j)
    have hlower : relabel d p x y = relabel d p (g x) (g y) + 1 := by
      simpa [relabel, g] using heq
    simpa [Finset.image_image, Function.comp_def, g] using ih _ (next g hcompat hlower)

/-- What the finite certificate must establish for canonical, feasible profiles. -/
def HardGameBound : Prop :=
  ∀ d : Profile, Feasible d → Canonical d → (∃ x y, 6 ≤ d x y) → Wins d 16 Finset.univ

/-- A verified game bound on canonical profiles implies the five-state hard-pair
case for arbitrary state and alphabet types. -/
theorem reset_of_large_profile (cut : ℕ)
    (check : ∀ d : Profile, Feasible d → Canonical d → (∃ x y, cut ≤ d x y) → Wins d 16 Finset.univ)
    {A σ : Type*} [Fintype σ]
    (M : DFA A σ) (hn : Fintype.card σ = 5) (sync : M.IsSynchronizing)
    (hard : ¬ ∀ x y, ∃ w : List A, M.evalFrom x w = M.evalFrom y w ∧ w.length < cut) :
    ∃ w : List A, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  let e : σ ≃ Q := (Fintype.equivFin σ).trans (finCongr hn)
  let B : DFA A Q := {
    step := fun i a => e (M.step (e.symm i) a)
    start := e M.start
    accept := ∅ }
  have transport (x : σ) (w : List A) : B.evalFrom (e x) w = e (M.evalFrom x w) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih => simpa [DFA.evalFrom_cons, B] using ih (M.step x a)
  obtain ⟨r, z, hr⟩ := sync
  have bs : B.IsSynchronizing := by
    refine ⟨r, e z, fun i => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective i
    rw [transport, hr]
  let d := distance B bs
  have hd : ∃ x y, cut ≤ d x y := by
    by_contra! h
    apply hard
    intro x y
    obtain ⟨w, hw, hm⟩ := dist_spec B bs (e x) (e y)
    have hsmall := h (e x) (e y)
    refine ⟨w, e.injective ?_, by change w.length = d (e x) (e y) at hw; omega⟩
    simpa only [transport] using hm
  obtain ⟨p, hp⟩ := exists_canonical d
  have hard' : ∃ x y, cut ≤ relabel d p x y := by
    obtain ⟨x, y, h⟩ := hd
    exact ⟨p.symm x, p.symm y, by simpa [relabel] using h⟩
  have winn := check _ ((feasible_dist B bs).relabelled p) hp hard'
  have win : Wins d 16 Finset.univ := by
    simpa [Finset.image_univ_of_surjective p.surjective] using wins_relabel d p 16 _ winn
  obtain ⟨w, hl, hs⟩ := wins_sound B d (dist_compatible B bs) (dist_descent B bs) 16 _ win
  refine ⟨w, ⟨M.evalFrom M.start w, fun x => e.injective ?_⟩, by simpa [hn] using hl⟩
  rw [← transport, ← transport]
  apply Finset.card_le_one.mp hs <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)


theorem reset_of_hard_game (check : HardGameBound) {A σ : Type*} [Fintype σ]
    (M : DFA A σ) (hn : Fintype.card σ = 5) (sync : M.IsSynchronizing)
    (hard : ¬ ∀ x y, ∃ w : List A, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) :
    ∃ w : List A, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  apply reset_of_large_profile 6 check M hn sync
  intro short
  apply hard
  intro x y
  obtain ⟨w, h, hl⟩ := short x y
  exact ⟨w, h, by omega⟩

end FiveState

namespace FiveState.Replay

/-- The five base-5 digits, from least significant upwards, are the five images. -/
def coordinate (m q : Nat) : Nat := m / 5^q % 5

def imageMask (m s : Nat) : Nat :=
  (List.range 5).foldl (fun t q => if s.testBit q then t ||| (1 <<< coordinate m q) else t) 0

structure Letter where
  code : Nat
  /-- The p-th bit is set if this map reduces the p-th pair's distance by one. -/
  desc : Nat
deriving Inhabited, Repr

/-- Actions spoiled by at least one possible letter. The ten actions request
descent of one of the ten pairs (lexicographic ordering). -/
def spoiled (letters : List Letter) (s winning : Nat) : Nat :=
  letters.foldl (fun bad f =>
    if winning.testBit (imageMask f.code s) then bad else bad ||| f.desc) 0

def step (letters : List Letter) (winning : Nat) : Nat :=
  (List.range 32).foldl (fun acc s =>
    if spoiled letters s winning != 1023 then acc ||| (1 <<< s) else acc) winning

/-- The empty subset and the five singletons. -/
def base : Nat := 65815

def game (letters : List Letter) : Nat → Nat
  | 0 => base
  | k + 1 => step letters (game letters k)

end FiveState.Replay

/- Soundness of the five-state bitset game for synchronized state subsets. -/

namespace FiveState.Replay

/-- State action of a base-five letter code. -/
def action (m : ℕ) (q : Q) : Q :=
  ⟨coordinate m q, Nat.mod_lt _ (by decide : 0 < 5)⟩

/-- Every possible reply to an action occurs in the numerical game table. -/
def Covers (d : Profile) (letters : List Letter) : Prop :=
  ∀ (i : Fin 10) (f : Q → Q), Compatible d f →
    d (edges i).1 (edges i).2 = d (f (edges i).1) (f (edges i).2) + 1 →
      ∃ l ∈ letters, l.desc.testBit i = true ∧ action l.code = f

private theorem bit_fold {α : Type*} (xs : List α) (take : α → Bool) (flags : α → ℕ)
    (i initial : ℕ) :
    (xs.foldl (fun acc x => if take x then acc ||| flags x else acc) initial).testBit i = true ↔
      initial.testBit i = true ∨ ∃ x ∈ xs, take x = true ∧ (flags x).testBit i = true := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih =>
    cases h : take x <;> simp [List.foldl_cons, h, ih, Nat.testBit_or, or_assoc]

private theorem singleton_bit (i j : ℕ) :
    (1 <<< i : ℕ).testBit j = true ↔ i = j := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

/-- Bit positions of a state subset in the game. -/
def mask (S : Finset Q) : ℕ :=
  (List.finRange 5).foldl
    (fun acc q => if decide (q ∈ S) then acc ||| (1 <<< (q : ℕ)) else acc) 0

theorem mask_bit (S : Finset Q) (i : ℕ) :
    (mask S).testBit i = true ↔ ∃ q ∈ S, (q : ℕ) = i := by
  unfold mask
  rw [bit_fold _ (fun q => decide (q ∈ S)) (fun q => 1 <<< (q : ℕ))]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and,
    decide_eq_true_eq, singleton_bit]

theorem mask_image (m : ℕ) (S : Finset Q) :
    imageMask m (mask S) = mask (S.image (action m)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [imageMask, bit_fold, mask_bit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, mask_bit,
    singleton_bit, Finset.mem_image]
  constructor
  · rintro ⟨q, _, ⟨x, hx, rfl⟩, heq⟩
    exact ⟨action m x, ⟨x, hx, rfl⟩, heq⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, heq⟩
    exact ⟨x, x.isLt, ⟨x, hx, rfl⟩, heq⟩

theorem spoiled_bit (letters : List Letter) (s w i : ℕ) :
    (spoiled letters s w).testBit i = true ↔
      ∃ l ∈ letters, w.testBit (imageMask l.code s) = false ∧ l.desc.testBit i = true := by
  unfold spoiled
  have eq : (fun (acc : ℕ) (l : Letter) =>
      if w.testBit (imageMask l.code s) then acc else acc ||| l.desc) =
      (fun acc l => if !(w.testBit (imageMask l.code s)) then acc ||| l.desc else acc) := by
    funext acc l
    cases w.testBit (imageMask l.code s) <;> rfl
  rw [eq, bit_fold]
  simp

private theorem spoiled_lt (ls : List Letter) (hl : ∀ l ∈ ls, l.desc < 1024)
    (s w : ℕ) : spoiled ls s w < 1024 := by
  unfold spoiled
  generalize h : 0 = a
  have ha : a < 1024 := by omega
  clear h
  induction ls generalizing a with
  | nil => simpa
  | cons l ls ih =>
    apply ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    dsimp only
    split
    · exact ha
    · exact Nat.or_lt_two_pow (n := 10) ha (hl l List.mem_cons_self)

private theorem missing_bit (x : ℕ) (hx : x < 1024) (ne : x ≠ 1023) :
    ∃ i : Fin 10, x.testBit i = false := by
  exact (by decide +kernel : ∀ v : Fin 1024, (v : ℕ) ≠ 1023 →
      ∃ i : Fin 10, v.val.testBit i = false) ⟨x, hx⟩ ne

private theorem step_bit (ls : List Letter) (w s : ℕ) :
    (step ls w).testBit s = true →
      w.testBit s = true ∨ spoiled ls s w ≠ 1023 := by
  unfold step
  rw [bit_fold]
  intro h
  rcases h with old | ⟨k, _, hk, hit⟩
  · exact Or.inl old
  · have eq := (singleton_bit k s).1 hit
    subst k
    exact Or.inr (by simpa using hk)

theorem step_accepts (ls : List Letter) (w s : ℕ) (hs : s < 32)
    (h : spoiled ls s w ≠ 1023) : (step ls w).testBit s = true := by
  unfold step
  rw [bit_fold]
  exact Or.inr ⟨s, List.mem_range.mpr hs, by simpa using h, (singleton_bit s s).2 rfl⟩

theorem step_preserves (ls : List Letter) (w s : ℕ) (h : w.testBit s = true) :
    (step ls w).testBit s = true := by
  unfold step
  rw [bit_fold]
  exact Or.inl h

theorem imageMask_lt (code s : ℕ) : imageMask code s < 32 := by
  unfold imageMask
  have aux (qs : List ℕ) (a : ℕ) (ha : a < 32) :
      (qs.foldl (fun t q => if s.testBit q then t ||| (1 <<< coordinate code q) else t) a) < 32 := by
    induction qs generalizing a with
    | nil => exact ha
    | cons q qs ih =>
      apply ih
      dsimp only
      split
      · apply Nat.or_lt_two_pow (n := 5) ha
        have hc : coordinate code q < 5 := Nat.mod_lt _ (by decide)
        simpa [Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (by decide : 1 < 2) hc
      · exact ha
  exact aux _ 0 (by decide)

private theorem edges_ne (i : Fin 10) : (edges i).1 ≠ (edges i).2 := by
  exact (by decide : ∀ k, (edges k).1 ≠ (edges k).2) i

theorem wins_of_game {d : Profile} {ls : List Letter} (covers : Covers d ls)
    (small : ∀ l ∈ ls, l.desc < 1024) (t : ℕ) (S : Finset Q)
    (win : (game ls t).testBit (mask S) = true) : Wins d t S := by
  induction t generalizing S with
  | zero =>
    exact (by decide +kernel : ∀ S : Finset Q, base.testBit (mask S) = true → S.card ≤ 1) S win
  | succ t ih =>
    rcases step_bit _ _ _ win with old | move
    · exact Or.inl (ih _ old)
    · obtain ⟨i, hi⟩ := missing_bit _ (spoiled_lt ls small _ _) move
      refine Or.inr ⟨(edges i).1, (edges i).2, edges_ne i, ?_⟩
      intro f hf hstep
      obtain ⟨l, mem, dec, rfl⟩ := covers i f hf hstep
      apply ih
      rw [← mask_image]
      by_contra! lost
      have hit := (spoiled_bit ls (mask S) (game ls t) i).2 ⟨l, mem, Bool.eq_false_iff.mpr lost, dec⟩
      simp [hi] at hit

theorem full_wins_of_game {d : Profile} {ls : List Letter} (covers : Covers d ls)
    (small : ∀ l ∈ ls, l.desc < 1024) (win : (game ls 16).testBit 31 = true) :
    Wins d 16 Finset.univ := by
  have eq : mask Finset.univ = 31 := by decide +kernel
  exact wins_of_game covers small 16 Finset.univ (by simpa only [eq] using win)

end FiveState.Replay

namespace FiveState.Replay

def endpoints : Array (Nat × Nat) :=
  #[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def pairIndex (q r : Nat) : Nat :=
  (#[10,0,1,2,3, 0,10,4,5,6, 1,4,10,7,8, 2,5,7,10,9, 3,6,8,9,10] : Array Nat)[q*5+r]!

def pairImage (m p : Nat) : Nat :=
  let e := endpoints[p]!
  pairIndex (coordinate m e.1) (coordinate m e.2)

/-- Preimage on unordered pairs, with bit 10 of the argument standing for the diagonal. -/
def back (m frontier : Nat) : Nat :=
  (List.range 10).foldl (fun x p =>
    if frontier.testBit (pairImage m p) then x ||| (1 <<< p) else x) 0

def advance (seen frontier layer : Nat) (letters : List Letter) : List Letter :=
  letters.filterMap fun f =>
    let fresh := back f.code frontier &&& (1023 ^^^ seen)
    if fresh &&& layer == fresh then some { f with desc := f.desc ||| fresh } else none

def supported (letters : List Letter) (seen : Nat) : Bool :=
  letters.foldl (fun s f => s ||| f.desc) 0 == seen

def pairCount (s : Nat) : Nat := (List.range 10).countP s.testBit

def submasks (remaining : Nat) : List Nat :=
  (List.range 10).foldl (fun current p =>
    if remaining.testBit p then current ++ current.map (fun z => z ||| (1 <<< p))
    else current) [0]

def initialLetters : List Letter := (List.range 3125).map fun c => ⟨c,0⟩

def isPermutation (code : Nat) : Bool := imageMask code 31 == 31
def renamings : List Nat := (List.range 3125).filter isPermutation

def acceptable (group : List Nat) (layer : Nat) : Bool :=
  group.all fun m => layer ≤ back m layer

def stabilizer (group : List Nat) (layer : Nat) : List Nat :=
  group.filter fun m => layer == back m layer

def visit (minimumDiameter : Nat) : Nat → Nat → Nat → List Letter → List Nat → Bool
  | 0, seen, _, alphabet, _ =>
      seen != 1023 || (game alphabet 16).testBit 31
  | fuel + 1, seen, frontier, alphabet, group =>
      if seen == 1023 then (game alphabet 16).testBit 31 else
      let remaining := 1023 ^^^ seen
      (submasks remaining).all fun layer =>
        if layer == 0 || pairCount (remaining ^^^ layer) + (10 - fuel) < minimumDiameter ||
            !acceptable group layer then true
        else
          let next := advance seen frontier layer alphabet
          let assigned := seen ||| layer
          !supported next assigned ||
            visit minimumDiameter fuel assigned layer next (stabilizer group layer)

def fiveChecked : Bool := visit 7 10 0 1024 initialLetters renamings

end FiveState.Replay

/- Coverage of compatible maps while constructing the genuine pair-distance layers. -/

namespace FiveState.Replay

def pairDist (d : Profile) (i : Fin 10) := d (edges i).1 (edges i).2

structure InductiveCoverage (d : Profile) (k seen : ℕ) (ls : List Letter) : Prop where
  maps : ∀ f : Q → Q, Compatible d f → ∃ l ∈ ls, action l.code = f ∧
    ∀ i : Fin 10, pairDist d i ≤ k →
      pairDist d i = d (f (edges i).1) (f (edges i).2) + 1 → l.desc.testBit i = true
  assigned : ∀ l ∈ ls, ∀ j, l.desc.testBit j = true → seen.testBit j = true

private theorem exists_code (f : Q → Q) : ∃ m < 3125, action m = f := by
  let m := (f 0).val + 5*(f 1).val + 25*(f 2).val + 125*(f 3).val + 625*(f 4).val
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  have h4 := (f 4).isLt
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  funext q
  apply Fin.ext
  have qcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := (by decide : ∀ t : Q,
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) q
  rcases qcases with rfl|rfl|rfl|rfl|rfl <;> norm_num [action, coordinate, m] <;> omega

theorem coverage_initial (d : Profile) : InductiveCoverage d 0 0 initialLetters := by
  constructor
  · intro f _
    obtain ⟨m, hm, hf⟩ := exists_code f
    refine ⟨⟨m, 0⟩, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, hf, ?_⟩
    intro i old eq
    omega
  · intro l hl j
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl
    exact id

private theorem filtered_or_bit {α : Type*} (xs : List α) (take : α → Bool)
    (flags : α → ℕ) (j a : ℕ) :
    (xs.foldl (fun z x => if take x then z ||| flags x else z) a).testBit j = true ↔
      a.testBit j = true ∨ ∃ x ∈ xs, take x = true ∧ (flags x).testBit j = true := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => cases h : take x <;> simp [List.foldl_cons, h, ih, Nat.testBit_or, or_assoc]

theorem back_bit (m t j : ℕ) :
    (back m t).testBit j = true ↔ j < 10 ∧ t.testBit (pairImage m j) = true := by
  unfold back
  rw [filtered_or_bit _ (fun i => t.testBit (pairImage m i)) (fun i => 1 <<< i)]
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem fresh_bit {seen frontier m j : ℕ} :
    (back m frontier &&& (1023 ^^^ seen)).testBit j = true ↔
    j < 10 ∧ frontier.testBit (pairImage m j) = true ∧ seen.testBit j = false := by
  rw [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, back_bit]
  have all : (1023 : ℕ).testBit j = decide (j < 10) := Nat.testBit_two_pow_sub_one 10 j
  by_cases h : j < 10 <;> simp [h, all]

private theorem add_filter {ls : List Letter} {l : Letter} (hl : l ∈ ls)
    (seen frontier layer : ℕ)
    (h : (back l.code frontier &&& (1023 ^^^ seen)) &&& layer =
      (back l.code frontier &&& (1023 ^^^ seen))) :
    {l with desc := l.desc ||| (back l.code frontier &&& (1023 ^^^ seen))} ∈
      advance seen frontier layer ls := by
  apply List.mem_filterMap.mpr
  exact ⟨l, hl, by simp [h]⟩

theorem coverage_advance {d : Profile} {k seen frontier layer : ℕ} {ls : List Letter}
    (_F : Feasible d) (c : InductiveCoverage d k seen ls)
    (seenSpec : ∀ i : Fin 10, seen.testBit i = true ↔ pairDist d i ≤ k)
    (frontSpec : ∀ (m : ℕ) (i : Fin 10), frontier.testBit (pairImage m i) = true ↔
      d (action m (edges i).1) (action m (edges i).2) = k)
    (layerSpec : ∀ i : Fin 10, layer.testBit i = true ↔ pairDist d i = k+1) :
    InductiveCoverage d (k+1) (seen ||| layer) (advance seen frontier layer ls) := by
  constructor
  · intro f hf
    obtain ⟨l, hl, act, prev⟩ := c.maps f hf
    let fresh := back l.code frontier &&& (1023 ^^^ seen)
    have sub (j : ℕ) (hj : fresh.testBit j = true) : layer.testBit j = true := by
      obtain ⟨lt, ht, hs⟩ := fresh_bit.mp hj
      let i : Fin 10 := ⟨j, lt⟩
      have target := (frontSpec l.code i).mp ht
      rw [act] at target
      have xy := hf (edges i).1 (edges i).2
      have above : ¬ pairDist d i ≤ k := fun low => by
        have := (seenSpec i).mpr low
        simp [i, hs] at this
      apply (layerSpec i).mpr
      change pairDist d i ≤ _ at xy
      omega
    have eq : fresh &&& layer = fresh := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and]
      cases v : fresh.testBit j <;> simp [sub, v]
    refine ⟨{l with desc := l.desc ||| fresh}, add_filter hl seen frontier layer eq, act, ?_⟩
    intro i hi heq
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases old : pairDist d i ≤ k
    · exact Or.inl (prev i old heq)
    · right
      apply fresh_bit.mpr
      refine ⟨i.isLt, (frontSpec l.code i).mpr ?_, ?_⟩
      · rw [act]
        omega
      · cases b : seen.testBit i with
        | false => rfl
        | true => exact False.elim (old ((seenSpec i).mp b))
  · intro m hm j hj
    obtain ⟨l, hl, ok⟩ := List.mem_filterMap.mp hm
    simp only at ok
    split at ok
    next keep =>
      obtain rfl := Option.some.inj ok
      rw [Nat.testBit_or, Bool.or_eq_true] at hj ⊢
      rcases hj with prior | fresh
      · exact Or.inl (c.assigned l hl j prior)
      · right
        have h := congrArg (fun x : ℕ => x.testBit j) (eq_of_beq keep)
        simpa only [Nat.testBit_and, fresh, Bool.true_and] using h
    next => contradiction

theorem coverage_terminal {d : Profile} {k seen : ℕ} {ls : List Letter} (_F : Feasible d)
    (c : InductiveCoverage d k seen ls) (ht : ∀ i : Fin 10, pairDist d i ≤ k) :
    Covers d ls := by
  intro i f hf hd
  obtain ⟨l, hl, act, prev⟩ := c.maps f hf
  exact ⟨l, hl, prev i (ht i) hd, act⟩

theorem coverage_small {d : Profile} {k seen : ℕ} {ls : List Letter}
    (c : InductiveCoverage d k seen ls) (hseen : seen < 1024) : ∀ l ∈ ls, l.desc < 1024 := by
  intro l hl
  exact (Nat.le_of_testBit (c.assigned l hl)).trans_lt hseen

private theorem pairImage_eq (m : ℕ) (i : Fin 10) :
    pairImage m i = pairIndex (action m (edges i).1).val (action m (edges i).2).val := by
  have same : endpoints[i.val]! = ((edges i).1.val, (edges i).2.val) :=
    (by decide : ∀ t : Fin 10, endpoints[t.val]! = ((edges t).1.val, (edges t).2.val)) i
  simp [pairImage, same, action]

private theorem lookup_pair (x y : Q) (hne : x ≠ y) :
    ∃ t : Fin 10, t.val = pairIndex x y ∧ (edges t = (x,y) ∨ edges t = (y,x)) := by
  exact (by decide : ∀ x y : Q, x ≠ y → ∃ t : Fin 10,
    t.val = pairIndex x y ∧ (edges t = (x,y) ∨ edges t = (y,x))) x y hne

theorem diagonal_pairImage {d : Profile} (F : Feasible d) (m : ℕ) (i : Fin 10) :
    (1024 : ℕ).testBit (pairImage m i) = true ↔
      d (action m (edges i).1) (action m (edges i).2) = 0 := by
  rw [pairImage_eq, F.zero]
  exact (by decide : ∀ x y : Q, (1024 : ℕ).testBit (pairIndex x y) = true ↔ x = y) _ _

theorem layer_pairImage {d : Profile} (F : Feasible d) (j : Fin 10) (m : ℕ) (i : Fin 10) :
    (layerMask d j).testBit (pairImage m i) = true ↔
      d (action m (edges i).1) (action m (edges i).2) = j.val + 1 := by
  rw [pairImage_eq]
  generalize action m (edges i).1 = x
  generalize action m (edges i).2 = y
  simp only [layerMask, testBit_pairMask, decide_eq_true_eq]
  by_cases h : x = y
  · subst y
    have hi : pairIndex x x = 10 := (by decide : ∀ q : Q, pairIndex q q = 10) x
    simp only [hi, (F.zero x x).2 rfl, Nat.zero_ne_add_one, iff_false]
    rintro ⟨t, ht, _⟩
    omega
  · obtain ⟨t, ht, edge⟩ := lookup_pair x y h
    have val : d (edges t).1 (edges t).2 = d x y := by
      rcases edge with eq | eq
      · simp [eq]
      · simpa only [eq] using F.symm y x
    constructor
    · rintro ⟨u, hu, eq⟩
      obtain rfl : u = t := Fin.ext (hu.trans ht.symm)
      rwa [val] at eq
    · exact fun eq => ⟨t, ht, val.trans eq⟩

theorem coverage_supported {d : Profile} {k seen : ℕ} {ls : List Letter}
    (F : Feasible d) (c : InductiveCoverage d k seen ls) (hseen : seen < 1024)
    (seenSpec : ∀ i : Fin 10, seen.testBit i = true ↔ pairDist d i ≤ k) :
    supported ls seen = true := by
  unfold supported
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  have sumBits := filtered_or_bit ls (fun _ => true) Letter.desc j 0
  simp at sumBits
  rw [sumBits]
  constructor
  · rintro ⟨l, hl, hj⟩
    exact c.assigned l hl j hj
  · intro on
    have lt : j < 10 := by
      by_contra! ge
      have b : seen < 2^j := hseen.trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) ge)
      simp [Nat.testBit_lt_two_pow b] at on
    let i : Fin 10 := ⟨j, lt⟩
    have neq : (edges i).1 ≠ (edges i).2 := (by decide : ∀ t, (edges t).1 ≠ (edges t).2) i
    obtain ⟨f, hf, hd⟩ := F.step _ _ neq
    obtain ⟨l, hl, _, prev⟩ := c.maps f hf
    exact ⟨l, hl, prev i ((seenSpec i).mp on) hd⟩

end FiveState.Replay

/- Traversal of the actual distance layers through the finite checker. -/

namespace FiveState.Replay

private theorem maskBit (d : Profile) (j i : Fin 10) :
    (layerMask d j).testBit i = true ↔ d (edges i).1 (edges i).2 = j.val + 1 := by
  simp only [layerMask, testBit_pairMask, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, h⟩
    exact Fin.ext hk ▸ h
  · exact fun h => ⟨i, rfl, h⟩

private theorem layer_small (d : Profile) (j : Fin 10) : layerMask d j < 1024 := by
  apply Nat.lt_pow_two_of_testBit (n := 10)
  intro i hi
  simp only [layerMask, testBit_pairMask, decide_eq_false_iff_not, not_exists]
  rintro k ⟨h, _⟩
  omega

private theorem member_submasks (s t : ℕ) (ht : t < 1024)
    (included : ∀ p : ℕ, t.testBit p = true → s.testBit p = true) :
    t ∈ submasks s := by
  let extend (ps : List Nat) (initial : Nat) :=
    ps.foldl (fun z p => if t.testBit p then z ||| (1 <<< p) else z) initial
  have mem (ps : List Nat) (acc : List Nat) {z : ℕ} (hz : z ∈ acc) :
      extend ps z ∈ ps.foldl (fun (xs : List Nat) p =>
        if s.testBit p then xs ++ xs.map (fun z => z ||| (1 <<< p)) else xs) acc := by
    induction ps generalizing acc z with
    | nil => exact hz
    | cons p ps ih =>
      dsimp [extend] at *
      by_cases hp : t.testBit p = true
      · simp only [hp, included p hp, if_true]
        exact ih _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨z, hz, rfl⟩)))
      · have hpt : t.testBit p = false := Bool.eq_false_iff.mpr hp
        cases hsp : s.testBit p
        · simpa [hpt, hsp] using ih acc hz
        · simp [hpt]
          exact ih _ (List.mem_append.mpr (Or.inl hz))
  have assemble : extend (List.range 10) 0 = t := by
    exact (by decide +kernel : ∀ v : Fin 1024,
      (List.range 10).foldl (fun z p => if v.val.testBit p then z ||| (1 <<< p) else z) 0 = v.val) ⟨t,ht⟩
  rw [← assemble]
  exact mem (List.range 10) [0] (List.mem_singleton_self 0)

private theorem count_filter (s : ℕ) :
    pairCount s = ((Finset.univ : Finset (Fin 10)).filter (fun i : Fin 10 => s.testBit i.val)).card := by
  unfold pairCount
  rw [show List.range 10 = (List.finRange 10).map Fin.val by decide, List.countP_map]
  exact (by decide +kernel : ∀ f : Fin 10 → Bool,
    (List.finRange 10).countP f = (Finset.univ.filter (fun i : Fin 10 => f i)).card)
    (fun i : Fin 10 => s.testBit i.val)

private theorem bit1023 (j : ℕ) : (1023 : ℕ).testBit j = decide (j < 10) := by
  exact Nat.testBit_two_pow_sub_one 10 j

private theorem xor_remaining (seen layer : Nat) (i : Fin 10)
    (hseen : seen.testBit i = false) (hl : layer.testBit i = false) :
    ((1023 ^^^ seen) ^^^ layer).testBit i = true := by
  simp [Nat.testBit_xor, bit1023, hseen, hl, i.isLt]

private theorem enough_unassigned {d : Profile} (F : Feasible d)
    (hard : ∃ x y, 7 ≤ d x y) {k seen layer : ℕ}
    (old : ∀ i : Fin 10, seen.testBit i = true ↔ d (edges i).1 (edges i).2 ≤ k)
    (next : ∀ i : Fin 10, layer.testBit i = true ↔ d (edges i).1 (edges i).2 = k+1) :
    7 ≤ pairCount ((1023 ^^^ seen) ^^^ layer) + (k+1) := by
  classical
  obtain ⟨x, y, hd⟩ := hard
  let left := (Finset.univ : Finset (Fin 10)).filter
    (fun i : Fin 10 => (((1023 ^^^ seen) ^^^ layer).testBit i.val))
  let remValues := left.image (fun i => d (edges i).1 (edges i).2)
  have cover : Finset.Icc (k+2) 7 ⊆ remValues := by
    intro n hn
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨a,b,hab⟩ := F.all_levels x y n (hi.trans hd)
    have ne : a ≠ b := fun he => by have := (F.zero a b).mpr he; omega
    obtain ⟨i, edge⟩ := edges_cover a b ne
    have val : d (edges i).1 (edges i).2 = n := by
      rcases edge with h|h
      · simpa [h] using hab
      · simpa [h, F.symm b a] using hab
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, val⟩
    apply xor_remaining
    · apply Bool.eq_false_iff.mpr
      intro b; have := (old i).mp b; omega
    · apply Bool.eq_false_iff.mpr
      intro b; have := (next i).mp b; omega
  have count := (Finset.card_le_card cover).trans Finset.card_image_le
  change (Finset.Icc (k+2) 7).card ≤ left.card at count
  rw [Nat.card_Icc] at count
  rw [count_filter]
  change 7 ≤ left.card + (k+1)
  omega

private theorem high_bit {n j : ℕ} (hn : n < 1024) (hj : 10 ≤ j) : n.testBit j = false :=
  Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj))

private theorem all_seen {seen : ℕ} (hs : seen < 1024)
    (all : ∀ i : Fin 10, seen.testBit i = true) : seen = 1023 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit1023]
  by_cases hj : j < 10
  · simpa [hj] using all ⟨j,hj⟩
  · simp [hj, high_bit hs (by omega : 10 ≤ j)]

private theorem some_next {d : Profile} (F : Feasible d) {seen k : ℕ}
    (hs : seen < 1024) (unfinished : seen ≠ 1023) (hk : k < 10)
    (old : ∀ i : Fin 10, seen.testBit i = true ↔ pairDist d i ≤ k) :
    layerMask d ⟨k,hk⟩ ≠ 0 := by
  by_contra hzero
  apply unfinished
  apply all_seen hs
  intro i
  apply (old i).2
  by_contra! h
  obtain ⟨x,y,he⟩ := F.all_levels (edges i).1 (edges i).2 (k+1) h
  have ne : x ≠ y := fun eq => by have := (F.zero x y).mpr eq; omega
  obtain ⟨j, he'⟩ := edges_cover x y ne
  have val : pairDist d j = k+1 := by
    rcases he' with eq|eq
    · simpa [pairDist, eq] using he
    · simpa [pairDist, eq, F.symm y x] using he
  have bit := (maskBit d ⟨k,hk⟩ j).mpr val
  simp [hzero] at bit

private def GroupFixed (d : Profile) (k : ℕ) (group : List ℕ) : Prop :=
  ∀ m ∈ group, ∃ p : Equiv.Perm Q, (∀ x, p x = action m x) ∧
    ∀ j : Fin 10, j.val < k → layerMask d j = layerMask (relabel d p) j

private theorem initial_fixed (d : Profile) : GroupFixed d 0 renamings := by
  intro m hm
  have full : imageMask m 31 = 31 := eq_of_beq (List.mem_filter.mp hm).2
  have maskFull : mask Finset.univ = 31 := by decide +kernel
  have surj : Function.Surjective (action m) := by
    intro y
    have h : (mask (Finset.univ.image (action m))).testBit y.val = true := by
      rw [← mask_image, maskFull, full]
      exact (by decide : ∀ y : Q, (31 : ℕ).testBit y.val = true) y
    obtain ⟨z, hz, heq⟩ := (mask_bit _ _).mp h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hz
    exact ⟨x, hx.trans (Fin.ext heq)⟩
  exact ⟨Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp surj), fun _ => rfl,
     fun _ h => (Nat.not_lt_zero _ h).elim⟩

private theorem back_layer {d : Profile} (F : Feasible d) (j : Fin 10) (m : ℕ)
    (p : Equiv.Perm Q) (hp : ∀ x, p x = action m x) :
    back m (layerMask d j) = layerMask (relabel d p) j := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [back_bit]
  by_cases h : i < 10
  · let t : Fin 10 := ⟨i,h⟩
    change (i < 10 ∧ (layerMask d j).testBit (pairImage m t) = true) ↔
      (layerMask (relabel d p) j).testBit t = true
    rw [layer_pairImage F, maskBit]
    simp [h, relabel, hp]
  · simp [h, high_bit (layer_small (relabel d p) j) (by omega : 10 ≤ i)]

private theorem acceptable_actual {d : Profile} (F : Feasible d) (can : Canonical d)
    {k : ℕ} (hk : k < 10) {group : List ℕ} (fixed : GroupFixed d k group) :
    acceptable group (layerMask d ⟨k,hk⟩) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨p, hp, prior⟩ := fixed m hm
  simp only [decide_eq_true_eq]
  rw [back_layer F _ _ p hp]
  exact can p _ prior

private theorem stabilizer_fixed {d : Profile} (F : Feasible d)
    {k : ℕ} (hk : k < 10) {group : List ℕ} (fixed : GroupFixed d k group) :
    GroupFixed d (k+1) (stabilizer group (layerMask d ⟨k,hk⟩)) := by
  intro m hm
  obtain ⟨hm, eq⟩ := List.mem_filter.mp hm
  obtain ⟨p, hp, prior⟩ := fixed m hm
  refine ⟨p, hp, fun j hj => ?_⟩
  by_cases h : j.val < k
  · exact prior j h
  have ej : j = ⟨k,hk⟩ := Fin.ext (show j.val = k by omega)
  subst j
  exact (eq_of_beq eq).trans (back_layer F _ _ p hp)

private theorem visit_sound {d : Profile} (F : Feasible d) (can : Canonical d)
    (hard : ∃ x y, 7 ≤ d x y) (fuel k seen frontier : ℕ) (ls : List Letter) (group : List ℕ)
    (time : fuel+k = 10) (hs : seen < 1024) (cov : InductiveCoverage d k seen ls)
    (seenSpec : ∀ i : Fin 10, seen.testBit i = true ↔ pairDist d i ≤ k)
    (frontSpec : ∀ (m : ℕ) (i : Fin 10), frontier.testBit (pairImage m i) = true ↔
      d (action m (edges i).1) (action m (edges i).2) = k)
    (fixed : GroupFixed d k group)
    (check : visit 7 fuel seen frontier ls group = true) : Wins d 16 Finset.univ := by
  have finish (full : seen = 1023) (hit : (game ls 16).testBit 31 = true) : Wins d 16 Finset.univ := by
    apply full_wins_of_game (coverage_terminal F cov ?_) (coverage_small cov hs) hit
    intro i
    apply (seenSpec i).mp
    simp [full, bit1023, i.isLt]
  induction fuel generalizing k seen frontier ls group with
  | zero =>
    have full : seen = 1023 := by
      apply all_seen hs
      intro i
      apply (seenSpec i).2
      have h := F.bounded (edges i).1 (edges i).2
      change d _ _ ≤ k
      omega
    exact finish full (by simpa [visit, full] using check)
  | succ fuel ih =>
    by_cases full : seen = 1023
    · exact finish full (by simpa [visit, full] using check)
    have hk : k < 10 := by omega
    let layer := layerMask d ⟨k,hk⟩
    have layerSpec (i : Fin 10) : layer.testBit i = true ↔ pairDist d i = k+1 :=
      maskBit d ⟨k,hk⟩ i
    have member : layer ∈ submasks (1023 ^^^ seen) := by
      apply member_submasks _ _ (layer_small d _)
      intro j hj
      by_cases lt : j < 10
      · let i : Fin 10 := ⟨j,lt⟩
        have val := (layerSpec i).1 hj
        have off : seen.testBit i = false := Bool.eq_false_iff.mpr
          (fun on => by have := (seenSpec i).mp on; omega)
        change (1023 ^^^ seen).testBit i.val = true
        simp [Nat.testBit_xor, bit1023, off, i.isLt]
      · simp [high_bit (layer_small d ⟨k,hk⟩) (by omega : 10 ≤ j)] at hj
    have valid := acceptable_actual F can hk fixed
    have nonzero : layer ≠ 0 := some_next F hs full hk seenSpec
    have enough := enough_unassigned F hard seenSpec layerSpec
    have pass : ¬ pairCount ((1023 ^^^ seen) ^^^ layer) + (10 - fuel) < 7 := by omega
    have assigned (i : Fin 10) : (seen ||| layer).testBit i = true ↔ pairDist d i ≤ k+1 := by
      rw [Nat.testBit_or, Bool.or_eq_true, seenSpec i, layerSpec i]
      omega
    have small : (seen ||| layer) < 1024 := Nat.or_lt_two_pow (n := 10) hs (layer_small d _)
    have cov' := coverage_advance F cov seenSpec frontSpec layerSpec
    have supported' := coverage_supported F cov' small assigned
    have all := check
    simp only [visit, if_neg (show ¬(seen == 1023) = true by simpa using full)] at all
    obtain step := List.all_eq_true.mp all layer member
    have next : visit 7 fuel (seen ||| layer) layer (advance seen frontier layer ls) (stabilizer group layer) = true := by
      simpa [nonzero, pass, show acceptable group layer = true from valid, supported'] using step
    apply ih (k+1) (seen ||| layer) layer _ _ (by omega) small cov' assigned
      (layer_pairImage F ⟨k,hk⟩) (stabilizer_fixed F hk fixed) next
    intro full' hit
    apply full_wins_of_game (coverage_terminal F cov' ?_) (coverage_small cov' small) hit
    intro i
    apply (assigned i).mp
    simp [full', bit1023, i.isLt]

/-- A positive result from the finite verifier proves the seven-to-ten distance profile oracle. -/
theorem profiles_of_visit (checked : fiveChecked = true) (d : Profile) (F : Feasible d)
    (can : Canonical d) (hard : ∃ x y, 7 ≤ d x y) : Wins d 16 Finset.univ := by
  apply visit_sound F can hard 10 0 0 1024 initialLetters renamings rfl (by decide)
    (coverage_initial d) ?_ (diagonal_pairImage F) (initial_fixed d) checked
  intro i
  have ne := (by decide : ∀ j : Fin 10, (edges j).1 ≠ (edges j).2) i
  have pos : pairDist d i ≠ 0 := fun h => ne ((F.zero _ _).1 h)
  simp [pos]

end FiveState.Replay

/- The five-state Černý bound when all pairs merge within six letters, and a
reduction of the remaining cases to the canonical games of diameter 7 to 10. -/

namespace FiveState

variable {A σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem noninjective_letter (M : DFA A σ) (hn : Fintype.card σ = 5) (sync : M.IsSynchronizing) :
    ∃ a : A, (CernyProgress.outputs M [a]).card ≤ 4 := by
  by_contra! h
  have single (a : A) : Function.Injective (fun q => M.step q a) := by
    have eq : (CernyProgress.outputs M [a]).card = (Finset.univ : Finset σ).card := by
      have hi := Finset.card_le_univ (CernyProgress.outputs M [a])
      have low := h a
      rw [Finset.card_univ]
      omega
    intro x y heq
    exact Finset.injOn_of_card_image_eq eq (Finset.mem_univ x) (Finset.mem_univ y) heq
  have all (w : List A) : Function.Injective (fun q => M.evalFrom q w) := by
    induction w with
    | nil => exact Function.injective_id
    | cons a w ih => exact ih.comp (single a)
  obtain ⟨r, z, hr⟩ := sync
  have small : Fintype.card σ ≤ 1 := Fintype.card_le_one_iff.mpr
    (fun x y => all r ((hr x).trans (hr y).symm))
  omega

omit [Fintype σ] in
private theorem shrink_by_six (M : DFA A σ)
    (short : ∀ x y, ∃ w : List A, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ 6)
    (S : Finset σ) (hs : 2 ≤ S.card) :
    ∃ w : List A, w.length ≤ 6 ∧ (S.image (fun q => M.evalFrom q w)).card < S.card := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hs
  obtain ⟨w, h, hl⟩ := short x y
  exact ⟨w, hl, lt_of_le_of_ne Finset.card_image_le fun eq =>
    hxy (Finset.injOn_of_card_image_eq eq hx hy h)⟩

theorem reset_of_diameter_six (M : DFA A σ) (hn : Fintype.card σ = 5) (sync : M.IsSynchronizing)
    (short : ∀ x y, ∃ w : List A, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ 6) :
    ∃ w : List A, M.IsSynchronizingWord w ∧ w.length ≤ 16 := by
  obtain ⟨a, ha⟩ := noninjective_letter M hn sync
  have three : ∃ u : List A, (CernyProgress.outputs M u).card ≤ 3 ∧ u.length ≤ 4 := by
    by_cases low : (CernyProgress.outputs M [a]).card ≤ 3
    · exact ⟨[a], low, by simp⟩
    obtain ⟨u, hu, hl⟩ := CernyProgress.pin_image_compression M sync [a] (by omega)
    simp only [List.length_singleton] at hl
    exact ⟨u, by omega, by omega⟩
  obtain ⟨u, hu, hul⟩ := three
  have comp (u v : List A) : CernyProgress.outputs M (u ++ v) =
      (CernyProgress.outputs M u).image (fun q => M.evalFrom q v) := by
    simp [CernyProgress.outputs, Finset.image_image, Function.comp_def, DFA.evalFrom_of_append]
  have two : ∃ v : List A, (CernyProgress.outputs M v).card ≤ 2 ∧ v.length ≤ 10 := by
    by_cases low : (CernyProgress.outputs M u).card ≤ 2
    · exact ⟨u, low, by omega⟩
    obtain ⟨w, hl, h⟩ := shrink_by_six M short (CernyProgress.outputs M u) (by omega)
    exact ⟨u ++ w, by rw [comp]; omega, by rw [List.length_append]; omega⟩
  obtain ⟨v, hv, hvl⟩ := two
  have one : ∃ w : List A, (CernyProgress.outputs M w).card ≤ 1 ∧ w.length ≤ 16 := by
    by_cases low : (CernyProgress.outputs M v).card ≤ 1
    · exact ⟨v, low, by omega⟩
    obtain ⟨w, hl, h⟩ := shrink_by_six M short (CernyProgress.outputs M v) (by omega)
    exact ⟨v ++ w, by rw [comp]; omega, by rw [List.length_append]; omega⟩
  obtain ⟨w, hw, hl⟩ := one
  refine ⟨w, ⟨M.evalFrom M.start w, fun q => ?_⟩, hl⟩
  apply Finset.card_le_one.mp hw <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The five-state certificate needs only profiles of diameter at least seven. -/
theorem cerny_five_of_game
    (check : ∀ d : Profile, Feasible d → Canonical d → (∃ x y, 7 ≤ d x y) → Wins d 16 Finset.univ)
    {A σ : Type*} [Fintype σ] (M : DFA A σ) (hn : Fintype.card σ = 5) (sync : M.IsSynchronizing) :
    ∃ w : List A, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  by_cases small : ∀ x y, ∃ w : List A, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ 6
  · simpa [hn] using reset_of_diameter_six M hn sync small
  apply reset_of_large_profile 7 check M hn sync
  intro h
  apply small
  intro x y
  obtain ⟨w, hw, hl⟩ := h x y
  exact ⟨w, hw, by omega⟩

end FiveState

theorem FiveState.verified_step_of_check (h : FiveState.Replay.fiveChecked = true) :
    OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro α σ inst M hn sync _ _ _
  exact FiveState.cerny_five_of_game (FiveState.Replay.profiles_of_visit h) M hn sync



/-
A second evaluator holds the surviving letter codes as a single 3125-bit
natural number. Bit p of the descent mask for a fixed letter is transposed
into the bitset of letters that can serve the request for pair p.
-/

namespace FiveState.Replay.BitParallel

def bits (n : Nat) (p : Nat → Bool) : Nat :=
  (List.range n).foldr (fun i z => if p i then (1 <<< i) ||| z else z) 0

def firstTen := List.range 10

/-- The numbered transformations whose images of p lie at pair j. -/
def columns : Array (Array Nat) :=
  (firstTen.map fun p =>
    ((List.range 11).map fun j => bits 3125 (fun m => pairImage m p == j)).toArray).toArray

def selectColumns (tab : Array (Array Nat)) (frontier : Nat) : Array Nat :=
  (firstTen.map fun p => (List.range 11).foldl (fun acc j =>
    if frontier.testBit j then acc ||| (tab[p]!)[j]! else acc) 0).toArray

def hitsOutside (hit : Array Nat) (forbidden : Nat) : Nat :=
  firstTen.foldl (fun acc i => if forbidden.testBit i then acc ||| hit[i]! else acc) 0

def nextWitness (old hit : Array Nat) (seen : Nat) : Array Nat :=
  (firstTen.map fun p => old[p]! ||| (if seen.testBit p then 0 else hit[p]!)).toArray

def support (codes seen : Nat) (witness : Array Nat) : Bool :=
  firstTen.all fun p => !seen.testBit p || (codes &&& witness[p]!) != 0

def toLetters (codes : Nat) (witness : Array Nat) : List Letter :=
  (List.range 3125).filterMap fun m =>
    if codes.testBit m then some ⟨m, bits 10 (fun p => witness[p]!.testBit m)⟩ else none

def finish (codes : Nat) (witness : Array Nat) : Bool :=
  (game (toLetters codes witness) 16).testBit 31

def visitBits (tab : Array (Array Nat)) (terminal : Nat → Array Nat → Bool)
    (minimum : Nat) : Nat → Nat → Nat → Nat → Array Nat → List Nat → Bool
  | 0, seen, _, allowed, witnesses, _ => seen != 1023 || terminal allowed witnesses
  | fuel+1, seen, frontier, allowed, witnesses, group =>
    if seen == 1023 then terminal allowed witnesses else
    let hit := selectColumns tab frontier
    let remaining := 1023 ^^^ seen
    (submasks remaining).all fun layer =>
      if layer == 0 || pairCount (remaining ^^^ layer) + (10 - fuel) < minimum ||
          !acceptable group layer then true
      else
        let denied := hitsOutside hit (remaining &&& (1023 ^^^ layer))
        let codes := allowed ^^^ (allowed &&& denied)
        let witnesses' := nextWitness witnesses hit seen
        let assigned := seen ||| layer
        !support codes assigned witnesses' ||
          visitBits tab terminal minimum fuel assigned layer codes witnesses' (stabilizer group layer)

def checked := visitBits columns finish 7 10 0 1024 (2^3125-1) (Array.replicate 10 0) renamings

end FiveState.Replay.BitParallel


/- Correctness of the bitset implementation of letter filtering. -/

namespace FiveState.Replay.BitParallel

theorem bits_spec (n : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (bits n p).testBit i = true ↔ i < n ∧ p i = true := by
  have single (a j : ℕ) : (1 <<< a : ℕ).testBit j = decide (a = j) := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
  have fold (xs : List ℕ) :
      (xs.foldr (fun q z => if p q then (1 <<< q) ||| z else z) 0).testBit i = true ↔
      i ∈ xs ∧ p i = true := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      by_cases eq : i = a
      · subst a; cases v : p i <;> simp [v, ih, single] at *
      · cases v : p a <;> simp [v, ih, eq, Ne.symm eq, single]
  simpa [bits] using fold (List.range n)

private theorem or_fold (xs : List Nat) (incl : Nat → Bool) (val : Nat → Nat) (a m : Nat) :
    (xs.foldl (fun acc p => if incl p then acc ||| val p else acc) a).testBit m = true ↔
      a.testBit m = true ∨ ∃ p ∈ xs, incl p = true ∧ (val p).testBit m = true := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => cases h : incl x <;> simp [List.foldl_cons, h, ih, Nat.testBit_or, or_assoc]

private theorem cell {α : Type*} [Inhabited α] (n i : ℕ) (hi : i < n) (f : ℕ → α) :
    ((List.range n).map f).toArray[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa)]
  simp

private theorem pairIndex_lt (m p : ℕ) : pairImage m p < 11 := by
  unfold pairImage
  generalize endpoints[p]! = e
  let i : Fin 5 := ⟨coordinate m e.1, Nat.mod_lt _ (by decide : 0 < 5)⟩
  let j : Fin 5 := ⟨coordinate m e.2, Nat.mod_lt _ (by decide : 0 < 5)⟩
  exact (by decide : ∀ x y : Fin 5, pairIndex x y < 11) i j

theorem hit_spec (t m i : ℕ) (hm : m < 3125) (hi : i < 10) :
    ((selectColumns columns t)[i]!).testBit m = true ↔ t.testBit (pairImage m i) = true := by
  rw [selectColumns, firstTen, cell 10 i hi, or_fold]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
  constructor
  · rintro ⟨j, hj, yes, hit⟩
    rw [columns, firstTen, cell 10 i hi, cell 11 j hj, bits_spec] at hit
    simpa [eq_of_beq hit.2] using yes
  · intro yes
    refine ⟨pairImage m i, pairIndex_lt m i, yes, ?_⟩
    rw [columns, firstTen, cell 10 i hi, cell 11 _ (pairIndex_lt m i), bits_spec]
    exact ⟨hm, by simp⟩

private theorem denied_spec (t seen layer m : ℕ) (hm : m < 3125) :
    (hitsOutside (selectColumns columns t) ((1023 ^^^ seen) &&& (1023 ^^^ layer))).testBit m = true ↔
    ∃ i < 10, (back m t &&& (1023 ^^^ seen)).testBit i = true ∧ layer.testBit i = false := by
  unfold hitsOutside
  rw [firstTen, or_fold]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
  have bit (i : ℕ) (hi : i<10) : (1023 : Nat).testBit i = true :=
    (Nat.testBit_two_pow_sub_one 10 i).trans (decide_eq_true hi)
  constructor
  · rintro ⟨i, hi, both, hit⟩
    have front := (hit_spec t m i hm hi).mp hit
    rw [Nat.testBit_and, Bool.and_eq_true] at both
    simp [Nat.testBit_xor, bit i hi] at both
    exact ⟨i,hi,by simp [Nat.testBit_and, Nat.testBit_xor, back_bit, bit i hi, both.1, front, hi], both.2⟩
  · rintro ⟨i, hi, fresh, off⟩
    rw [Nat.testBit_and, Bool.and_eq_true, back_bit] at fresh
    have absent : seen.testBit i = false := by simpa [Nat.testBit_xor, bit i hi] using fresh.2
    exact ⟨i, hi, by simp [Nat.testBit_xor, bit i hi, off, absent], (hit_spec t m i hm hi).mpr fresh.1.2⟩

private theorem is_subset (s t : ℕ) : s &&& t = s ↔ ∀ j, s.testBit j = true → t.testBit j = true := by
  constructor
  · intro e j on
    have := congrArg (fun x : Nat => x.testBit j) e
    simpa [on] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    cases v : s.testBit j <;> simp [v, h]

private theorem allowed_spec (codes seen t layer m : ℕ) (hm : m < 3125) :
    (codes ^^^ (codes &&& hitsOutside (selectColumns columns t)
        ((1023 ^^^ seen) &&& (1023 ^^^ layer)))).testBit m = true ↔
    codes.testBit m = true ∧
      (back m t &&& (1023 ^^^ seen)) &&& layer = (back m t &&& (1023 ^^^ seen)) := by
  set bad := hitsOutside (selectColumns columns t) ((1023 ^^^ seen) &&& (1023 ^^^ layer))
  have logic : (codes ^^^ (codes &&& bad)).testBit m = true ↔
      codes.testBit m = true ∧ bad.testBit m ≠ true := by
    cases hc : codes.testBit m <;> cases hb : bad.testBit m <;> simp [hc,hb]
  rw [logic, is_subset]
  apply and_congr_right
  intro _
  change (¬ bad.testBit m = true) ↔ _
  rw [show bad.testBit m = true ↔ _ from denied_spec t seen layer m hm]
  constructor
  · intro no j on
    have on' : (back m t).testBit j = true ∧ (1023 ^^^ seen).testBit j = true := by
      simpa only [Nat.testBit_and, Bool.and_eq_true] using on
    have lt := (back_bit m t j).mp on'.1
    cases hj : layer.testBit j with
    | true => rfl
    | false => exact False.elim (no ⟨j, lt.1, on, hj⟩)
  · rintro h ⟨j, _, on, off⟩
    simp [h j on] at off

def letterFlags (w : Array Nat) (m : Nat) := bits 10 (fun p => w[p]!.testBit m)

private theorem advance_flags (w : Array Nat) (seen t m : ℕ) (hm : m < 3125) :
    letterFlags (nextWitness w (selectColumns columns t) seen) m =
      letterFlags w m ||| (back m t &&& (1023 ^^^ seen)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [letterFlags, letterFlags, bits_spec, Nat.testBit_or, Bool.or_eq_true, bits_spec,
    Nat.testBit_and, Bool.and_eq_true, back_bit]
  by_cases hj : j < 10
  · have on : (1023 : Nat).testBit j = true :=
      (Nat.testBit_two_pow_sub_one 10 j).trans (decide_eq_true hj)
    rw [nextWitness, firstTen, cell 10 j hj]
    cases hs : seen.testBit j <;>
      simp [hs, hj, on, hit_spec t m j hm hj, Bool.or_eq_true, Nat.testBit_xor]
  · simp [hj]

theorem advance_list (codes seen t layer : ℕ) (w : Array Nat) :
    advance seen t layer (toLetters codes w) =
    toLetters (codes ^^^ (codes &&& hitsOutside (selectColumns columns t)
      ((1023 ^^^ seen) &&& (1023 ^^^ layer)))) (nextWitness w (selectColumns columns t) seen) := by
  unfold toLetters advance
  rw [List.filterMap_filterMap]
  apply List.filterMap_congr
  intro m mem
  have hm := List.mem_range.mp mem
  have keep := allowed_spec codes seen t layer m hm
  by_cases hc : codes.testBit m = true
  · by_cases sub : (back m t &&& (1023 ^^^ seen)) &&& layer = (back m t &&& (1023 ^^^ seen))
    · have ok := keep.mpr ⟨hc,sub⟩
      rw [if_pos ok]
      simp [hc, sub]
      exact (advance_flags w seen t m hm).symm
    · have no : ¬ _ := fun yes => sub (keep.mp yes).2
      rw [if_neg no]
      simp [hc,sub]
  · have no : ¬ _ := fun yes => hc (keep.mp yes).1
    rw [if_neg no]
    simp [hc]

theorem support_implied (codes s : Nat) (w : Array Nat)
    (sup : supported (toLetters codes w) s = true) : support codes s w = true := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases on : s.testBit p = true
  · have eq := eq_of_beq sup
    have bit := congrArg (fun x : Nat => x.testBit p) eq
    change ((toLetters codes w).foldl (fun a (l : Letter) => a ||| l.desc) 0).testBit p =
      s.testBit p at bit
    rw [on] at bit
    have find (ls : List Letter) (acc : Nat) :
        (ls.foldl (fun z l => z ||| l.desc) acc).testBit p = true ↔
        acc.testBit p = true ∨ ∃ l ∈ ls, l.desc.testBit p = true := by
      induction ls generalizing acc with
      | nil => simp
      | cons l ls ih => simp [List.foldl_cons, ih, or_assoc]
    obtain ⟨l, hl, hw⟩ : ∃ l ∈ toLetters codes w, l.desc.testBit p = true := by
      simpa [find] using bit
    obtain ⟨m, _, h⟩ := List.mem_filterMap.mp hl
    split at h
    next active =>
      obtain rfl := Option.some.inj h
      have witness := (bits_spec 10 (fun j => w[j]!.testBit m) p).mp hw
      have bitm : (codes &&& w[p]!).testBit m = true := by simp [active, witness.2]
      have nonzero : codes &&& w[p]! ≠ 0 := by
        intro z
        simp [z] at bitm
      simp [on, nonzero]
    next => simp at h
  · simp [Bool.eq_false_iff.mpr on]

theorem check_of_visitBits (terminal : Nat → Array Nat → Bool)
    (terminalSound : ∀ c w, terminal c w = true → (game (toLetters c w) 16).testBit 31 = true)
    (minimum fuel seen t codes : Nat) (w : Array Nat) (group : List Nat)
    (h : visitBits columns terminal minimum fuel seen t codes w group = true) :
    visit minimum fuel seen t (toLetters codes w) group = true := by
  induction fuel generalizing seen t codes w group with
  | zero =>
    by_cases full : seen = 1023
    · exact (by simpa [visit, full] using terminalSound codes w (by simpa [visitBits, full] using h))
    · simp [visit, full]
  | succ fuel ih =>
    by_cases full : seen = 1023
    · exact (by simpa [visit, full] using terminalSound codes w (by simpa [visitBits, full] using h))
    simp only [visitBits, if_neg (show ¬(seen == 1023) = true by simpa using full)] at h
    simp only [visit, if_neg (show ¬(seen == 1023) = true by simpa using full)]
    apply List.all_eq_true.mpr
    intro l hl
    have next := List.all_eq_true.mp h l hl
    by_cases guard : (l == 0 || pairCount ((1023 ^^^ seen) ^^^ l) + (10 - fuel) < minimum ||
        !acceptable group l) = true
    · simp only [guard, if_true]
    simp only [if_neg guard] at next ⊢
    rw [advance_list]
    let nextCodes := codes ^^^ (codes &&& hitsOutside (selectColumns columns t) ((1023 ^^^ seen) &&& (1023 ^^^ l)))
    let nextW := nextWitness w (selectColumns columns t) seen
    change (!supported (toLetters nextCodes nextW) (seen ||| l) ||
      visit minimum fuel (seen ||| l) l (toLetters nextCodes nextW) (stabilizer group l)) = true
    by_cases sup : supported (toLetters nextCodes nextW) (seen ||| l) = true
    · have fastSup := support_implied nextCodes (seen ||| l) nextW sup
      change (!support nextCodes (seen ||| l) nextW ||
        visitBits columns terminal minimum fuel (seen ||| l) l nextCodes nextW (stabilizer group l)) = true at next
      simp only [fastSup, Bool.not_true, Bool.false_or] at next
      simp only [sup, Bool.not_true, Bool.false_or]
      exact ih _ _ _ _ _ next
    · simp [Bool.eq_false_iff.mpr sup]

set_option maxRecDepth 6000 in
theorem initial_bits : toLetters (2^3125-1) (Array.replicate 10 0) = initialLetters := by
  unfold initialLetters toLetters
  rw [show (List.range 3125).map (fun c => Letter.mk c 0) =
    (List.range 3125).filterMap (fun c => some (Letter.mk c 0)) from (congrFun (@List.filterMap_eq_map Nat Letter (fun c => Letter.mk c 0)) (List.range 3125)).symm]
  apply List.filterMap_congr
  intro m hm
  have lt := List.mem_range.mp hm
  have z : bits 10 (fun p => ((Array.replicate 10 (0 : Nat))[p]!).testBit m) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [bits_spec]
    simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false, not_and]
    intro hi
    rw [getElem!_pos _ _ (by simpa using hi)]
    simp
  simp [lt, z]

set_option maxRecDepth 8000 in
theorem original_of_checked (h : checked = true) : fiveChecked = true := by
  have check := check_of_visitBits finish (fun _ _ => id) 7 10 0 1024 (2^3125-1)
    (Array.replicate 10 0) renamings h
  rwa [initial_bits] at check

end FiveState.Replay.BitParallel


/- Kernel-checked 3,125-bit columns for the five-state distance verifier. -/

namespace FiveState.Replay.BitParallel

/-- Transformation bitsets for source pair (0, 1), in target-pair order with the diagonal last. -/
def colRow0 : Array Nat := #[0x220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022,
  0x4040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404,
  0x80080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008,
  0x1000100800080400040200020100010080008040004020002010001008000804000402000201000100800080400040200020100010080008040004020002010001008000804000402000201000100800080400040200020100010080008040004020002010001008000804000402000201000100800080400040200020100010080008040004020002010001008000804000402000201000100800080400040200020100010080008040004020002010001008000804000402000201000100800080400040200020100010080008040004020002010001008000804000402000201000100800080400040200020100010080008040004020002010001008000804000402000201000100800080400040200020100010080008040004020002010001008000804000402000201000100800080400040200020100010080008040004020002010001008000804000402000201000100800080400040200020100010080008040004020002010001008000804000402000201000100800080400040200020100010,
  0x8800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880,
  0x101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100,
  0x2002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200100100080080040040020020010010008008004004002002001001000800800400400200200,
  0x220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000,
  0x4040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000202000101000080800040400020200010100008080004040002020001010000808000404000,
  0x8800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000440000220000110000088000044000022000011000008800004400002200001100000880000,
  0x1041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041820820c104106082083041041]

/-- Transformation bitsets for source pair (0, 2), in target-pair order with the diagonal last. -/
def colRow1 : Array Nat := #[0x210842210842000000000000000000010842110842100000000000000000000842108842108000000000000000000042108442108400000000000000000002108422108420000000000000000000108421108421000000000000000000008421088421080000000000000000000421084421084000000000000000000021084221084200000000000000000001084211084210000000000000000000084210884210800000000000000000004210844210840000000000000000000210842210842000000000000000000010842110842100000000000000000000842108842108000000000000000000042108442108400000000000000000002108422108420000000000000000000108421108421000000000000000000008421088421080000000000000000000421084421084000000000000000000021084221084200000000000000000001084211084210000000000000000000084210884210800000000000000000004210844210840000000000000000000210842210842,
  0x421084000000421084000000000000021084200000021084200000000000001084210000001084210000000000000084210800000084210800000000000004210840000004210840000000000000210842000000210842000000000000010842100000010842100000000000000842108000000842108000000000000042108400000042108400000000000002108420000002108420000000000000108421000000108421000000000000008421080000008421080000000000000421084000000421084000000000000021084200000021084200000000000001084210000001084210000000000000084210800000084210800000000000004210840000004210840000000000000210842000000210842000000000000010842100000010842100000000000000842108000000842108000000000000042108400000042108400000000000002108420000002108420000000000000108421000000108421000000000000008421080000008421080000000000000421084000000421084,
  0x842108000000000000842108000000042108400000000000042108400000002108420000000000002108420000000108421000000000000108421000000008421080000000000008421080000000421084000000000000421084000000021084200000000000021084200000001084210000000000001084210000000084210800000000000084210800000004210840000000000004210840000000210842000000000000210842000000010842100000000000010842100000000842108000000000000842108000000042108400000000000042108400000002108420000000000002108420000000108421000000000000108421000000008421080000000000008421080000000421084000000000000421084000000021084200000000000021084200000001084210000000000001084210000000084210800000000000084210800000004210840000000000004210840000000210842000000000000210842000000010842100000000000010842100000000842108000000000000842108,
  0x1084210000000000000000001084210084210800000000000000000084210804210840000000000000000004210840210842000000000000000000210842010842100000000000000000010842100842108000000000000000000842108042108400000000000000000042108402108420000000000000000002108420108421000000000000000000108421008421080000000000000000008421080421084000000000000000000421084021084200000000000000000021084201084210000000000000000001084210084210800000000000000000084210804210840000000000000000004210840210842000000000000000000210842010842100000000000000000010842100842108000000000000000000842108042108400000000000000000042108402108420000000000000000002108420108421000000000000000000108421008421080000000000000000008421080421084000000000000000000421084021084200000000000000000021084201084210000000000000000001084210,
  0x842108842108000000000000000000042108442108400000000000000000002108422108420000000000000000000108421108421000000000000000000008421088421080000000000000000000421084421084000000000000000000021084221084200000000000000000001084211084210000000000000000000084210884210800000000000000000004210844210840000000000000000000210842210842000000000000000000010842110842100000000000000000000842108842108000000000000000000042108442108400000000000000000002108422108420000000000000000000108421108421000000000000000000008421088421080000000000000000000421084421084000000000000000000021084221084200000000000000000001084211084210000000000000000000084210884210800000000000000000004210844210840000000000000000000210842210842000000000000000000010842110842100000000000000000000842108842108000000,
  0x1084210000001084210000000000000084210800000084210800000000000004210840000004210840000000000000210842000000210842000000000000010842100000010842100000000000000842108000000842108000000000000042108400000042108400000000000002108420000002108420000000000000108421000000108421000000000000008421080000008421080000000000000421084000000421084000000000000021084200000021084200000000000001084210000001084210000000000000084210800000084210800000000000004210840000004210840000000000000210842000000210842000000000000010842100000010842100000000000000842108000000842108000000000000042108400000042108400000000000002108420000002108420000000000000108421000000108421000000000000008421080000008421080000000000000421084000000421084000000000000021084200000021084200000000000001084210000001084210000000,
  0x2108420000000000002108420000000108421000000000000108421000000008421080000000000008421080000000421084000000000000421084000000021084200000000000021084200000001084210000000000001084210000000084210800000000000084210800000004210840000000000004210840000000210842000000000000210842000000010842100000000000010842100000000842108000000000000842108000000042108400000000000042108400000002108420000000000002108420000000108421000000000000108421000000008421080000000000008421080000000421084000000000000421084000000021084200000000000021084200000001084210000000000001084210000000084210800000000000084210800000004210840000000000004210840000000210842000000000000210842000000010842100000000000010842100000000842108000000000000842108000000042108400000000000042108400000002108420000000000002108420000000,
  0x2108422108420000000000000000000108421108421000000000000000000008421088421080000000000000000000421084421084000000000000000000021084221084200000000000000000001084211084210000000000000000000084210884210800000000000000000004210844210840000000000000000000210842210842000000000000000000010842110842100000000000000000000842108842108000000000000000000042108442108400000000000000000002108422108420000000000000000000108421108421000000000000000000008421088421080000000000000000000421084421084000000000000000000021084221084200000000000000000001084211084210000000000000000000084210884210800000000000000000004210844210840000000000000000000210842210842000000000000000000010842110842100000000000000000000842108842108000000000000000000042108442108400000000000000000002108422108420000000000000,
  0x4210840000004210840000000000000210842000000210842000000000000010842100000010842100000000000000842108000000842108000000000000042108400000042108400000000000002108420000002108420000000000000108421000000108421000000000000008421080000008421080000000000000421084000000421084000000000000021084200000021084200000000000001084210000001084210000000000000084210800000084210800000000000004210840000004210840000000000000210842000000210842000000000000010842100000010842100000000000000842108000000842108000000000000042108400000042108400000000000002108420000002108420000000000000108421000000108421000000000000008421080000008421080000000000000421084000000421084000000000000021084200000021084200000000000001084210000001084210000000000000084210800000084210800000000000004210840000004210840000000000000,
  0x8421088421080000000000000000000421084421084000000000000000000021084221084200000000000000000001084211084210000000000000000000084210884210800000000000000000004210844210840000000000000000000210842210842000000000000000000010842110842100000000000000000000842108842108000000000000000000042108442108400000000000000000002108422108420000000000000000000108421108421000000000000000000008421088421080000000000000000000421084421084000000000000000000021084221084200000000000000000001084211084210000000000000000000084210884210800000000000000000004210844210840000000000000000000210842210842000000000000000000010842110842100000000000000000000842108842108000000000000000000042108442108400000000000000000002108422108420000000000000000000108421108421000000000000000000008421088421080000000000000000000,
  0x108421042108410842104210841084218421082108420842108210842084210c2108410842104210841084210421086108420842108210842084210821084308421042108410842104210841084218421082108420842108210842084210c2108410842104210841084210421086108420842108210842084210821084308421042108410842104210841084218421082108420842108210842084210c2108410842104210841084210421086108420842108210842084210821084308421042108410842104210841084218421082108420842108210842084210c2108410842104210841084210421086108420842108210842084210821084308421042108410842104210841084218421082108420842108210842084210c2108410842104210841084210421086108420842108210842084210821084308421042108410842104210841084218421082108420842108210842084210c210841084210421084108421042108610842084210821084208421082108430842104210841084210421084108421]

/-- Transformation bitsets for source pair (0, 3), in target-pair order with the diagonal last. -/
def colRow2 : Array Nat := #[0x210842108421084210842108421084221084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108421084210842108421084210842110842108421084210842108421084210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084210842108421084210842108421088421084210842108421084210842108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042108421084210842108421084210844210842108421084210842108421084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021084210842108421084210842108422108421084210842108421084210842,
  0x4210842108421084210842108421084000000000000000000000000000000042108421084210842108421084210840000000000000000000000000000000000000000000000000000000000000002108421084210842108421084210842000000000000000000000000000000021084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000001084210842108421084210842108421000000000000000000000000000000010842108421084210842108421084210000000000000000000000000000000000000000000000000000000000000000842108421084210842108421084210800000000000000000000000000000008421084210842108421084210842108000000000000000000000000000000000000000000000000000000000000000421084210842108421084210842108400000000000000000000000000000004210842108421084210842108421084,
  0x84210842108421084210842108421080000000000000000000000000000000000000000000000000000000000000084210842108421084210842108421080000000000000000000000000000000042108421084210842108421084210840000000000000000000000000000000000000000000000000000000000000042108421084210842108421084210840000000000000000000000000000000021084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000021084210842108421084210842108420000000000000000000000000000000010842108421084210842108421084210000000000000000000000000000000000000000000000000000000000000010842108421084210842108421084210000000000000000000000000000000008421084210842108421084210842108000000000000000000000000000000000000000000000000000000000000008421084210842108421084210842108,
  0x1084210842108421084210842108421000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108421084210842108421084210842100842108421084210842108421084210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084210842108421084210842108421080421084210842108421084210842108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042108421084210842108421084210840210842108421084210842108421084200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021084210842108421084210842108420108421084210842108421084210842100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010842108421084210842108421084210,
  0x8421084210842108421084210842108842108421084210842108421084210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004210842108421084210842108421084421084210842108421084210842108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002108421084210842108421084210842210842108421084210842108421084200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001084210842108421084210842108421108421084210842108421084210842100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842108421084210842108421084210884210842108421084210842108421080000000000000000000000000000000,
  0x108421084210842108421084210842100000000000000000000000000000001084210842108421084210842108421000000000000000000000000000000000000000000000000000000000000000084210842108421084210842108421080000000000000000000000000000000842108421084210842108421084210800000000000000000000000000000000000000000000000000000000000000042108421084210842108421084210840000000000000000000000000000000421084210842108421084210842108400000000000000000000000000000000000000000000000000000000000000021084210842108421084210842108420000000000000000000000000000000210842108421084210842108421084200000000000000000000000000000000000000000000000000000000000000010842108421084210842108421084210000000000000000000000000000000108421084210842108421084210842100000000000000000000000000000000,
  0x2108421084210842108421084210842000000000000000000000000000000000000000000000000000000000000002108421084210842108421084210842000000000000000000000000000000001084210842108421084210842108421000000000000000000000000000000000000000000000000000000000000001084210842108421084210842108421000000000000000000000000000000000842108421084210842108421084210800000000000000000000000000000000000000000000000000000000000000842108421084210842108421084210800000000000000000000000000000000421084210842108421084210842108400000000000000000000000000000000000000000000000000000000000000421084210842108421084210842108400000000000000000000000000000000210842108421084210842108421084200000000000000000000000000000000000000000000000000000000000000210842108421084210842108421084200000000000000000000000000000000,
  0x210842108421084210842108421084221084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108421084210842108421084210842110842108421084210842108421084210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084210842108421084210842108421088421084210842108421084210842108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042108421084210842108421084210844210842108421084210842108421084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021084210842108421084210842108422108421084210842108421084210842000000000000000000000000000000000000000000000000000000000000000,
  0x4210842108421084210842108421084000000000000000000000000000000042108421084210842108421084210840000000000000000000000000000000000000000000000000000000000000002108421084210842108421084210842000000000000000000000000000000021084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000001084210842108421084210842108421000000000000000000000000000000010842108421084210842108421084210000000000000000000000000000000000000000000000000000000000000000842108421084210842108421084210800000000000000000000000000000008421084210842108421084210842108000000000000000000000000000000000000000000000000000000000000000421084210842108421084210842108400000000000000000000000000000004210842108421084210842108421084000000000000000000000000000000000000000000000000000000000000000,
  0x8421084210842108421084210842108842108421084210842108421084210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004210842108421084210842108421084421084210842108421084210842108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002108421084210842108421084210842210842108421084210842108421084200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001084210842108421084210842108421108421084210842108421084210842100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842108421084210842108421084210884210842108421084210842108421080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1084210842108421084210842108421042108421084210842108421084210841084210842108421084210842108421042108421084210842108421084210841084210842108421084210842108421842108421084210842108421084210821084210842108421084210842108420842108421084210842108421084210821084210842108421084210842108420842108421084210842108421084210c210842108421084210842108421084108421084210842108421084210842104210842108421084210842108421084108421084210842108421084210842104210842108421084210842108421086108421084210842108421084210842084210842108421084210842108421082108421084210842108421084210842084210842108421084210842108421082108421084210842108421084210843084210842108421084210842108421042108421084210842108421084210841084210842108421084210842108421042108421084210842108421084210841084210842108421084210842108421]

/-- Transformation bitsets for source pair (0, 4), in target-pair order with the diagonal last. -/
def colRow3 : Array Nat := #[0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842,
  0x421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084,
  0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108,
  0x1084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210,
  0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108422108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x4210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x8421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421088421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842104210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210841084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421]

/-- Transformation bitsets for source pair (1, 2), in target-pair order with the diagonal last. -/
def colRow4 : Array Nat := #[0x3e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0,
  0x7c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00,
  0xf80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000,
  0x1f0000000000000000001f0000000000f8000000000000000000f80000000007c0000000000000000007c0000000003e0000000000000000003e0000000001f0000000000000000001f0000000000f8000000000000000000f80000000007c0000000000000000007c0000000003e0000000000000000003e0000000001f0000000000000000001f0000000000f8000000000000000000f80000000007c0000000000000000007c0000000003e0000000000000000003e0000000001f0000000000000000001f0000000000f8000000000000000000f80000000007c0000000000000000007c0000000003e0000000000000000003e0000000001f0000000000000000001f0000000000f8000000000000000000f80000000007c0000000000000000007c0000000003e0000000000000000003e0000000001f0000000000000000001f0000000000f8000000000000000000f80000000007c0000000000000000007c0000000003e0000000000000000003e0000000001f0000000000000000001f00000,
  0xf8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f800000000,
  0x1f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f0000000000,
  0x3e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e000000000000001f00000000000001f000000000000000f80000000000000f8000000000000007c00000000000007c000000000000003e00000000000003e00000000000,
  0x3e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000,
  0x7c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000003e000000003e00000000000000000001f000000001f00000000000000000000f800000000f800000000000000000007c000000007c00000000000000000,
  0xf8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f80000000000000000000000007c0007c0000000000000000000000003e0003e0000000000000000000000001f0001f0000000000000000000000000f8000f800000000000000000000000,
  0x1f0000007c000001f0000007c000001ff8000003e000000f8000003e000000ffc000001f0000007c000001f0000007fe000000f8000003e000000f8000003ff0000007c000001f0000007c000001ff8000003e000000f8000003e000000ffc000001f0000007c000001f0000007fe000000f8000003e000000f8000003ff0000007c000001f0000007c000001ff8000003e000000f8000003e000000ffc000001f0000007c000001f0000007fe000000f8000003e000000f8000003ff0000007c000001f0000007c000001ff8000003e000000f8000003e000000ffc000001f0000007c000001f0000007fe000000f8000003e000000f8000003ff0000007c000001f0000007c000001ff8000003e000000f8000003e000000ffc000001f0000007c000001f0000007fe000000f8000003e000000f8000003ff0000007c000001f0000007c000001ff8000003e000000f8000003e000000ffc000001f0000007c000001f0000007fe000000f8000003e000000f8000003ff0000007c000001f0000007c000001f]

/-- Transformation bitsets for source pair (1, 3), in target-pair order with the diagonal last. -/
def colRow5 : Array Nat := #[0x3e00001f00000f800007c00003e0003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f0001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f8000f800007c00003e00001f00000f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c0007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e0003e00001f00000f800007c00003e0,
  0x7c00003e00001f00000f800007c0000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e0000000000000000000000000000000003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f0000000000000000000000000000000001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f8000000000000000000000000000000000f800007c00003e00001f00000f80000000000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000007c00003e00001f00000f800007c00,
  0xf800007c00003e00001f00000f8000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f80000000000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000000000003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e0000000000000000000000000000000000000001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f0000000000000000000000000000000000000000f800007c00003e00001f00000f8000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f8000,
  0x1f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f0000000000f800007c00003e00001f00000f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f80000000007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c0000000003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e0000000001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f00000,
  0xf800007c00003e00001f00000f8000f800007c00003e00001f00000f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c0007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e0003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f0001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f8000f800007c00003e00001f00000f8000000000000000000000000000000000,
  0x1f00000f800007c00003e00001f0000000000000000000000000000000001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f8000000000000000000000000000000000f800007c00003e00001f00000f80000000000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e0000000000000000000000000000000003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f0000000000000000000000000000000001f00000f800007c00003e00001f00000000000000000000000000000000000,
  0x3e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e0000000000000000000000000000000000000001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f0000000000000000000000000000000000000000f800007c00003e00001f00000f8000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f80000000000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000000000003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e000000000000000000000000000000000000,
  0x3e00001f00000f800007c00003e0003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f0001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f8000f800007c00003e00001f00000f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c0007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e0003e00001f00000f800007c00003e000000000000000000000000000000000000000000000000000000000000000000,
  0x7c00003e00001f00000f800007c0000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e0000000000000000000000000000000003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f0000000000000000000000000000000001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f8000000000000000000000000000000000f800007c00003e00001f00000f80000000000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000000000,
  0xf800007c00003e00001f00000f8000f800007c00003e00001f00000f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c0007c00003e00001f00000f800007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e0003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f0001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f8000f800007c00003e00001f00000f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1f00000f800007c00003e00001f0000007c00003e00001f00000f800007c000001f00000f800007c00003e00001f0000007c00003e00001f00000f800007c000001f00000f800007c00003e00001ff800007c00003e00001f00000f8000003e00001f00000f800007c00003e000000f800007c00003e00001f00000f8000003e00001f00000f800007c00003e000000f800007c00003e00001f00000ffc00003e00001f00000f800007c000001f00000f800007c00003e00001f0000007c00003e00001f00000f800007c000001f00000f800007c00003e00001f0000007c00003e00001f00000f800007fe00001f00000f800007c00003e000000f800007c00003e00001f00000f8000003e00001f00000f800007c00003e000000f800007c00003e00001f00000f8000003e00001f00000f800007c00003ff00000f800007c00003e00001f0000007c00003e00001f00000f800007c000001f00000f800007c00003e00001f0000007c00003e00001f00000f800007c000001f00000f800007c00003e00001f]

/-- Transformation bitsets for source pair (1, 4), in target-pair order with the diagonal last. -/
def colRow6 : Array Nat := #[0x3e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e0003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e0,
  0x7c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00,
  0xf800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f8000,
  0x1f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000,
  0xf800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f8000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e0003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xf800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f8000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f0000007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c000001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f0000007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c000001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f]

/-- Transformation bitsets for source pair (2, 3), in target-pair order with the diagonal last. -/
def colRow7 : Array Nat := #[0x3fffffe0000000000000000003fffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff0000000000000000001ffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff8000000000000000000ffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffc0000000000000000007fffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe0000000000000000003fffffe000000,
  0x7fffffc00000000000000000000000000000000000000000007fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe00000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff00000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff80000000000000000000000000000000000000000000ffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffc00000000000000000000000000000000000000000007fffffc000000000000,
  0xffffff800000000000000000000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000000000000000000007fffffc000000000000000000000000000000000000000000000000000000000000000000007fffffc000000000000000000000000000000000000000000000000000000000000000000000000003fffffe000000000000000000000000000000000000000000000000000000000000000000003fffffe000000000000000000000000000000000000000000000000000000000000000000000000001ffffff000000000000000000000000000000000000000000000000000000000000000000001ffffff000000000000000000000000000000000000000000000000000000000000000000000000000ffffff800000000000000000000000000000000000000000000000000000000000000000000ffffff8000000000000000000,
  0x1ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff00000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff800000000000000000000000000000000000000000000000007fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffc00000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe00000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000,
  0xffffff8000000000000000000ffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffc0000000000000000007fffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe0000000000000000003fffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff0000000000000000001ffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff8000000000000000000ffffff80000000000000000000000000000000000000000000,
  0x1ffffff00000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff80000000000000000000000000000000000000000000ffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffc00000000000000000000000000000000000000000007fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe00000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff00000000000000000000000000000000000000000001ffffff00000000000000000000000000000000000000000000000000,
  0x3fffffe000000000000000000000000000000000000000000000000000000000000000000003fffffe000000000000000000000000000000000000000000000000000000000000000000000000001ffffff000000000000000000000000000000000000000000000000000000000000000000001ffffff000000000000000000000000000000000000000000000000000000000000000000000000000ffffff800000000000000000000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000000000000000000007fffffc000000000000000000000000000000000000000000000000000000000000000000007fffffc000000000000000000000000000000000000000000000000000000000000000000000000003fffffe000000000000000000000000000000000000000000000000000000000000000000003fffffe00000000000000000000000000000000000000000000000000000000,
  0x3fffffe0000000000000000003fffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff0000000000000000001ffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff8000000000000000000ffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffc0000000000000000007fffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe0000000000000000003fffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fffffc00000000000000000000000000000000000000000007fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe00000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff00000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff80000000000000000000000000000000000000000000ffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffc00000000000000000000000000000000000000000007fffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xffffff8000000000000000000ffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffc0000000000000000007fffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe0000000000000000003fffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff0000000000000000001ffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff8000000000000000000ffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1ffffff00000000000000000000000000000007fffffc0000000000000000000000000000001ffffff00000000000000000000000000000007fffffc0000000000000000000000000000001ffffffffffff80000000000000000000000000000003fffffe0000000000000000000000000000000ffffff80000000000000000000000000000003fffffe0000000000000000000000000000000ffffffffffffc0000000000000000000000000000001ffffff00000000000000000000000000000007fffffc0000000000000000000000000000001ffffff00000000000000000000000000000007fffffffffffe0000000000000000000000000000000ffffff80000000000000000000000000000003fffffe0000000000000000000000000000000ffffff80000000000000000000000000000003ffffffffffff00000000000000000000000000000007fffffc0000000000000000000000000000001ffffff00000000000000000000000000000007fffffc0000000000000000000000000000001ffffff]

/-- Transformation bitsets for source pair (2, 4), in target-pair order with the diagonal last. -/
def colRow8 : Array Nat := #[0x3fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe000000,
  0x7fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc000000000000,
  0xffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff8000000000000000000,
  0x1ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000,
  0xffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff8000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff8000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff00000000000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff00000000000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000000000001ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff]

/-- Transformation bitsets for source pair (3, 4), in target-pair order with the diagonal last. -/
def colRow9 : Array Nat := #[0x3ffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffe0000000000000000000000000000000,
  0x7ffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000,
  0xfffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1fffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xfffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1fffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3ffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3ffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xfffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1fffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffff]

/-- Cached 10 by 11 table. -/
def fastColumns : Array (Array Nat) := #[colRow0, colRow1, colRow2, colRow3, colRow4, colRow5, colRow6, colRow7, colRow8, colRow9]

private def buildRow (p : Nat) : Array Nat :=
  ((List.range 11).map fun j => bits 3125 (fun m => pairImage m p == j)).toArray

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem colRow0_ok : colRow0 = buildRow 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem colRow1_ok : colRow1 = buildRow 1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem colRow2_ok : colRow2 = buildRow 2 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem colRow3_ok : colRow3 = buildRow 3 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem colRow4_ok : colRow4 = buildRow 4 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem colRow5_ok : colRow5 = buildRow 5 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem colRow6_ok : colRow6 = buildRow 6 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem colRow7_ok : colRow7 = buildRow 7 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem colRow8_ok : colRow8 = buildRow 8 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem colRow9_ok : colRow9 = buildRow 9 := by decide +kernel

theorem fastColumns_eq : fastColumns = columns := by
  unfold fastColumns
  rw [colRow0_ok, colRow1_ok, colRow2_ok, colRow3_ok, colRow4_ok, colRow5_ok, colRow6_ok, colRow7_ok, colRow8_ok, colRow9_ok]
  rfl

end FiveState.Replay.BitParallel


/- A byte for each state subset specifies a winning game strategy. -/
namespace FiveState.Replay.Strategy

/-- The low nibble stores height minus one for nonterminal positions, and the
high nibble stores the pair whose distance the strategy requires to decrease. -/
def entry (packed s : ℕ) : ℕ := packed >>> (8*s)

def height (packed s : ℕ) : ℕ :=
  if base.testBit s then 0 else ((entry packed s) &&& 15) + 1

def request (packed s : ℕ) : ℕ := (entry packed s >>> 4) &&& 15

def verifies (letters : List Letter) (packed : ℕ) : Bool :=
  (List.range 32).all fun s =>
    base.testBit s || (decide (request packed s < 10) && letters.all fun f =>
      !(f.desc.testBit (request packed s)) ||
        decide (height packed (imageMask f.code s) < height packed s))

private theorem terminal_wins (ls : List Letter) (s t : ℕ) (h : base.testBit s = true) :
    (game ls t).testBit s = true := by
  induction t with
  | zero => exact h
  | succ t ih => exact step_preserves _ _ _ ih

private theorem winning_at_height (ls : List Letter) (data : ℕ) (ok : verifies ls data = true)
    (t s : ℕ) (hs : s < 32) (h : height data s ≤ t) : (game ls t).testBit s = true := by
  induction t generalizing s with
  | zero =>
    by_cases stop : base.testBit s = true
    · exact stop
    · simp [height, stop] at h
  | succ t ih =>
    by_cases stop : base.testBit s = true
    · exact terminal_wins ls s _ stop
    · unfold verifies at ok
      have row := (List.all_eq_true.mp ok) s (List.mem_range.mpr hs)
      simp [stop, List.all_eq_true] at row
      obtain ⟨short, lower⟩ := row
      apply step_accepts _ _ _ hs
      intro eq
      have allBits : ∀ j : Fin 10, Nat.testBit 1023 j = true := by decide
      have marked : (spoiled ls s (game ls t)).testBit (request data s) = true := by
        rw [eq]
        exact allBits ⟨_, short⟩
      obtain ⟨f, hf, lost, covers⟩ := (spoiled_bit _ _ _ _).mp marked
      have dec := lower f hf
      simp [covers] at dec
      have won := ih _ (imageMask_lt _ _) (by omega : height data (imageMask f.code s) ≤ t)
      simp [won] at lost

theorem verifies_wins {ls : List Letter} {packed : ℕ} (ok : verifies ls packed = true) :
    (game ls 16).testBit 31 = true := by
  apply winning_at_height ls packed ok 16 31 (by decide)
  unfold height
  split
  · omega
  · have : entry packed 31 &&& 15 ≤ 15 := Nat.and_le_right
    omega

end FiveState.Replay.Strategy


/- Winning strategies generated by strategy_table.py. Each lookup is checked against its actual letters. -/
namespace FiveState.Replay.Strategy

def key (ls : List Letter) : ℕ :=
  ls.foldl (fun h f => (h * 65599 + f.code * 1024 + f.desc) % 4294967291) 0

def buckets : Array (List (ℕ × ℕ)) := #[
  [(1741604864, 0xc1b1a180a191813098816830514050009171712051405001616110000000000)],
  [],
  [(2771152898, 0xc4b5a890a580a54070715830606340017461645045204000241100000000000)],
  [],
  [],
  [(3938987013, 0x948177607552613074514720745140076767676045122000241100000000000)],
  [(814883846, 0xc4b6a090a690a03194517450462040009481402075623000341100000000000)],
  [],
  [(437605384, 0x4c4c1b4a29582955474735444747350046464646235223004141100000000000)],
  [(3349139465, 0x5959989808560893070734040756340055555555035103000202100000000000)],
  [(3967626250, 0x5a5a198708560843070714820756140055555555235123004242100000000000), (2889167882, 0x877087507750775060615030362030006066471045204000606110000000000), (1806738442, 0x968373538383735676736626565320006450631043304000645060000000000)],
  [],
  [],
  [(1698954253, 0xd4c1b7a0b582956084766650663240007765574055223000241100000000000), (1672345613, 0x7858171666656663161616163362330075751472755514004343110000000000)],
  [(2649035790, 0x4d4d1c292b1a2b25484817842614260048481723261526004242110000000000)],
  [(155210767, 0xb5a199628172893484817440615060026551413235223004343110000000000)],
  [(1641844752, 0x4949190508083605074307010743360014141414020210001440140000000000)],
  [],
  [(1931254802, 0x1a1a196709562856266526622564250015151414045123000241100000000000), (2746267666, 0xa59187708552524072634730755340076767676235121007222100000000000)],
  [],
  [],
  [(3669433365, 0xb0b1a0708570803090909070452040059591602085716000505110000000000)],
  [(1100190742, 0xc4b1a08094809044a4a17450606060009471603054205004646110000000000)],
  [(1481332759, 0x5858575706550603070754540202020056565505045104000606100000000000), (2093324311, 0xa79688627172725282817840665060026756472231323002424110000000000)],
  [(3016044568, 0x909180706060602080816030613060007071515010101000404100000000000)],
  [(4126883865, 0x5b5b1a090a560a04080815030856150007070707055105000202100000000000)],
  [(2739118106, 0xb4a2a7958582544074507730745250076767676525220000140010000000000)],
  [(2029042715, 0xb4a372529293725484834424646310006440641232323000644140000000000)],
  [(4099995676, 0x9a3a389599593895676767626565330096359631945424009635160000000000)],
  [],
  [(2506050590, 0xd5c1b99095509924a4a14530755140029481776225122004343100000000000), (2186253342, 0xa69381619193814272727221564330016161611151524001616160000000000)],
  [(1181856799, 0x5959380708570803060632320606320055555555045104000202100000000000)],
  [(2647101472, 0xd4c1b7a38383835494917463434340078471674024102004343100000000000)],
  [(3414767649, 0x1818180407071504060606010606150013131313020210001310130000000000)],
  [],
  [(832373795, 0x7848177576167673774517453313330018181472461614000442110000000000)],
  [(3456909348, 0xd1c1b173818381319191917341434001a1a1612381816001515110000000000)],
  [],
  [],
  [(936909863, 0x4949188727562713464614824646140045454545225122004141100000000000)],
  [],
  [(2537527337, 0xb4a2a0809092605076507640663060005442402030320000140010000000000)],
  [],
  [],
  [(544421932, 0x958093857570404360636333606310005050505055200000500050005000000)],
  [(2434394157, 0xa39383898983893272727220734330009363731252525001616160000000000)],
  [(4276945966, 0x6b4b2b080a0a2706096409640564050065452501030320000240020000000000), (3904874542, 0xe3d3c370c5b3a948b898982062533000a373831065424000735160000000000)],
  [(570428463, 0x1818189697979793161616163434340015151532151515001111110000000000)],
  [(1805962288, 0x958360607553602070733030755330046463606045104004343100000000000)],
  [(3904881713, 0x6a5938160a593816575757526565330016161611155415001616160000000000), (1445777457, 0xe2d1c090b1a0b050a281926061406000b1a1703081725000422110000000000)],
  [(2454262834, 0x2929292909092222080604030806010047032703050220004740040005000000), (3572265010, 0x808870427272704082587810522050006060601030321000625060000000000)],
  [],
  [(1444019252, 0xa39373538383735666636626464320026352631243324000635060000000000)],
  [],
  [(2615180342, 0x837083707070432363636033636310005340534010100000530050001000000)],
  [(1180067895, 0x4a4a198828572854464634834646340045454545235223004141100000000000)],
  [],
  [],
  [(1774154810, 0x707360406060601070733330606330005050504055205000202100000000000), (3581024314, 0xb5a39370b5a3937585857525656330007360731055405000736070000000000), (1680003130, 0xe4d1c797b1a2b760a4817343615350009481673751425000442110000000000)],
  [(2512753723, 0xd7c1b753a163a733a3a1875333333004a791472071614004343110000000000)],
  [(4135571516, 0xb5a197828562614171715731756150077777777235121001212100000000000)],
  [(4171676733, 0xc4b1a98991928930a4817249615360009471614052322000442110000000000)],
  [],
  [(4124260415, 0x4a4a194827272724464634434646340045454545222222004141100000000000), (2467537983, 0xa19181637173716071407143212320008161311151513000514130000000000)],
  [(3151909952, 0x808080827272503060406040622250026262424262620000100010001000000), (517358656, 0xa69383799693894272727220664330028361831252525002736170000000000), (875609152, 0xb3a3a3608080834093736050736320009383531242424000533050000000000)],
  [],
  [(2071117890, 0x808173506060602070715150404330006340631061206000303110000000000)],
  [(2829563971, 0x2a2a192726262622282814232626140025252525212121004343100000000000), (1472107587, 0xc1b1a182a1919138a1a17840514050009181712261526001616110000000000)],
  [],
  [],
  [],
  [(3873038407, 0x3a3a393928572855363634343636340035353535235223003131100000000000), (3209233479, 0xf1e1d180a190a131b1b1b18051405001c1c17120a1917001616110000000000)],
  [],
  [(561507401, 0x1919197628283776151515151515330016161672242424001111110000000000)],
  [],
  [(3444325451, 0x1919188727162713878714820716140015151515221122001313100000000000)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(2491368530, 0x2909787868683434372337233662310026352672263520002620160006000000)],
  [],
  [(3026344020, 0x808777756563404050505730505340076767676525220000100010001000000)],
  [],
  [(2965542998, 0x1818189697973793161616167464330015151572151515001111110000000000)],
  [(3052751959, 0xd1c1b180b191a130a0a1804051405000a191712071507000606110000000000)],
  [],
  [],
  [(1831060570, 0x6868686867672605066406640661060003036262030320000000000000000000), (613106778, 0xc4b1a990a5999920a4833030766330059451745045204000341100000000000)],
  [(4167529563, 0x6a4a2a0809092605076407640664060065452502030320000140010000000000), (1882659931, 0x909570508535701080836050733360024242472245124000202100000000000)],
  [(3158468700, 0x957090438573804085756510505320006340601035203000634060000000000)],
  [],
  [(1719788638, 0xc5b1a7927562714181815732756150077777777225122004242100000000000), (2671314014, 0xa790a0608170803191916060514050007751671041204001515110000000000)],
  [(2171981919, 0x909282608082525173517030404320016441602030321001641160000000000)],
  [(4281778272, 0xc5b1a9929552992494914430755140019581776225122004242100000000000)],
  [],
  [(1578113122, 0xb1a198609170904080817830615060046151412045204004343110000000000)],
  [(3735854179, 0x1a1a198708560854060634820606340015151515035103004141100000000000)],
  [],
  [],
  [],
  [],
  [],
  [(332603497, 0xc4b1a990a5999920a4533030745330059481746045204000341100000000000), (2646294633, 0x837277556562525164516120404330016331671525221001641160000000000), (3377643625, 0x808170508171705070716030404120006150601061306000505140000000000), (396207209, 0xa49187737373734371637163333330077451473074514000442110000000000)],
  [],
  [],
  [],
  [(731782253, 0x707767655550303070776765555300004040472045100000400040004000000), (1400107117, 0xd3c39375b5b39053a3a37840736320088383631065424000533050000000000), (3495041133, 0x9919189507162592969614131616140096159615932322009312110000000000)],
  [],
  [],
  [],
  [(2032991345, 0x1b1b1a8829172914666615826666150016161616231123004141100000000000), (113879153, 0x808170508161702080817053613360006061431060614000303110000000000), (1841944689, 0xc4b1a48991927930a4817240615060009471642051321000442110000000000)],
  [(956595314, 0xb0b1a790a573856373617850564330066665574065225000101100000000000), (2224129138, 0xd3c1b183a3739340b3a17050606330009381603053205000734110000000000)],
  [(663782515, 0xc0c3a090b383a34070735030707350077777777063206000101100000000000)],
  [(2194200692, 0x4b4b1a8929182914474715834747150046464646231223004141100000000000)],
  [(236557429, 0xe4d1c797b1a2b760a4817848615360009481673751425000442110000000000)],
  [],
  [(3885219959, 0x7b7b3a090b383a34070735030707350076767676063206000101100000000000)],
  [],
  [],
  [(4154892410, 0xa29193809672626363635353562340025241433252421000120100000000000), (3662867578, 0xc0c1b770a182976080816250713350009271872050524000322110000000000)],
  [(3785334907, 0x4848460607452403060606060441040045454202454520000241100000000000), (1078295675, 0x928282607073603868686820404320037352721050524000633060000000000)],
  [],
  [],
  [(991294590, 0x2727363607151313362432323624300026350635261120000620110006000000), (502456446, 0xc7b5a770808080309095504040404000a777672065306000505110000000000)],
  [(4222849151, 0x1a1a1a8958582714166416831664160015151515525221001010100000000000), (2266431615, 0x4c4c1b9a08470894494945453443340046464646024102004545100000000000), (1817435263, 0x7949188687178783781718867413340009461572074615000542110000000000)],
  [(1729719424, 0xb2a288659592855171717831616240016252321545423001212120000000000)],
  [],
  [(688216194, 0x5c5c1b7a08080805595956560553050057571774025102004444100000000000), (3367634050, 0x5a2a282699992894171717841515150056562321565623001212120000000000)],
  [],
  [(3862493316, 0x978777508167704060614140303030007077672061306000505110000000000)],
  [],
  [(3922923654, 0x7a4a197738183874161616163313330075451472754514000342110000000000)],
  [],
  [(3364907144, 0xb3a0a790a183434393715153966320004330372031100000430110003000000)],
  [],
  [],
  [(714887307, 0x7878177578781771767614236666140078781775222222004242100000000000)],
  [],
  [],
  [],
  [],
  [(792514704, 0xa590a070a593434083608360505340004530401045320000230020000000000), (991551632, 0xd4c1b7a0b583956097717250563330008085574065224000241100000000000)],
  [(2225949841, 0xa49187708262592084514230745140077771776042221001341100000000000), (2923470993, 0x1919197798983893151515151414330036352672363526001111110000000000)],
  [],
  [],
  [(1658620052, 0xe4d1c7b094809654a4a17460664350008471674024102004343100000000000)],
  [(3484666005, 0x7a7a29880a272924767625830606250076762574062225000101100000000000), (2628285589, 0xa6938370a693835272727220664330028361831252525002736170000000000), (1040098453, 0x935283326352633141414331414320027352731263526001212120000000000)],
  [(483008662, 0xd5c1b180a570a55090916040505050008081703065206000606110000000000)],
  [],
  [(4080954520, 0xc2b1a7899199994192718267514350008571673075625000522110000000000)],
  [],
  [(676128922, 0xd4c8b080a190a044b4b17860645060009478642051305004646110000000000)],
  [],
  [(2566615196, 0xc7b7a870a180a05090917840665060047767572051305004444110000000000), (491882652, 0xd5c1b170a560a54090915037616150078481775045204004545110000000000)],
  [],
  [],
  [],
  [],
  [],
  [(1983003810, 0xb7a197608170875086755040463040007766572055305000606110000000000)],
  [(3979940003, 0xa390a390a173636380415043813320005331433051100000500110005000000)],
  [(3453595812, 0xb0b99090a589993060614030606140007070707055205000101100000000000), (1825514660, 0xc3b39350c3b38343a3a39353636320008370831083708000433040000000000)],
  [],
  [],
  [(189893799, 0x937383607073534161616160303320017341731073425001533150000000000)],
  [],
  [(2796903593, 0x867080508672705062506020663060045642501040420000340030000000000), (188376233, 0x5959188727562713474714820756140055555555225122004242100000000000)],
  [(558642346, 0x1919888817171414371536830712310016451534165310001640150006000000)],
  [],
  [(3430346924, 0x3939383807360733393934340736340035353535023102003535100000000000), (3897204908, 0x7b4b1a790a572855076635740766350076767676055223007141100000000000), (3345509548, 0x9a9a199608170892382817233614360097971515242422004343110000000000)],
  [(2442902701, 0xa39187708563756073536350634330008371473755214000231100000000000)],
  [(913428654, 0xa0a790409091604081508010715160013131371020210001310130000000000), (1365830830, 0xa0a292709092525092628250303220008242721062424001623160000000000), (1307973806, 0xa79187536163675474714043333330008081772051305004646110000000000)],
  [(841337007, 0x909686809672604062506250662060005056363050521000000000000000000), (4124296367, 0x1919190708160816050505020505050014141414031103001212100000000000)],
  [],
  [(2438251697, 0x918178537161702181817853513350086861571861615000404110000000000)],
  [(3228723378, 0xd5c3b360c5b3a350a292922056433000a363831055424000735160000000000)],
  [(3067864243, 0x9848171796569692574615139545140008171616045223009342110000000000)],
  [(3754695860, 0xd5c1b162a552a934a1a1413075514002a591816235223004343110000000000)],
  [],
  [],
  [],
  [(197329080, 0x857270705530501868686860553050024242424245124000202100000000000)],
  [(2779581625, 0xb3a0b3a39393535383437333834310007360736033200000740070003000000), (140138681, 0x1b1b1a8929152913898914820715140018181776221122001313100000000000)],
  [(1716830394, 0xd2c2b250b162a234a4a1825046304004a292422071624004343110000000000)],
  [],
  [(3637648572, 0x4a4a198708560893060614820606140045454545235123004141100000000000), (910746812, 0x1919197608082774151515151414230026252672265426001111110000000000)],
  [(2539595965, 0xb5a197808562673092715240856150077777777035121000422100000000000), (1518140605, 0xd5c1b162a552a930b1a1413075514002a591816235223004444110000000000), (80950461, 0x5d2d1c797b1a2b75582817267614360058281773565625005222110000000000)],
  [(1909506238, 0x707070704040401666666660462040005050505010101000303100000000000)],
  [(3610157247, 0xa390a3938383535371437333714310016161616033200001610160003000000)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(3014774982, 0x968370598683693070707020463310006060601053405000633060000000000)],
  [(638794951, 0x1818177618151713181814020715140018181776031103001414100000000000)],
  [],
  [(1649008841, 0x2998888827272493371536830712310026452534265320001640150006000000)],
  [(3646780618, 0xc4b99290a589993084614230745140097979626055224000241100000000000), (3663744202, 0x978097507160712181818750413040009781671071616001515110000000000)],
  [],
  [(2655262924, 0xb3a0b3a1a183535390716163907320004330433041100000400110004000000)],
  [(539420877, 0x909090409090904080817020303110009150901061306000815170000000000)],
  [(588563662, 0xa79787518181875070716020404110008160871051305000716160000000000), (1953243342, 0x948171796969694281814144616140009451745232323000542110000000000)],
  [],
  [(1553073360, 0x5d5d1c0a0b580b65090916050664060067671703045104000202100000000000), (44093648, 0xb5938170a593817575757525656330016161611055405001616160000000000)],
  [(3047789777, 0xa59187707550773464634344655340076767676225122004242100000000000), (1193500881, 0x958777707550773060634040655340076767676035103000202100000000000), (81503441, 0xb4a197827272773094534240745340076767676222222000541100000000000)],
  [(2661045458, 0xe3d3a360c5b39351b3a36350736320009383531055424001433140000000000)],
  [(4063430867, 0x857080508576605066406640664060004530401045320000240020000000000)],
  [],
  [(571522261, 0xa0a797908082605076407640764260004047373020220000140010000000000), (2103710933, 0xd4c1b1a2a2928260a4716140624130009181715052322000542110000000000)],
  [(1971870934, 0xd4c1b480a1928840a4917840615060009471642051322000543110000000000), (3725495510, 0xb4a199608170893494917440615060026451413234223004444110000000000)],
  [(3225155799, 0xc7b1a8729182945494917840665060027761572241324004444110000000000)],
  [(3871017176, 0x2938293829162525370416043763320006336433061120000600110006000000)],
  [],
  [],
  [(2901099739, 0xb4a197738183894378637863414340077561573075615003342110000000000), (739291355, 0xc4b1a7829192976284716842515250008471573241424002342110000000000)],
  [(620409052, 0x1b1b1b689a9a3994171717176565330016161662161616001111110000000000)],
  [(2721408221, 0xb3a2a0809093434393739060505320004332301020220000330030000000000), (4130212061, 0xb5a1a0809650964696917060562050004041301025102000303100000000000)],
  [],
  [(2601471199, 0x4949270708462503464646460442040045452202454521004141100000000000)],
  [],
  [],
  [],
  [(2817499363, 0x786078655550382078607865555300004830453025100000440040002000000)],
  [],
  [],
  [],
  [(1128577255, 0x1b1b19850a181984898915820716150014141212031112001313100000000000)],
  [(3839441128, 0xb4a197809172814084615730846150077777777041223000241100000000000)],
  [],
  [(408193258, 0x1b1b1a8809170914070715820707150016161616031103004141100000000000)],
  [(1281105131, 0xa59180608550802070714820755140017171706045104000303100000000000)],
  [(2421803244, 0x2727363636153232072413133624300026350635061120002620110006000000), (2176004332, 0x1b1b1a0809170914080815020817150016161616031103001313100000000000), (3198522604, 0xb4a191928282826394734342515340008471624232323000542110000000000)],
  [],
  [(2501966062, 0x5959380708760804060634030606340075757575055105000202100000000000)],
  [(1192493295, 0x3a1a3a143a1a3a14292929223313330038181511242424000746150000000000), (978210031, 0x9979187537163792181817753313330096961472961614004343110000000000)],
  [(4053138672, 0xb4a199738183894371737173414340008461573084615003342110000000000)],
  [],
  [],
  [],
  [(1061354740, 0x1717175536143611070736523614360015151515235123001212100000000000), (681595124, 0xc1b1a170a180a031b1b1a170614060009091612091816000505110000000000)],
  [(3815434485, 0x5d5d1c7b094809455a5a56563453340057571774025102004444100000000000)],
  [(4121446646, 0xc4b2a880a192825894817840645060009472623061422000542110000000000)],
  [(1379838199, 0x1a1a1a7799693894161616167564330016161672151515001111110000000000), (3588278519, 0x8b8b1a8609170982181818863414340087871573871715004343110000000000)],
  [(2000811256, 0x7818177576163592761576157313320096961472161614007312110000000000), (104432888, 0x7a7a197628172805777715242424240027271772261326000303110000000000)],
  [(3698606329, 0xd1c1b160a560a133a591816335233000a191512075615001414110000000000), (3031103737, 0x7929187677177773082617250413040078181572761624000522110000000000), (2168488185, 0xb4a494709184743070715030563050008466642040404004646110000000000)],
  [(1237840122, 0x7a4a199798189893171717177413340076461572764615007342110000000000)],
  [],
  [(1827640572, 0xb4a191928282826884716842515250008471414232323008342110000000000)],
  [],
  [(4182003966, 0x7b4b1a790a562814774715730756150076767676045122007141100000000000), (3322949886, 0xb0b1a390a573857373637360564330066661534665215000101100000000000)],
  [],
  [],
  [(1376262401, 0xa79197628172876484816430514050047471471231223004747110000000000), (417552641, 0x938373598383693878737838434320016351631163516001433140000000000)],
  [],
  [(3991167235, 0xa38380509183613878787830404320007350701863526001633160000000000)],
  [],
  [],
  [(151818502, 0x5959370708963793060633030606330055555555045104000202100000000000)],
  [(2670490887, 0x9757161695559592565614139555140017171616235223004343110000000000)],
  [],
  [],
  [(1720256778, 0x4848979727962793464634344646340045454545235223004141100000000000), (3573354762, 0xa19787508160812070707030413040008771671061406000505110000000000)],
  [],
  [],
  [],
  [(1653507342, 0x3818171756565656353515153434340006151414535213003212110000000000)],
  [(2852074767, 0xb4a2a7958583434073507730735340076767676525220000140010000000000), (232175887, 0x9a2a1a790a582794962516259625160095241573055221009020100000000000)],
  [],
  [],
  [],
  [],
  [(1387230484, 0x808370507073603082737830404320006350601050524000633060000000000), (7718164, 0xc4b1a8729182945898917840665060027466542241324004545110000000000)],
  [],
  [],
  [(577071383, 0xa49370708563754574533030745330008083606045204000241100000000000)],
  [(2762454296, 0xc4b1a7839193976384716743414340008471573351515003342110000000000)],
  [],
  [],
  [(2469063963, 0xa69381699693894272727221564330016161611252525001616160000000000)],
  [],
  [(694562077, 0x9797979717179292361336133612310037341534073420003630150006000000), (3540156701, 0x1b1b39169a9a3994282828221515330017171711262626001717170000000000)],
  [],
  [],
  [],
  [(2593468705, 0xb7a597608173703080855730404320009777672065306000505110000000000)],
  [(721828130, 0xf1e1d163b171b133b3b1916333333000c1a1512081715001414110000000000)],
  [],
  [],
  [],
  [],
  [],
  [(3941215528, 0xb5a39364a4a3944080808020505330009373731065406000645060000000000)],
  [],
  [(2977255722, 0x7878970708969793060654030606340075757575055205000101100000000000)],
  [],
  [(398743852, 0x2828282827272323371437143612310056541573565420004640150006000000), (2631558444, 0x5757565635353535373756563434340054545353025102004444100000000000), (4124474668, 0x7a4a197738183893161616163313330075451472754514007342110000000000)],
  [(534637869, 0xa59180726552602575714532655140046464646235123004343100000000000), (3999454509, 0xb5a197827552793474714830755140076767676225122004242100000000000)],
  [],
  [(3847925039, 0xa19181637173713181818163414340047471512371715004444110000000000)],
  [(3284408624, 0xb5a190709660904080816050663060006551402045104000303100000000000)],
  [(416916785, 0x4848978727962793464614834646140045454545235223004141100000000000), (3054511409, 0x7959188687668763787818860462040058581572075615004343110000000000)],
  [],
  [(1395564851, 0x1b1b1b770a592876161616646565250016161672755423001111110000000000)],
  [(3577699636, 0x9848280798489696044204010442040005050505030320000140010000000000), (526849332, 0x7a5a797908660865070776060463040075757474035103000202100000000000)],
  [],
  [(3061613878, 0xc4b1a7939393934394517453333330079181473461614000442110000000000)],
  [(1655977271, 0x6a6a39780a373934666635736664350007073675763226000101100000000000)],
  [],
  [],
  [(1321774394, 0xb5a197828552804070734730755340076767676235123000202100000000000)],
  [],
  [],
  [],
  [],
  [],
  [(2403280192, 0xa49187707262573084534240745340076767676032221002441100000000000), (187796800, 0xb2a2a8369691883090936826262310009342821253325000734160000000000)],
  [],
  [(111135042, 0x808080408150802171717040512050006060601061506000303110000000000)],
  [(281171267, 0x948171606450642181817160312030047471441064514004646110000000000)],
  [(2541562180, 0x948171726262625074514142645140027161716232323000442110000000000)],
  [],
  [(1075336518, 0x3939393598989893272727223434340036363631252525001616160000000000)],
  [],
  [],
  [],
  [],
  [(75009355, 0x7a7a99080a379993060634020606340075757575055105000101100000000000), (3996782923, 0xb5a280709662804080816050663060006552302045123000303100000000000)],
  [],
  [(2379948365, 0x938093857573434666336336663310006350635035200000640060003000000)],
  [(3885076814, 0x4949187778671863464646460462040045452372454523004141100000000000)],
  [(3984722255, 0xc1b1a070b181a14090916030505050006060601061206000606110000000000)],
  [(1987695952, 0xd4c1b7a9a9a9a930b461846341434007a191573471715009442110000000000)],
  [(2145503569, 0xb0b1a090a573857060606060505330007071504075215000101100000000000)],
  [],
  [],
  [(2273761620, 0x2a792a7919172504386616153866320025732573141120000300110003000000)],
  [(523085141, 0xa59189697179794484817453616360026551413235223004444110000000000)],
  [(4078221654, 0xc1b1a870a180a05090918840716070047161512051305004444110000000000)],
  [(2536372567, 0x2929298857572654862486838624260025252525525220000120010000000000)],
  [(3201539416, 0xa59987828552893070714830755140076767676235123000202100000000000), (2814594392, 0xa0a980809579893060654030606340007760776055205000101100000000000), (2855843160, 0xb0b59080a573954060615030606340007760776055205000101100000000000), (952928600, 0x958171737561616363615153434340007551414545212003313110000000000)],
  [(2479439193, 0x2929182726262622282834232626340025252525212121002424100000000000), (1659072857, 0x4a4a598829572954666615836666150076767676245224004141100000000000), (660978009, 0x7a2a287549492875374527213543350006060671040422000645060000000000), (591339865, 0xd3c3c360b191a130b595852053433000a373831065425000716150000000000)],
  [],
  [(3039198555, 0x7747161695659592161616167362330075451472754514000342110000000000)],
  [],
  [],
  [],
  [],
  [(4149249376, 0xe4d1c7b094709744a4a16450947160078787878024102004343100000000000)],
  [(247229793, 0x1a1a1a890a582714162516831625160015151515845221001010100000000000)],
  [(3679621474, 0x4b4b1a7999999993484815153434340048481773261426004242110000000000)],
  [],
  [(3164160356, 0xc6b1a9728182894494917850665060027661562231323004444110000000000)],
  [(2467528037, 0x968096817171414666316636663110026152615261220000600130006000000)],
  [],
  [],
  [(3195440488, 0x5959980809559893070714030755140006060606045104000202100000000000), (3980631400, 0x5a5a380809583804070733030707330056565656055105000202100000000000), (1399913832, 0x7979187527162772767614147616140017171775232323004343110000000000)],
  [(3423004009, 0x1919197618183794151515151414330036352672363526001111110000000000)],
  [(3534869866, 0xa0a797908082605076507640763260004047373020220000140010000000000)],
  [],
  [(265354604, 0x808979708563793050554040505330036353635065206000101100000000000), (1177877868, 0x5959195698179893161616163412340055551551555515004242110000000000)],
  [],
  [(3679888750, 0xd3c3b370b6a39350a2819220664330009373831062524000735160000000000)],
  [(2371576175, 0x1a49383867676666363536353562310015441433154410001540140005000000), (2534526319, 0x948177607452413164514721645140076767676234120000241100000000000), (1790350703, 0xa49154406651541686813620665130047471544224122004646100000000000)],
  [(852318576, 0xa19181609171813484818160514050047471512471715004444110000000000)],
  [(2401440113, 0x948177607552572074514230745140076767676025121001341100000000000), (491884913, 0xd1c1b170a182693991915130716140099161815042322000412110000000000)],
  [(3871502706, 0x5b5b1a5899199993171717170413040056561552565615004343110000000000), (2528487794, 0xd7c2b753a163a733a2a1875332333000b792472071624004444110000000000)],
  [],
  [],
  [],
  [],
  [(3559626103, 0xf4e1d7a7c1b3c751a1919180614350009481773084716000442110000000000)],
  [(2217732472, 0x3939390809093434383738060505310003320301020220000330030000000000), (585301368, 0xb5a199728182894484817450606060027561503245224004444110000000000), (936360312, 0xc4b1a7839193994184618463414340097971573371715003342110000000000)],
  [],
  [(1384512890, 0x4949290449492704084208010542050006060601030320000640060000000000)],
  [(1828307323, 0xb3a38360a0a3804393938363737320007070731070707000533050000000000)],
  [(2237344124, 0x6767161665656562666614146565140017171616232323004343110000000000)],
  [],
  [(2487155070, 0xc4b1a9629172993282817242615260026451414232323000442110000000000)],
  [(3156476287, 0xc5b1a8929552913494914820755140019581776225122004242100000000000)],
  [],
  [],
  [],
  [],
  [],
  [(2197679493, 0x1818363537373635171736131616320015151511043304001515150000000000)],
  [(2087693702, 0x7a7a59880a573954060615830606340076765574055205000101100000000000)],
  [(3904738695, 0x2887288756562382878637865555310025832533255120000440040002000000), (3651834247, 0xb4a198728182825884817842615260027461523241424000542110000000000)],
  [],
  [(1192744329, 0x7919187677173633771617150413320018181572761614007312110000000000)],
  [(755576202, 0xb5a39360b5a3936080808020505330009370931065406000837080000000000)],
  [(2505039243, 0x928288467673514070786836363320007342621853425003633160000000000)],
  [(757608844, 0xd3c3b360b3a39340a293722052432000a362831053323000735160000000000)],
  [(1813002637, 0xb4a197809172614084615730846150077777777231221007241100000000000)],
  [(938731918, 0xe4d1c797b1a3b750a4817247615350009481773761426000542110000000000)],
  [],
  [(1120635280, 0x2929292918182323471447140712010008051673080520004740160007000000)],
  [(365823377, 0x909090528282805082608010412040007071311020221000726130000000000)],
  [(816129426, 0x1857261608572616858585838555240007542321255423001212120000000000)],
  [],
  [],
  [(3881259413, 0x1818373756565656081337323613310015341534055110001510150005000000), (1617757589, 0xc5b1a9899589994494917050606060048571603055205004444110000000000)],
  [(3041871254, 0x7c4c1b770a183976784817233614340078481672751325000442110000000000)],
  [(3150377367, 0xb5a190609550902070732320755320008081706045104000303100000000000), (3860716951, 0xb1a198628172814484817830615060026151412235223004343110000000000)],
  [],
  [(1719138713, 0xd1c1b180a1927240a191613071614000a171815052322000412110000000000)],
  [],
  [(2424640923, 0xb0b19051a1a1905181518110613060007071601040412000715160000000000), (1589258651, 0x1717666556562652151515150463040056566261565622001111110000000000)],
  [],
  [(76810653, 0xb392a3598989893095857521414330018363731555425001616160000000000)],
  [(4080852382, 0xb4a373639393736484835424747310006450641043304000645150000000000), (4014748062, 0x7d4d1c780b193a76181816730713340077777772751415000442110000000000)],
  [],
  [(4285863328, 0x2919989828189292381336130712310027341534075320001640150006000000)],
  [],
  [(3155311010, 0xa79192538163802686818253462340007072471071624000303110000000000)],
  [(404785571, 0x6969180708650861070733030765330066666666045204004242100000000000)],
  [(867124644, 0xa0a69690a682704050505050562050006066363060621000000000000000000)],
  [],
  [(1778905510, 0xb4a696907960794484816450665060006457474024102004343100000000000), (3965383078, 0xd4c1b8a0b583956080817840553330009875525065224000241100000000000), (3677391270, 0xd1c1b170a1837130a181815051432000a191612071614000513110000000000), (2314517926, 0x7a7a198628172825070707830614060078781572241324002323110000000000)],
  [(2344843687, 0x2929181807140711292915220714150016161616211121001313100000000000)],
  [(2657901992, 0x7848177576167692074507453313330096961472461614009342110000000000), (1210512808, 0xb4a191828272626374615153434340007461514242322003342110000000000)],
  [(746910121, 0xb5a197808560873474715444756150077777777225122004242100000000000), (3116457, 0xc5b1a7929562904080815730856150077777777235123000202100000000000)],
  [],
  [(201150891, 0xd3c3b360b4a49440a595852056433000a373831065425000745160000000000), (1219408299, 0x9949189537163792174517453333330096961433461614009342110000000000), (985722283, 0x5757161655555552171716163333330056561473555514004343110000000000), (3728260523, 0xa49181827272726084614142424140007461515232323000542110000000000)],
  [(1916530092, 0x707767605050303070776760505300004040472010100000440040001000000), (3119311276, 0x1b1b38155a5a3815191935151616320017173411545424001313130000000000), (2011263404, 0x5a5a195738183844161616163313330055551452555514004343110000000000)],
  [(654297517, 0x4a4a598829572954060635830606350075757575245224004141100000000000), (755138989, 0xd3c3c370b9a49930b282922063433000b373831062524000745160000000000)],
  [(100091310, 0x2727161626261612272714822626140025252525212121001313100000000000)],
  [(2122915247, 0x5a5a690809660904070715030766150076767676055105000202100000000000), (187754927, 0xb5a39161a1a3914585758520505330017173611565426001515150000000000)],
  [],
  [(2223474097, 0xd3c3b360b4a49930a595852053433000a373831565425000745160000000000)],
  [],
  [(3616691635, 0x6a6a39880a373934666635836666350076767676263226000101100000000000)],
  [],
  [],
  [],
  [],
  [],
  [(2153292217, 0x837173526162622464615150404330026332631261226004242110000000000)],
  [(3010177466, 0xd2c29280b9a28941a2926250625220018272521072624001423140000000000)],
  [],
  [],
  [(486158781, 0xa39888867672534363636833662310027352635273520000630060006000000)],
  [],
  [(1354516927, 0xa0a797907650764080816050763160004047373010101000202100000000000)],
  [(4196395456, 0x4848172627551713454514224545140026262626245124004141100000000000), (2580445632, 0x5959188727562753868614838656140055555555225122004242100000000000)],
  [],
  [],
  [],
  [(3164024260, 0xb4a197738183875784618463414340019191573371715003342110000000000)],
  [(1408378309, 0x5949190708570803060614020606330055455545045104000241100000000000), (3991943621, 0xc5b37070a563702080833030856330009093707055105000404100000000000), (3679246789, 0xc0c1b0a0b583955070716040505330007075635065206000101100000000000)],
  [],
  [(3788671431, 0x857175506550655464614030442040046461351025102004646100000000000)],
  [],
  [(1948816841, 0xb3938060a393734080808030534320007360701063506000733070000000000)],
  [(230615498, 0xc4b19280a571954374634230745340008081726055224000241100000000000)],
  [(1227777483, 0x5858575706650605080856560664060054545353025102000404100000000000), (644668875, 0xd4c5a690b582a54096715630765150008081726065224000241100000000000)],
  [(2890631628, 0x2a78197827272573374536140712310026452574265320000640150006000000), (2205088204, 0xa59793958585555370456333704310006750675065200000600060006000000), (906617292, 0xa39373529293724383837353636320026262631262626001433140000000000)],
  [(2020752845, 0x948154405050541070713020505130046461544034103004646100000000000)],
  [(3597894094, 0x948177607552513164514721645140076767676235121000241100000000000)],
  [(3638606287, 0x2727278655552323070707865555310004040472045120000400040004000000)],
  [],
  [(3894246865, 0x4747170796969696054305010543050014141414020210001440140000000000)],
  [],
  [],
  [(867119572, 0x606060605530501040404020453040006060606055105000202100000000000), (259315156, 0xb2a292609170903696919260563050008082522081725000404110000000000)],
  [],
  [],
  [],
  [(288143832, 0xd3c3c380b1a1a130b292922073433000b383831072524000716150000000000)],
  [(2443912665, 0x1b1b1b770a693875161616160664330017171772151515001111110000000000)],
  [(1977383386, 0x998099809672693052405240562050006066565060621000000000000000000)],
  [(1263385051, 0x2929080807072525092306020723010026042604050120002620060005000000)],
  [(3094575580, 0xb5a197826552644474734732655340076767676225122004242100000000000)],
  [(381581789, 0x7a4a198809172814076615830766150076767676041223007141100000000000), (2625777117, 0xd6c3b370c3b3a340a281922066433000a371931062524000836170000000000)],
  [(69788126, 0x2a2a2a3329292933282836213434320009353831222222000735160000000000)],
  [],
  [(2960231904, 0xa49978708969793088654830606340007450745045204000241100000000000), (2410186208, 0xb5938170a593815575757520664330016161611155415001616160000000000)],
  [(733201889, 0xb5a197727562702585815532756150018181877235123000404100000000000), (1041776097, 0xb2a1a7709582874080816150524230008262772075326000321110000000000)],
  [(2019589602, 0x776077607150505070414040763110006736573061200000600130006000000)],
  [],
  [],
  [],
  [(1863055846, 0xb5a39370a494844585857520635330027362731255425000645060000000000), (3454150118, 0x1a3938350a393734888838830534320007360731063506001433140000000000), (3844336102, 0xc0c1b770a181977080816150813160019171972050514000312110000000000)],
  [],
  [],
  [(4200118761, 0xd1c1b787a191a75091766160664150008175673755415000412110000000000)],
  [(1839495658, 0xb5a191929551912898914820755140029581776225122001313100000000000)],
  [],
  [],
  [(2136276461, 0x1919191918181414170312121703100006150615061100000600120006000000)],
  [(446401006, 0xc2b29270a0a28042a2927250625220008272621060624000523050000000000)],
  [(2753075695, 0x2808070757570505282207220351010026541601265420002620160003000000)],
  [(663649776, 0x1919191918183434463346333611310017351212173510004640120006000000), (2918015472, 0x6a6a99280a379993060634220665340027271726255125000101100000000000), (2642408944, 0x918171509161712481817153413340046461471461614004343110000000000)],
  [],
  [],
  [],
  [(698130932, 0x1b1b1a0809170916060606020513050015151404031103001515100000000000)],
  [(3505754613, 0x4949270708672703464646460462040045452202454522004141100000000000), (855920117, 0xa58381409583814095856513535320007360731035203000736160000000000)],
  [],
  [(3464113655, 0xa49274509092503484827454646210006060641060625000442040000000000), (3165285879, 0x1a1a1a6799992894868686846565230017261762962625001111110000000000)],
  [(3002074616, 0x9828272598162792481817253413340046462422461624004343110000000000)],
  [],
  [(2686197242, 0x1a1a190708160814363634023616340015151515031103001313100000000000)],
  [(1290353147, 0xb4a199708080894494917450606060027461503244224004545110000000000), (1435369979, 0xc4b1a99292929930a1814144616140029451745232323009442110000000000)],
  [(287742460, 0x1919198728562856252525822525250014141414235123004141100000000000)],
  [(2323486205, 0xe4d1c480a190a944b4b17860645060028471642241324004545110000000000)],
  [(2661106174, 0x5b5b1a0857662764090916050663060055551402515121000303100000000000)],
  [],
  [],
  [],
  [],
  [(1615283715, 0xf4e1d7a7c1b2c760b491674071435000a491873751525000542110000000000)],
  [(2072550916, 0x1919197618183775151515151414330036352672363526001111110000000000), (771819012, 0x7959181767666763171717170462040076761572765615000303110000000000), (2608478724, 0xd5c1b162a552a444a1a1413075514002a591816235223004343110000000000)],
  [(3483530757, 0xb5a191708560854676715036565150008571616045204004545110000000000)],
  [(1315047942, 0xe1d1c090c1a0c150b0b1804071607000a181712051305000606110000000000)],
  [(2508605959, 0xd2c1b799a1a9a94192718260514050098981673971725000522110000000000)],
  [],
  [(3178180105, 0xb4a197827172714084615732746150077777777221222007241100000000000), (3908607497, 0x909373438383704080837340505320006060601063306000303030000000000), (2607642121, 0xa49189727272793084514140745140027162716232323009442110000000000)],
  [(119039498, 0x5a5a190708170803060614820606140055555555045104000202100000000000)],
  [],
  [(2459523596, 0xa590a3958580404370556333705310006550655065200000600060006000000), (1129451020, 0xb4a380809573854060633030606330056455645045204000241100000000000)],
  [(1305981453, 0xb1a192709181713091815150514050008161712242424001616110000000000)],
  [(4016735758, 0x2998888817172493361536833612310037341534073420003630150006000000), (350033422, 0x948282657572525174517130404040016441602535321001641160000000000)],
  [(1482421775, 0xe4d1c797b1a2b950a4817847614160009481773761525009442110000000000)],
  [(2825778704, 0x7949181767666763171716160462330076461572754514007342110000000000)],
  [],
  [(84481554, 0xa49370708963793060633030606330007450745045204000241100000000000)],
  [],
  [(2286713364, 0xa990a990a682793062406240662060005050505050521000000000000000000)],
  [(1355607573, 0x1919193758582853151515153434340056565632565623001111110000000000)],
  [(2140893718, 0xd5c1b085a575a0309091613095716000a0a0a08055205000404110000000000)],
  [],
  [(2230883864, 0x3838280507073434060606050606340035352501030320000230020000000000)],
  [(3933040153, 0x1a1a371559593715181835841616320086863411545424001313130000000000)],
  [(3169140250, 0x6818171566163613656565156262320016161412161614001313110000000000)],
  [(750630427, 0x4b4b1a3839193934474756153564350047476633365426004242110000000000)],
  [(794614300, 0x707070406063504073607830505320006840601030303000633060000000000)],
  [],
  [],
  [],
  [(1910363680, 0x1998199857579693162416241624160015151515525221001010100000000000)],
  [(1798978081, 0x5757161695959592161616163313330075751472555514004343110000000000)],
  [],
  [],
  [(3995404836, 0xc4b1a8709181814094817838615360008461513054312000442110000000000)],
  [],
  [],
  [],
  [],
  [(2874345001, 0xa39197798582893373715150404330096352672965326000431110000000000)],
  [],
  [(1968629291, 0xa49274508082402060606420606240047472745474721000341030000000000)],
  [(3011613228, 0x7a5a198828662804070715830766150076767676235123000202100000000000)],
  [],
  [],
  [],
  [(815852080, 0x6b5b9a9a09570994080865050564050066666666035103000202100000000000), (1424784944, 0xc5b1a880a581814891917838615360009571614045212000513110000000000)],
  [],
  [(1188417074, 0xb4a191708565793084615130745140098171816045223000442110000000000)],
  [(464554547, 0x2a58195827272453372536530722310026452534265220000640150006000000)],
  [(2241298996, 0xc3b39389a9a3994282828220735330009370931262626000837080000000000)],
  [],
  [(2110848566, 0xa48370509483643070707020443310006450601053405000642060000000000), (564783670, 0xe4d1c797b1a3b750a4817847614350009481773761516000442110000000000)],
  [],
  [(31394360, 0x909383809672626353535353562350004043333040421000000000000000000), (584190520, 0x1919180607070705171716020613060015151414031103000404100000000000)],
  [],
  [(3205374522, 0xc5b1a780a582814891917838615360009571672045222000513110000000000)],
  [],
  [(719721020, 0x5a5a198828572804878715838757150056565656235123000202100000000000)],
  [(4098902589, 0x4b4b1a4928182814474715434747150046464646221222004141100000000000)],
  [],
  [(4071764543, 0x4b4b5a890a580a54070715830707150046464646045204004141100000000000), (3941379647, 0x2a6938170a693815272727220664330016161611252525001616160000000000)],
  [(1349539392, 0x909181706061514090918170303120017141711061415001613160000000000)],
  [(3277479489, 0x2828152465651521676713626565130026261524212121002626100000000000)],
  [(2053444162, 0x909787857572504060506730605250076767676525220000100010001000000), (4194251330, 0x6868373538383735676736636464320026352631243324002635160000000000)],
  [],
  [],
  [(1199074885, 0x3939393919183434383715153806310003320332031100000330110003000000), (2721891909, 0xa49187726262624364534732645340076767676222222003241100000000000)],
  [],
  [(2676710983, 0xd5c3b360c5b3a350a695852056433000a373931065415000836170000000000)],
  [],
  [(1897212489, 0x4949295758582453565656525656240045454545545420000140010000000000), (1248514633, 0x6a4a2a792a1566154a6417640864360065452573251120004540110002000000), (1352336969, 0xf5e1d170c560c440b0b1513085615004b5a1917245224004343110000000000), (1601883721, 0xf5e1d170c560c540b0b1503085615000c4a1917045204004545110000000000)],
  [(2043186762, 0xa0a393968680404370537053762310006060633060600000600060006000000), (1013690954, 0xa49182608572503084517450462040057571402075621000341100000000000)],
  [],
  [(3875287628, 0x958777557555703060614040303030007077672065206000505110000000000), (2973707852, 0xe2d1c797b1a2b750a2818260614350009581773075625000422110000000000)],
  [(262118989, 0x5b5b1a0809180904070715030707150056565656055105000202100000000000)],
  [(3186765390, 0xa59187708552593872614830755140076767676235121008222100000000000), (3228137038, 0x5959970708969793060614030606140055555555045104000202100000000000)],
  [],
  [(3635886672, 0xb3a0b3a39393535380437333804310007360736073200000700070007000000), (525275728, 0xa59187708552592082614230755140077771776035121001322100000000000), (1324786256, 0x5c5c1b0a08080855595956560553050057571704025102000606100000000000)],
  [(1610023505, 0xc5b1a0709560903080815040404040009581713065206000505110000000000), (2080258641, 0xb4a197738183875378637863414340077561573075615003342110000000000)],
  [(2509928018, 0x958377626552602575734532655340027271776235123000404100000000000), (1132374610, 0x7a4a197827172714776615730766150076767676221222007141100000000000), (2438138450, 0x808170508161702080817051713170006061412060614000303110000000000), (1175360082, 0x9a9a199898989892494915153434340049491773261426004343110000000000)],
  [(453842515, 0x6a6a59280a573954666615230665340027271726065225000101100000000000), (3728013907, 0xb3937060a393734080837030534320006060601055405000633060000000000)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(4267899482, 0x7979790509093605083308010733360014141471020220001440140000000000), (2885896794, 0x3838380807073434373637050606310003320302010120000330030000000000), (680516186, 0x9747161695959592071616163333330096451433954514009342110000000000)],
  [],
  [(3844099676, 0xd7c7b080b190b750a0a17040665060009776672051305000606110000000000)],
  [(2714837597, 0x776077607150505070414040704110006730673061200000600130006000000), (1356084829, 0xc5b1a9999559992494914030755140019581776035103004242100000000000), (1423189597, 0xb4a2a0609092502074507420745250028282806242421000341030000000000)],
  [],
  [(2368337503, 0xa390a3938383535370437333704310006060606063200000600060006000000), (905623135, 0xa39383518181835878787826464330016341631131313001634160000000000), (727866975, 0xb4a197898989893191719173414340078461573084615009442110000000000)],
  [(4022737504, 0xb4a191708562754084615130745140009171816545223000342110000000000)],
  [],
  [(441333346, 0x5959185756562652474714235656140055555555515121004242100000000000)],
  [(3657658979, 0x9747177607552493974717760755240094442372235120009040100000000000)],
  [],
  [(3221921381, 0xc1b19170a19161508153713031231000a181411073613000614120000000000), (378303077, 0x938383607073603060606020404320027352731050523000633060000000000), (402979429, 0x7a5a197658565872777715130756150018181876245224004343110000000000), (2823388773, 0x948272728182626363615153434340007452423251422003342110000000000)],
  [(2989814374, 0x1919197809572614151515731515150076767676745221001010100000000000)],
  [],
  [],
  [],
  [(2415874666, 0x909282809272823050524240505240026262626262226000101100000000000)],
  [(2445737579, 0xc6b1a9799189994494917050665060047666562051305004444110000000000)],
  [],
  [],
  [],
  [],
  [(1124440688, 0x909180737373703080815150404320026262602261326000303110000000000)],
  [(46008945, 0xb1a19060a171914080816030505340006060601051205000606110000000000)],
  [(3594449522, 0xa59190507530701080836050753360024242424245124000202100000000000)],
  [],
  [(1710360180, 0xa390a3938389494373436333734310006350635033200000640060003000000)],
  [],
  [],
  [(3376456311, 0x4949189727962793464614434646140045454545222222004141100000000000), (2988165751, 0xb4a197809572854084615730745340008771776045223000241100000000000), (3944989303, 0x5959188687178783171717860413040056561552565615004343110000000000)],
  [(3105076856, 0xb0b1a790a573856060606050505330007075574065224000101100000000000), (1375314552, 0xb3937340a393734181837341515320016161611161616001313130000000000)],
  [(1405946489, 0x4646460606060606454514030441040045454202024102004545100000000000)],
  [],
  [(1750797947, 0x3b3b1a7939572856363636353434340007765574055223003131100000000000)],
  [],
  [(3785820797, 0xd5c3b360c5b3a940a292922056433000a363831055424000735160000000000)],
  [(2047292030, 0xa58370609583604070707020553310006060601055405000633060000000000)],
  [(554940031, 0x4949494908080404470637033706300005420542010100000540050001000000), (327761535, 0x4b4b1a4739183946373715033414340046461642051305004444110000000000)],
  [(2226431616, 0x4d4d1c399b1a9b94181818183513350047471672474716004242110000000000)],
  [(1373235841, 0x3c3c1b7a08360874393935350836350077777777023102003333100000000000)],
  [(2258749058, 0xa390a3919172424382615153826320005330533051120000500110005000000), (2957639298, 0x4b4b1a4729182946878716832514250046461542241324004343110000000000)],
  [(3020239491, 0x1919197698983793161616166464320015151571151515001111110000000000)],
  [(971063940, 0xe1d1c180a190a041b1b17070615060009181712051305001616110000000000)],
  [],
  [(1202649734, 0x938093837362736092534343725310003320332031020000320100003000000), (2726120070, 0x4a4a197628172825464615232414240027271772261326004242110000000000)],
  [(3041382023, 0x8989188537163782171717853333330086861473861614004343110000000000)],
  [(3944072840, 0x7878787527272723161616751414140026262671262626001212120000000000)],
  [(3040750217, 0x909184627172723474715150404040026262602261326004343110000000000)],
  [(2984687242, 0x6969187765656561666614236565140077771776222222004242100000000000), (1150077578, 0x7757161695659592161616163362330075751472755514004343110000000000)],
  [(970351243, 0x2b991a9918182593370637143712310038351635083520000730160007000000), (1700974219, 0xa5938360a593836676757526565330027362731255425000736070000000000)],
  [],
  [],
  [],
  [(1757443727, 0x4c4c1b0a08470804494945450543050046464646024102004646100000000000), (2068168335, 0x808272607072525063506020404330007350722030321000631060000000000)],
  [],
  [(1945254545, 0xb4a197808272673174615241746150077777777722221001241100000000000)],
  [(3772916370, 0x1a49181867676666361536153462310045441313454410004540130004000000), (3366912658, 0x7d4d1c780b193a75094817170613340078481772764615000342110000000000)],
  [],
  [(3925475988, 0x948177607555672074514530745140076767676035122001341100000000000)],
  [],
  [(3283920534, 0x2a1a393918182424371537153612310026541533265420002620150006000000)],
  [],
  [],
  [(3461304985, 0x7979797918180505370437043712310006731473063300000600140006000000), (2685378201, 0xa59090958585656170515031705110006440644045200000640150004000000)],
  [],
  [],
  [(227965596, 0x2a992a9908082693072407040724260025252525020220000120010000000000), (2838977180, 0x7a7a59080a573954060655030606340076767575055205000101100000000000), (1154157212, 0x3939587709562856353535353534350036365473055224003131100000000000)],
  [],
  [(726880926, 0xa69383539393835686837626565320007360731043304000736070000000000)],
  [(2280826527, 0xb2a28260a0a2804292928050726220007070721065425000523050000000000)],
  [(460544672, 0xb5938170a593816272727222625330016161611155424001515150000000000)],
  [(435122849, 0x786078655550382078607865555300004040453045100000400040004000000), (3844236961, 0x9999189527162792484817242615260026261414232323004343110000000000)],
  [(4190059170, 0xb5a380609553802070733820755330008081706045104000303100000000000)],
  [(3272891043, 0xa990a9968682593373637643762310006350635063520000630060006000000)],
  [],
  [],
  [(3262872230, 0x837272656562525163516120404330017331722525221001631160000000000)],
  [(2736896679, 0x6959190809640964686817060561050003031201025102000303100000000000)],
  [],
  [],
  [(2743834282, 0x808171706060606074307020101010016451503040410001640150000000000)],
  [(369608363, 0xa39090938384444373536033735310006350635043200000640060004000000), (3940693675, 0x5949380708570803060632020606320055455545045104000241100000000000)],
  [],
  [],
  [(1393505966, 0x2828282827272323181487833612310028352573270420004740150006000000), (1120298670, 0xc4b1a7939393993394517453333330079181473461614000442110000000000)],
  [],
  [(844471984, 0xe4d1c1a0b2928260a3817150634330009471614052322000442110000000000)],
  [],
  [],
  [],
  [],
  [],
  [(2860315318, 0x8a891a8929191313398235820822310028342734163220004740150006000000)],
  [],
  [(1742581432, 0x857085756565555151415531514110007160716035200001510150003000000), (1114162872, 0xa39393528282834183736253636320008373531242424001433140000000000)],
  [],
  [(4014822074, 0xc4b1a99292929920a4514230745140029481776222222001341100000000000), (2283977402, 0xc6b1a9729182994494917450665060027661562241324004444110000000000)],
  [(3254180539, 0xa59187609551812787814820755140017171776235123001313100000000000)],
  [],
  [(2173849277, 0xc1b1a8789181914094817838615160008161512051313000442110000000000)],
  [(916070078, 0x1867186767673434464346433661310016351362163510001640130006000000), (2272573118, 0x857085756565656350535533505310014141414045200001410140004000000)],
  [],
  [(1660297920, 0x7878780408081504070707010606150013131371020210001310130000000000), (3866145472, 0xb0b1a390a573856363536350453320055551433555114000101100000000000)],
  [(2791703233, 0xc1b1a080a580a14090917030615060009171612045204000505110000000000)],
  [],
  [],
  [(2545663684, 0xb0b99080a379993060634020606340056565656055105000101100000000000), (276056772, 0xc4b1a8709182714092817830615060008461542051321000442110000000000)],
  [(4148826821, 0x1a1a282699992894878787821515230016162511161625001414140000000000)],
  [(3823459014, 0x2a191a1918181515172415131724110026742674161220002620150006000000), (3970025158, 0xe4d1c7a2b1b2b766b496565076435000a491873242424000542110000000000)],
  [(720666311, 0x7747161695959592161616163313330075451472754514007342110000000000)],
  [(3754897096, 0x1919197628283776252525842525330085858572242424001111110000000000)],
  [(1657943753, 0xb4a197827272793874514830745140076767676222222008241100000000000)],
  [],
  [(3470466763, 0xb2a1a690a682726666665656662330025241463252421000120100000000000)],
  [],
  [(1568312013, 0x8686868686552482868686868655240023232323235120008020100000000000)],
  [(1274596046, 0xc0c0c070b189a94090916030564050006060601061206000505110000000000)],
  [(3057199823, 0xa49187737373793371637163333330077451473074514000442110000000000)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(3892232919, 0x4848172627551713454514224545140026262626235123004141100000000000)],
  [(3194994392, 0x857160506150602575716530615060006541313035103000404100000000000), (948631256, 0x1b1b1b770a593876161616551515330016161672255425001111110000000000)],
  [(2948720345, 0xa39197608573776073507343635330008375572045304000331110000000000), (2886850265, 0xc1b1a8729182915494918840716070027161512241324004444110000000000), (573742809, 0x4e4e1d3a3c1b3c35191919193614360048481733484817004242110000000000)],
  [(803565274, 0x909090968680303370437043762310006350673063500000600060006000000), (2370266, 0xa59787808560873070715040756150077777777035103000202100000000000), (674088666, 0x6a6a39280a373934666635236666350027272727263226000101100000000000)],
  [(3752072923, 0xc3b38365a5a3825393936840736320087873531155424001433140000000000)],
  [(786940636, 0xb0b1a0708080803090955550404040006060602065306000505110000000000)],
  [],
  [(390927070, 0x2929181817172323092414121724110046152615061120004640140006000000)],
  [(1333715679, 0x2929090908082222290403020804010027052705060120002720030006000000), (898652895, 0x7b7b1b770a181976161615731612150075757571040413000512110000000000)],
  [(3945982688, 0xd3c3b370b5a39542a2828220635330009373731065524000645060000000000), (2359654112, 0xd1c1b150b161a134a4a1815341434004a191412071614004343110000000000), (3561601760, 0xc4b1a98991928930a4817249615360009471673052322000442110000000000)],
  [],
  [],
  [],
  [],
  [(1690018533, 0x5c5c1b583a193a94171717173413340056561552565615004343110000000000)],
  [(2753770214, 0x4c4c1b0a08470805494946460664060046464504024102004343100000000000)],
  [(183791335, 0xb191805091618020a1918050613060007071501071615000404110000000000)],
  [(544259816, 0xa39373538383735484836433636320006450631043304000645060000000000)],
  [(2860488425, 0x4d4d1c7b094809454a4a46463443340047471774024102004545100000000000), (3959602921, 0xf7e1d760c177b730c6b1976346334000c7a1572081715004444110000000000)],
  [],
  [],
  [],
  [],
  [(514670318, 0x808560607555652050513020505130006060606045104000101100000000000)],
  [(1897713391, 0x928272557572753161616251414140056562321565623001212120000000000)],
  [],
  [(1093497585, 0x6969982809579893656554236565340026262626255225000101100000000000), (3592422129, 0x7c4c1b789a193a94181817170513340077471672764615000342110000000000)],
  [],
  [],
  [],
  [(3962952437, 0x6818171566163692656565156262320016161412161614001313110000000000), (325530357, 0x4c4c1b483a193a45171717173413340046461542464615004343110000000000)],
  [],
  [(1772491511, 0xa49274428282322062506420625230047472744464621001241120000000000)],
  [],
  [],
  [(758635258, 0x4949189727272792464614234646140045454545222222004141100000000000)],
  [(3910321915, 0x978181606060602070716030404120017751771061306000505110000000000), (2273817339, 0x9818171507163592961696159313320096961412961614009313110000000000)],
  [(2976461564, 0xd1c1b882a192a158a8a18840716070028171612241324001515110000000000)],
  [],
  [],
  [(1158572799, 0x5a5a390809580904070734030707340056565656055105000202100000000000), (4073036543, 0xc4b29090a692903694517450462040009482202075622000341100000000000), (182495999, 0xe4d1c797b1a2b950a4817847615260009481773761425000542110000000000)],
  [],
  [],
  [(333764354, 0xd3c3a373b3b3a34092809220635330009373831063524000736070000000000)],
  [(3183939331, 0xa590a3958589494376456333764310006350635065200000600060006000000)],
  [],
  [],
  [],
  [(322327303, 0xa38393707073534070786850303320028342831073425002633160000000000)],
  [],
  [(1679673097, 0xb4a197728182876374615153434340007461573242424003342110000000000)],
  [],
  [(2655100683, 0xb0b19080a571954060634030606340007070707055205000101100000000000)],
  [(2589555468, 0x2828171716161212082413131624100026152615061120002620130006000000), (3229206284, 0x4b4b1a393a191a13484817863412340045451432454514004141100000000000), (3000776460, 0x948272657572553164516453424340056562322565621001241120000000000), (703073036, 0xa49181827272726084615153434340007461414232323000442110000000000)],
  [(3048233741, 0xd7c1b089a199a948a8a17840615060009771672051305000505110000000000)],
  [],
  [],
  [],
  [(1772883729, 0x7a5a797908660874070735050766350076767676035103000202100000000000), (2625714961, 0xa39979538389795060606020404320007350731053305000635060000000000)],
  [(1253995282, 0xf4e1d7a7c1b2c760b491674071416000a491873751525000542110000000000)],
  [],
  [],
  [(3627820821, 0xa49987809572893074514830745140096769676045223000241100000000000)],
  [(158091030, 0x857085756565555050405530504010007060706565220000500050005000000), (2413543190, 0x707260407552601050533330505330026262604265226000202100000000000)],
  [],
  [],
  [],
  [],
  [(2187781915, 0xc4b1a98991999941a181a187514350009471673094716000542110000000000)],
  [(3601544988, 0x6666251566662515646464536464240056562321565623001212120000000000)],
  [(2424710941, 0x4949190708160816050505020563050044441404031103004242100000000000)],
  [],
  [(4125081375, 0xa49187727262524364534733645340076767676232221003241100000000000), (3469191967, 0x4d4d1c4b2a192a15484816444848160047474747231223004141100000000000)],
  [(1579198240, 0x808080508080805070716030404120008150801061306000715160000000000)],
  [(2764417825, 0x1b1b1b770a593876173617841665330086868672755425001111110000000000)],
  [],
  [(3721733923, 0xa68271509682715372627213563350016161611040422001616160000000000), (3190418211, 0x4c4c1b282a192a25474766152664260047475623255425004242110000000000)],
  [(649916196, 0x4a4a198628172825272717832614260046461572241324004242110000000000)],
  [(2211730213, 0x5a5a390809650904070734030765340006060606055105000202100000000000)],
  [(2168567590, 0x968370668653702070734030765340008081706055105000404100000000000), (2350679846, 0x5858178656565652474717863414340047471573565615004343110000000000), (2109725478, 0xd1c1b170a18191309091783051405000a181612061406000505110000000000), (1579143974, 0xd7c1b482a192a948a8a17840615060028771672241324004545110000000000)],
  [(704455463, 0x3737060605050202373506030505310006340634010100000630060001000000), (124337959, 0xb4a380809573893074533030745330096963606045204000241100000000000)],
  [],
  [(3474040617, 0xb1a191738181515081408143212320009171311565613001614130000000000), (1872567081, 0x4a4a194628172846474715232513150047471642241424004343110000000000)],
  [(1897684778, 0xa390a3919179494380615153806320004330433041100000400110004000000), (55616298, 0x1c1c1c780b5a2976171717831655240017261772755423001111110000000000), (1751701290, 0x5d5d1c099b1a9b94181818180513050057571652575716000303110000000000)],
  [(1682784043, 0x5959380708570803060633820606330055555555045104000202100000000000)],
  [(1447502636, 0x5959188727562704868634838656340055555555235123000202100000000000), (1283424044, 0xd5c3b370c5b3a360a292922062533000a373831065424000735160000000000)],
  [(4054378285, 0x2727172506252525464614030442040046461321022121004646100000000000)],
  [],
  [(1922230063, 0x1919190408081604071507010715160013131313020210001310130000000000)],
  [],
  [(1625273137, 0x4c4c1b282a192a25474766842664260047475623255425004242110000000000)],
  [],
  [],
  [],
  [],
  [(81661750, 0x7c4c1b770a182976784816838613150078481772751424000342110000000000)],
  [],
  [(486182712, 0x837083717152515362416243624320006330633061120000600110006000000), (1140212536, 0x1919197798982893151515150404330026352672265426001111110000000000)],
  [],
  [(2825643834, 0x808270508162702373717053513350006062422060624000303110000000000), (2769581882, 0xd1c1b170918090389891784061406000a181612061506000505110000000000)],
  [],
  [],
  [(4258476861, 0x5a2a282659592854171717261515150056562321565623001212120000000000)],
  [(4141300542, 0xc1b1a1749181913898917843514350039181612061506004545110000000000), (427304766, 0x4d4d1c292b1a2b25484817242615260048481723261426004242110000000000)],
  [(3125904191, 0xe5d1c179b569b930c1b1513085615000c5a1917245224004444110000000000)],
  [],
  [],
  [],
  [],
  [(1036769092, 0x5b5b5a5a09570954080835050857350056565656035103000202100000000000), (598499140, 0xd4c1b8a0b582956078686840653240057475555055223000241100000000000), (1618953028, 0xa49181827272794174514140745140096169616232323000542110000000000)],
  [],
  [(3485413190, 0x5959585827562753474734340756340055555555225122004242100000000000), (3985713990, 0xc0c1a090b181a14070715030707150008080808061206000101100000000000), (256844614, 0x808080507160703080808050412040008081501071615000606110000000000)],
  [],
  [],
  [],
  [(1193722698, 0x4a4a194638173846474716433413340047471542051405004444110000000000)],
  [(1687666507, 0x808270507160702474516040713160006062422050523000342110000000000)],
  [],
  [],
  [],
  [(456639311, 0x1b1b1b787a5a3974171717550505330016161672165416001111110000000000)],
  [(3664694096, 0x2929292918182222080415820804010047132713061120004740150006000000)],
  [(4016993105, 0xc5b1a9799189993494917040615060047561513045204004343110000000000)],
  [(915427154, 0x1919198658582755171717835656240015151552545423001111110000000000)],
  [(3044706131, 0x1717267556562552151515150423040056562271565621001111110000000000), (571985747, 0x928272507160703464646250412040017172321071623004242110000000000)],
  [],
  [],
  [],
  [],
  [],
  [(321767257, 0x909280607560703080808060452040058582502075625000505110000000000)],
  [(1307969370, 0xc7b1a8799189994494917840615060047767572051305004444110000000000)],
  [],
  [(2348643164, 0x948280707072525064306020101010047462603040420000640060000000000)],
  [],
  [(238141278, 0xc5b1a97991828930a2917249615360008561513045222000523110000000000)],
  [],
  [],
  [(3289568097, 0x1919190608081706071407020303030015151501040410001510150000000000)],
  [],
  [],
  [],
  [(1010939749, 0x1a1a271799992794181825151515220016162411161624001313130000000000)],
  [],
  [],
  [],
  [(1057137513, 0x1b1b1a880a572956262626822563250015151414045123000241100000000000)],
  [(3557436266, 0x2828282817172222676415640764110066136613661120006640150006000000)],
  [],
  [],
  [],
  [],
  [],
  [(3374452592, 0x606060406060604050514020303110006150601061206000505140000000000)],
  [(1945458545, 0x2909298756562382080708865555310025342533255120000400040004000000), (2736250737, 0x2828179596169694262626252616260024241313222222002424110000000000)],
  [(1991312242, 0x909388368683683080817826262310007342621253425000733160000000000), (3700408178, 0x5929375558583715868686822626330007353431545424001313130000000000), (1833290610, 0xe1d1c199a1a9a931b1b1816071415000b171612041304001515110000000000)],
  [],
  [],
  [(2482466677, 0x1b1b1b770a692876171717731664240017261772755523001111110000000000), (1411182453, 0xa49187797979793188618863414340077561573075615009442110000000000)],
  [(2014921590, 0x7878187577167773383818753412340078781571071615004242110000000000)],
  [(1624953719, 0xb5a190709560902080815030856150018181807055105000404100000000000)],
  [(76111736, 0x2919888817172414361536833612310026341534263420002630150006000000)],
  [],
  [],
  [(3491867515, 0x2a2a2a0709092525082408020303030006060601040420000620060000000000), (3767087995, 0xa790a7609170976080816030514050007071571041204000707110000000000)],
  [(2212001660, 0x1c3b1c381a1a39930b292822073433000b383731072524001616160000000000)],
  [(1403533181, 0x1b1b1b770a393877373637141736330016161672053405001111110000000000), (1456928637, 0x9858171796569692474715139656150018181717045204004343110000000000)],
  [],
  [(3426828159, 0x3939383807360733393934340736340035353535023102004444100000000000)],
  [(1092863872, 0xb3a383639393836060606020404320007350731053305000635060000000000)],
  [(2348418945, 0x7c4c1b7a0b182915086716740867160077777777051223007141100000000000), (2453121921, 0xb1a1916091709021a1a19160513050008081571081715000404110000000000), (3745724289, 0xb4a29460817084349491946042304001a1a2542081725004545110000000000)],
  [(3569280898, 0x978187537163712181818753413340047471571071615004444110000000000)],
  [],
  [(396280708, 0xb3a39350a393834193837353636320008373631155415001433140000000000)],
  [(3239954309, 0x1c1c1c780b6a3976173617731664330017171772752524001111110000000000), (364130181, 0xc4b1a8709182814094817838615360008461572051322000442110000000000), (2426558341, 0xc4b1a7839193975371737173414340077461573774615003342110000000000)],
  [],
  [],
  [(1389867912, 0x2a0a797968680505370437043762310026552673265520000600060006000000), (1213177736, 0x6b4b1a790a572856666665650664250066465574055223006141100000000000), (390240136, 0x5a5a195738183893161616163313330055551452555514004343110000000000)],
  [],
  [(696343434, 0x4a4a190708370803060634020606340045454545045104004141100000000000)],
  [(1675836299, 0x4c4c1b292a1a2a24474716252525250008081723261426004242110000000000)],
  [],
  [(3018742669, 0xa59187727552513161614821655140077771776235121001212100000000000)],
  [(3116978062, 0x1b1b1b770a393876363536131635320015151571043304001111110000000000)],
  [],
  [],
  [],
  [(1039437714, 0xa390a3919173535386616163866320004330433041100000400110004000000)],
  [],
  [(3609806740, 0xc5b1a09095809035a5a1754061506000a561513045204000505110000000000)],
  [(4267558805, 0x5858575706650665484856563564350054545353025102004444100000000000)],
  [],
  [(85946263, 0x1717161605140511868615820514050016161616021102001313100000000000), (2579023767, 0x8b2b28860a592885171717841616250007262321155423001212120000000000), (3107923863, 0x7d4d1c780b192a76884817838614250077771672751324000342110000000000)],
  [(4247273368, 0x808979708969793060634340606340005050505053205000101100000000000), (3440399256, 0x1818261657572553151515153424340056562212565621001111110000000000)],
  [],
  [(2429866906, 0x808277507072525064506020404330006340671030321000641060000000000)],
  [(2959360923, 0xa58271709582714082627213535350036363631065322001616160000000000)],
  [],
  [(4083585949, 0xc4b1a7928282873174615241746150077777777222222001241100000000000)],
  [],
  [],
  [(3951535008, 0x5858178607550703070714820755140006060606045104000202100000000000)],
  [(2246133665, 0xa49187708262593874514830745140076767676232221008241100000000000)],
  [],
  [],
  [],
  [(625649573, 0x6868680807640764676716050661060003036202010101000303100000000000)],
  [],
  [],
  [(2367199144, 0xd2c1b780a190a75382738263514350019191673081725003322110000000000)],
  [(553109417, 0x2a1a999929199292391338133612310028341573273420004740150006000000)],
  [],
  [],
  [(474121132, 0x2a1a797918181515372437243612310026541573265420002620150006000000)],
  [],
  [(3625224110, 0x8989858508572581262685850422040057572303075621004242100000000000), (3752756142, 0xa49787809372873064534340645340076767676043223000241100000000000)],
  [],
  [],
  [],
  [(2948192178, 0xc7b1a8729182994494917840615060027761572241324004444110000000000)],
  [],
  [(636415924, 0xb0b1a090a573856060606850505330007072504065225000101100000000000)],
  [],
  [],
  [],
  [(4191846328, 0xc3b39350a0a38353a3937353636320008373631040404000533050000000000)],
  [(137045945, 0x909280508160802373717053532350006062471060624000303110000000000), (4154098617, 0x1a1a381619193814272727221515330016161611151524001616160000000000), (1793635257, 0xa29252308562523141414231212120017172521075625001414140000000000)],
  [],
  [],
  [],
  [(2884023229, 0x1717261656562552151515150423040017172212565621001111110000000000)],
  [],
  [(2790670271, 0xa49292608082525074507030404040006060602050521000641060000000000)],
  [],
  [(3164048321, 0x1919192728282823151515152424240026262622262626001111110000000000)],
  [],
  [(78120899, 0x909370598983693070707020404310006060601053405000633060000000000)],
  [(1391046596, 0x857172407530701050505220513050026262624265126000202100000000000), (2976307140, 0x7979187677177773787818760413040019191572771715004343110000000000)],
  [(3169548229, 0x6b4b2b7a2b1827764b6415640964150065452573251120004540110002000000), (497740741, 0x1919278408872784088625841515220016162411161624001313130000000000), (2181787589, 0xc4b1a460817084409091503040404000a481742051305004646110000000000)],
  [],
  [(3595790279, 0xd4c1b162a452a440b1a1413074514002a491816234223004444110000000000)],
  [(3104530376, 0xc5b38070a563802080834030856340009091807055105000404100000000000)],
  [(940417993, 0x6959787807650765060606060564050075757474035103000202100000000000), (2756800457, 0xe5d1c179b569b934b1b1513085615004b5a1917045204004343110000000000)],
  [],
  [],
  [(2865626060, 0xa29197809572624162534731625340076767676745221000120100000000000)],
  [(2440866765, 0x808261607072616252425212523250014141411030322001414140000000000)],
  [(293287886, 0x978177526162675474715432414240046461371221222004646110000000000)],
  [(3193099215, 0xc1b1a1959571856081716156563140007161514545213000312110000000000)],
  [],
  [],
  [],
  [],
  [(865475540, 0x4949584827562753464614434646140045454545225122004141100000000000)],
  [],
  [],
  [(97540055, 0x1a1a393709583715085608521616330017173511075425001414140000000000)],
  [],
  [(2596096985, 0xb7a197797979794484816163535350008761572231323004444110000000000)],
  [(1503040474, 0x3838383807073434373637050736310003320332010100000330030001000000), (2996104154, 0xb4a191928282825171714144616140026452645232323000442110000000000)],
  [],
  [(823324636, 0x2988198817178484292314821723110026152615061120002620140006000000), (182625244, 0x808373766666666353535353562310004040433040400000400040004000000), (3762874332, 0xc1b1a8728182815191917842616260027161512231323001414110000000000), (3129355228, 0x4c4c1b792a1a2a74484815153434340048481773261426004242110000000000)],
  [(3694649309, 0xc1b1a17391839131a1a1a173514350049491612091816004545110000000000)],
  [],
  [(819026911, 0xa59180607550702070714030755140046464606045104004343100000000000)],
  [],
  [],
  [(19653602, 0x857870705530551868686860553050024242424225122000202100000000000)],
  [(1125357539, 0x978097508160875474715820413040046461471031203004646110000000000)],
  [],
  [],
  [],
  [(3768863719, 0x2847270608472503054205010542050006060606040420000140010000000000), (121842663, 0x2828171727271712282815232727150026262626212121001414100000000000)],
  [],
  [(3948112873, 0xb0b1a790a573856262626250564330066665574065224000101100000000000), (3361053673, 0xa0a192728182823464615152424240026262622261326004242110000000000)],
  [],
  [(1291518955, 0x938093857573434666336336663310026352635265220000600060006000000)],
  [(813094892, 0x808080408081793070736020303310007350701053305009614160000000000)],
  [(2621429741, 0x897089717162493960515059614110026942614261220000600130006000000), (944584685, 0x957371608573716565654515555320005340531035203000534140000000000)],
  [(1235333102, 0x4a4a192829171914464615234646150027272727241224004141100000000000)],
  [(2624652271, 0xa59187707552573362634243655340076767676035121003222100000000000), (357908463, 0xb7a697608170803080816040663060009777572050505000404110000000000)],
  [(538951664, 0xd3c3b370b6a49942a2829220664330009373831062524000745160000000000)],
  [(2106028017, 0x1919187609151811787814520715140017171776035103001212100000000000)],
  [],
  [],
  [],
  [(2220123125, 0x1b1b1b770a593876173617831625330017171772755424001111110000000000)],
  [(904141814, 0xb1a191609173613091718156363320068381512071614000413110000000000)],
  [],
  [(3456757752, 0x938093837162525092634343706310003320332031020000320100003000000)],
  [(762421241, 0x3939587738562856353535353434340036365473755224003131100000000000)],
  [(514169850, 0x5858978727562793868614838656140055555555235123000202100000000000)],
  [],
  [(1786902524, 0x7b7b1a750a787871494933030766330049491775045204004242100000000000), (81490940, 0xc5b1a890a550a13090914820755140019581776235123004242100000000000), (1283173372, 0x5858171756565652181817173414340057571573565615004343110000000000)],
  [(1157689341, 0xc1b1a8729182914898917830615060027161512235223001414110000000000)],
  [(1335888894, 0x2929292698989893171717261414140025252521252525001212120000000000)],
  []
]

def lookup (ls : List Letter) : ℕ :=
  let h := key ls
  let bucket := buckets[h % 1024]!
  ((bucket.find? (fun pair => pair.1 == h)).map Prod.snd).getD 0

def certified (ls : List Letter) : Bool := verifies ls (lookup ls)

theorem certified_wins (ls : List Letter) (h : certified ls = true) :
    (game ls 16).testBit 31 = true := verifies_wins h

end FiveState.Replay.Strategy


/- Extract the surviving letter codes by skipping empty intervals of the bitset. -/

namespace FiveState.Replay.BitParallel

def readBits {α : Type*} (emit : Nat → Option α) : Nat → Nat → Nat → List α
  | 0, offset, code => if code.testBit 0 then (emit offset).toList else []
  | depth+1, offset, code =>
    if code == 0 then [] else
      let half := 2^depth
      readBits emit depth offset (code % (2^half)) ++
        readBits emit depth (offset+half) (code >>> half)

theorem readBits_spec {α : Type*} (emit : Nat → Option α) (k offset code : Nat) :
    readBits emit k offset code = (List.range (2^k)).filterMap
      (fun i => if code.testBit i then emit (offset+i) else none) := by
  induction k generalizing offset code with
  | zero =>
    simp only [readBits, pow_zero, show List.range 1 = [0] by decide, List.filterMap_cons, Nat.add_zero,
      List.filterMap_nil]
    cases code.testBit 0 <;> cases e : emit offset <;> rfl
  | succ k ih =>
    by_cases hz : code = 0
    · simp [readBits, hz]
    · rw [readBits, if_neg (by simpa using hz)]
      dsimp only
      rw [ih, ih, pow_succ, Nat.mul_two, List.range_add,
        List.filterMap_append, List.filterMap_map]
      apply congrArg₂ List.append
      · apply List.filterMap_congr
        intro i hi
        simp [Nat.testBit_mod_two_pow, List.mem_range.mp hi]
      · apply List.filterMap_congr
        intro i _
        simp [Function.comp_def, Nat.testBit_shiftRight, Nat.add_assoc]

def sparseLetters (codes : Nat) (w : Array Nat) : List Letter :=
  readBits (fun m => if m < 3125 then some ⟨m, letterFlags w m⟩ else none) 12 0 codes

set_option maxRecDepth 8000 in
theorem sparseLetters_eq (codes : Nat) (w : Array Nat) : sparseLetters codes w = toLetters codes w := by
  rw [sparseLetters, readBits_spec, show (2:Nat)^12 = 3125 + 971 by decide, List.range_add,
      List.filterMap_append, List.filterMap_map]
  have noExtra : (List.range 971).filterMap (fun i => if codes.testBit (3125+i) then
      (if 3125+i < 3125 then some (Letter.mk (3125+i) (letterFlags w (3125+i))) else none)
      else none) = [] := by simp
  simp only [Nat.zero_add, Function.comp_def, noExtra, List.append_nil]
  apply List.filterMap_congr
  intro m hm
  simp [List.mem_range.mp hm, letterFlags]

def sparseCheck (codes : Nat) (w : Array Nat) := Strategy.certified (sparseLetters codes w)

theorem sparseCheck_sound (codes : Nat) (w : Array Nat) :
    sparseCheck codes w = true → (game (toLetters codes w) 16).testBit 31 = true := by
  rw [sparseCheck, sparseLetters_eq]
  exact Strategy.certified_wins _

end FiveState.Replay.BitParallel


namespace FiveState.Replay.BitParallel.Shard

structure Position where
  fuel : Nat
  seen : Nat
  frontier : Nat
  codes : Nat
  witnesses : Array Nat
  group : List Nat

def root : Position := ⟨10,0,1024,2^3125-1, Array.replicate 10 0,renamings⟩

def after (p : Position) (hit : Array Nat) (layer : Nat) : Position :=
  let remaining := 1023 ^^^ p.seen
  let denied := hitsOutside hit (remaining &&& (1023 ^^^ layer))
  ⟨p.fuel-1, p.seen ||| layer, layer, p.codes ^^^ (p.codes &&& denied),
    nextWitness p.witnesses hit p.seen, stabilizer p.group layer⟩

def atPath (t : Array (Array Nat)) : List Nat → Position
  | [] => root
  | layer :: parent =>
    let p := atPath t parent
    after p (selectColumns t p.frontier) layer

def layers (t : Array (Array Nat)) (minimum : Nat) (p : Position) : List Nat :=
  let hit := selectColumns t p.frontier
  let rem := 1023 ^^^ p.seen
  (submasks rem).filter fun l =>
    if l == 0 || pairCount (rem ^^^ l) + (10 - (p.fuel - 1)) < minimum ||
        !acceptable p.group l then false
    else
      let q := after p hit l
      support q.codes q.seen q.witnesses

def subproblem (t : Array (Array Nat)) (term : Nat → Array Nat → Bool)
    (minimum : Nat) (p : Position) : Bool :=
  visitBits t term minimum p.fuel p.seen p.frontier p.codes p.witnesses p.group

def job (t : Array (Array Nat)) (term : Nat → Array Nat → Bool) (minimum : Nat)
    (path : List Nat) : Bool := subproblem t term minimum (atPath t path)

/-- Only inspect the immediate children. A separate declaration may verify each descendant. -/
def verifyChildren (t : Array (Array Nat)) (minimum : Nat) (path expected : List Nat) : Bool :=
  let p := atPath t path
  p.fuel != 0 && p.seen != 1023 && layers t minimum p == expected

theorem combineJobs (t : Array (Array Nat)) (term : Nat → Array Nat → Bool)
    (minimum : Nat) (path expected : List Nat) (ver : verifyChildren t minimum path expected = true)
    (children : ∀ l ∈ expected, job t term minimum (l :: path) = true) :
    job t term minimum path = true := by
  let p := atPath t path
  change (p.fuel != 0 && p.seen != 1023 && layers t minimum p == expected) = true at ver
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ver
  obtain ⟨⟨hf, hs⟩, he⟩ := ver
  change subproblem t term minimum p = true
  unfold subproblem
  cases hd : p.fuel with
  | zero => exact (hf hd).elim
  | succ k =>
    simp only [visitBits, beq_iff_eq, hs, if_false]
    apply List.all_eq_true.mpr
    intro l hl
    split
    · rfl
    · rename_i guard
      change ((!support (after p (selectColumns t p.frontier) l).codes
          (after p (selectColumns t p.frontier) l).seen
          (after p (selectColumns t p.frontier) l).witnesses) ||
        visitBits t term minimum k _ _ _ _ _) = true
      by_cases hsup : support (after p (selectColumns t p.frontier) l).codes
          (after p (selectColumns t p.frontier) l).seen
          (after p (selectColumns t p.frontier) l).witnesses = true
      · have el : l ∈ expected := by
          rw [← he]
          apply List.mem_filter.mpr
          refine ⟨hl, ?_⟩
          simpa only [hd, Nat.succ_sub_one, guard, Bool.false_eq_true, if_false] using hsup
        have hc := children l el
        change subproblem t term minimum (after p (selectColumns t p.frontier) l) = true at hc
        unfold subproblem at hc
        simp only [after, hd, Nat.succ_sub_one] at hc
        simpa only [hsup, Bool.not_true, Bool.false_or] using hc
      · simp [hsup]

def grouped (t : Array (Array Nat)) (term : Nat → Array Nat → Bool) (minimum : Nat)
    (path children : List Nat) : Bool :=
  children.all fun l => job t term minimum (l :: path)

theorem grouped_append {t term minimum path a b}
    (ha : grouped t term minimum path a = true)
    (hb : grouped t term minimum path b = true) :
    grouped t term minimum path (a ++ b) = true := by
  simpa only [grouped, List.all_append, Bool.and_eq_true] using And.intro ha hb

theorem grouped_one {t term minimum path l}
    (h : job t term minimum (l :: path) = true) :
    grouped t term minimum path [l] = true := by simpa [grouped] using h

theorem assemble {t term minimum path children}
    (h : verifyChildren t minimum path children = true)
    (g : grouped t term minimum path children = true) : job t term minimum path = true :=
  combineJobs t term minimum path children h (List.all_eq_true.mp g)

end FiveState.Replay.BitParallel.Shard


/- Kernel replay of the five-state pair-profile game, partitioned by initial distance layers. -/

namespace FiveState.Replay.BitParallel.Certificate

abbrev node := Shard.job fastColumns sparseCheck 7
abbrev group := Shard.grouped fastColumns sparseCheck 7
abbrev branches := Shard.verifyChildren fastColumns 7

theorem mergeGroups (p a b : List Nat) (x : group p a = true) (y : group p b = true) :
    group p (a ++ b) = true :=
  Shard.grouped_append (t := fastColumns) (term := sparseCheck) (minimum := 7)
    (path := p) (a := a) (b := b) x y

theorem singleGroup (p : List Nat) (l : Nat) (x : node (l :: p) = true) :
    group p [l] = true :=
  Shard.grouped_one (t := fastColumns) (term := sparseCheck) (minimum := 7)
    (path := p) (l := l) x

theorem finishNode (p children : List Nat) (x : branches p children = true)
    (y : group p children = true) : node p = true :=
  Shard.assemble (t := fastColumns) (term := sparseCheck) (minimum := 7)
    (path := p) (children := children) x y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_16_128_0 : group [128,16,2,1] [32,36,64,72,96,100,104,108,288,292,320,328,352,356,360,544,548,576] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_16_128_1 : group [128,16,2,1] [584,608,612,616,800,804,832,840,864] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_2_16_128 : branches [128,16,2,1] [32,36,64,72,96,100,104,108,288,292,320,328,352,356,360,544,548,576,584,608,612,616,800,804,832,840,864] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_2_16_128 : node [128,16,2,1] = true :=
  finishNode [128,16,2,1] [32,36,64,72,96,100,104,108,288,292,320,328,352,356,360,544,548,576,584,608,612,616,800,804,832,840,864] branches_1_2_16_128 (mergeGroups [128,16,2,1] [32,36,64,72,96,100,104,108,288,292,320,328,352,356,360,544,548,576] [584,608,612,616,800,804,832,840,864] g_1_2_16_128_0 g_1_2_16_128_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_16_0 : group [16,2,1] [36,108] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_16_2 : group [16,2,1] [164,200,384,420,512,548,640,676,712,896] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_2_16 : branches [16,2,1] [36,108,128,164,200,384,420,512,548,640,676,712,896] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_2_16 : node [16,2,1] = true :=
  finishNode [16,2,1] [36,108,128,164,200,384,420,512,548,640,676,712,896] branches_1_2_16 (mergeGroups [16,2,1] [36,108] [128,164,200,384,420,512,548,640,676,712,896] g_1_2_16_0 (mergeGroups [16,2,1] [128] [164,200,384,420,512,548,640,676,712,896] (singleGroup [16,2,1] 128 proof_1_2_16_128) g_1_2_16_2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_32_0 : group [32,2,1] [128,132,136,140,144,148,152,156,192,196,200,204,208,212,216,256,260,264,268,272,276,280,284,320] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_32_1 : group [32,2,1] [324,328,332,336,340,344,384,388,392,396,400,404,408,448,452,456,464,640,644,648,652,656,660,664,704,708,712,720,768,772,776,780,784,788,792,832,836,840,848,896,900,904,912,960] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_2_32 : branches [32,2,1] [128,132,136,140,144,148,152,156,192,196,200,204,208,212,216,256,260,264,268,272,276,280,284,320,324,328,332,336,340,344,384,388,392,396,400,404,408,448,452,456,464,640,644,648,652,656,660,664,704,708,712,720,768,772,776,780,784,788,792,832,836,840,848,896,900,904,912,960] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_2_32 : node [32,2,1] = true :=
  finishNode [32,2,1] [128,132,136,140,144,148,152,156,192,196,200,204,208,212,216,256,260,264,268,272,276,280,284,320,324,328,332,336,340,344,384,388,392,396,400,404,408,448,452,456,464,640,644,648,652,656,660,664,704,708,712,720,768,772,776,780,784,788,792,832,836,840,848,896,900,904,912,960] branches_1_2_32 (mergeGroups [32,2,1] [128,132,136,140,144,148,152,156,192,196,200,204,208,212,216,256,260,264,268,272,276,280,284,320] [324,328,332,336,340,344,384,388,392,396,400,404,408,448,452,456,464,640,644,648,652,656,660,664,704,708,712,720,768,772,776,780,784,788,792,832,836,840,848,896,900,904,912,960] g_1_2_32_0 g_1_2_32_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_128_0 : group [128,2,1] [32,36,48,52] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_128_1 : group [128,2,1] [80,88,96,100,104,108,112,116,120,288,292,304,308,320,328,336,344,352,356] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_128_2 : group [128,2,1] [360,368,512,528,544,548,560,564,576] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_128_3 : group [128,2,1] [584,592,600,608,612,616,624,768,784,800,804,816,832,840,848,864] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_2_128 : branches [128,2,1] [32,36,48,52,80,88,96,100,104,108,112,116,120,288,292,304,308,320,328,336,344,352,356,360,368,512,528,544,548,560,564,576,584,592,600,608,612,616,624,768,784,800,804,816,832,840,848,864] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_2_128 : node [128,2,1] = true :=
  finishNode [128,2,1] [32,36,48,52,80,88,96,100,104,108,112,116,120,288,292,304,308,320,328,336,344,352,356,360,368,512,528,544,548,560,564,576,584,592,600,608,612,616,624,768,784,800,804,816,832,840,848,864] branches_1_2_128 (mergeGroups [128,2,1] [32,36,48,52] [80,88,96,100,104,108,112,116,120,288,292,304,308,320,328,336,344,352,356,360,368,512,528,544,548,560,564,576,584,592,600,608,612,616,624,768,784,800,804,816,832,840,848,864] g_1_2_128_0 (mergeGroups [128,2,1] [80,88,96,100,104,108,112,116,120,288,292,304,308,320,328,336,344,352,356] [360,368,512,528,544,548,560,564,576,584,592,600,608,612,616,624,768,784,800,804,816,832,840,848,864] g_1_2_128_1 (mergeGroups [128,2,1] [360,368,512,528,544,548,560,564,576] [584,592,600,608,612,616,624,768,784,800,804,816,832,840,848,864] g_1_2_128_2 g_1_2_128_3)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_0 : group [2,1] [4,12] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_2 : group [2,1] [20,28] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_4 : group [2,1] [36,40,44] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_5 : group [2,1] [48,52,56,60,96,100,108,112,116] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_7 : group [2,1] [132,136,140] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_8 : group [2,1] [144] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_9 : group [2,1] [148,152,156,160,164,168,172,176,180,184] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_10 : group [2,1] [192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_11 : group [2,1] [512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_2_12 : group [2,1] [640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_2 : branches [2,1] [4,12,16,20,28,32,36,40,44,48,52,56,60,96,100,108,112,116,128,132,136,140,144,148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_2 : node [2,1] = true :=
  finishNode [2,1] [4,12,16,20,28,32,36,40,44,48,52,56,60,96,100,108,112,116,128,132,136,140,144,148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] branches_1_2 (mergeGroups [2,1] [4,12] [16,20,28,32,36,40,44,48,52,56,60,96,100,108,112,116,128,132,136,140,144,148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] g_1_2_0 (mergeGroups [2,1] [16] [20,28,32,36,40,44,48,52,56,60,96,100,108,112,116,128,132,136,140,144,148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] (singleGroup [2,1] 16 proof_1_2_16) (mergeGroups [2,1] [20,28] [32,36,40,44,48,52,56,60,96,100,108,112,116,128,132,136,140,144,148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] g_1_2_2 (mergeGroups [2,1] [32] [36,40,44,48,52,56,60,96,100,108,112,116,128,132,136,140,144,148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] (singleGroup [2,1] 32 proof_1_2_32) (mergeGroups [2,1] [36,40,44] [48,52,56,60,96,100,108,112,116,128,132,136,140,144,148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] g_1_2_4 (mergeGroups [2,1] [48,52,56,60,96,100,108,112,116] [128,132,136,140,144,148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] g_1_2_5 (mergeGroups [2,1] [128] [132,136,140,144,148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] (singleGroup [2,1] 128 proof_1_2_128) (mergeGroups [2,1] [132,136,140] [144,148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] g_1_2_7 (mergeGroups [2,1] [144] [148,152,156,160,164,168,172,176,180,184,192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] g_1_2_8 (mergeGroups [2,1] [148,152,156,160,164,168,172,176,180,184] [192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480,512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] g_1_2_9 (mergeGroups [2,1] [192,196,200,204,208,212,216,224,228,232,240,384,388,396,400,404,416,420,424,432,480] [512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624,640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] g_1_2_10 (mergeGroups [2,1] [512,516,524,528,532,540,544,548,552,556,560,564,568,608,612,624] [640,644,648,652,656,660,664,672,676,680,688,704,708,712,720,736,896,900,912,928] g_1_2_11 g_1_2_12))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_18_128_0 : group [128,18,1] [4,8,12,36,40,44,72,76,256,260] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_18_128_1 : group [128,18,1] [264,268,292,296,328,512,516,520,524,548,552,584,768,772,776] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_18_128 : branches [128,18,1] [4,8,12,36,40,44,72,76,256,260,264,268,292,296,328,512,516,520,524,548,552,584,768,772,776] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_18_128 : node [128,18,1] = true :=
  finishNode [128,18,1] [4,8,12,36,40,44,72,76,256,260,264,268,292,296,328,512,516,520,524,548,552,584,768,772,776] branches_1_18_128 (mergeGroups [128,18,1] [4,8,12,36,40,44,72,76,256,260] [264,268,292,296,328,512,516,520,524,548,552,584,768,772,776] g_1_18_128_0 g_1_18_128_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_18_0 : group [18,1] [36] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_18_2 : group [18,1] [132,164,200,384,388,512,548,640,644,896] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_18 : branches [18,1] [36,128,132,164,200,384,388,512,548,640,644,896] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_18 : node [18,1] = true :=
  finishNode [18,1] [36,128,132,164,200,384,388,512,548,640,644,896] branches_1_18 (mergeGroups [18,1] [36] [128,132,164,200,384,388,512,548,640,644,896] g_1_18_0 (mergeGroups [18,1] [128] [132,164,200,384,388,512,548,640,644,896] (singleGroup [18,1] 128 proof_1_18_128) g_1_18_2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_20_0 : group [20,1] [34,42,128,130,136,138,162,168,200,290,296,384,386,392,416,448] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_20_1 : group [20,1] [768,770,776,896] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_20 : branches [20,1] [34,42,128,130,136,138,162,168,200,290,296,384,386,392,416,448,768,770,776,896] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_20 : node [20,1] = true :=
  finishNode [20,1] [34,42,128,130,136,138,162,168,200,290,296,384,386,392,416,448,768,770,776,896] branches_1_20 (mergeGroups [20,1] [34,42,128,130,136,138,162,168,200,290,296,384,386,392,416,448] [768,770,776,896] g_1_20_0 g_1_20_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_128_8_0 : group [8,128,1] [16,18,48,50,54] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_128_8_1 : group [8,128,1] [80,82,112,114,272,274,288,292,304,306,308,336,338,352,356,368] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_128_8_2 : group [8,128,1] [784,786,816,848] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_128_8 : branches [8,128,1] [16,18,48,50,54,80,82,112,114,272,274,288,292,304,306,308,336,338,352,356,368,784,786,816,848] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_128_8 : node [8,128,1] = true :=
  finishNode [8,128,1] [16,18,48,50,54,80,82,112,114,272,274,288,292,304,306,308,336,338,352,356,368,784,786,816,848] branches_1_128_8 (mergeGroups [8,128,1] [16,18,48,50,54] [80,82,112,114,272,274,288,292,304,306,308,336,338,352,356,368,784,786,816,848] g_1_128_8_0 (mergeGroups [8,128,1] [80,82,112,114,272,274,288,292,304,306,308,336,338,352,356,368] [784,786,816,848] g_1_128_8_1 g_1_128_8_2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_128_256_8_0 : group [8,256,128,1] [4,18,22,32,36,50,54,64,68,82,86,96,100,114,512,516,530,534,544,548,562,576] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_128_256_8_1 : group [8,256,128,1] [580,594,608,612] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_128_256_8 : branches [8,256,128,1] [4,18,22,32,36,50,54,64,68,82,86,96,100,114,512,516,530,534,544,548,562,576,580,594,608,612] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_128_256_8 : node [8,256,128,1] = true :=
  finishNode [8,256,128,1] [4,18,22,32,36,50,54,64,68,82,86,96,100,114,512,516,530,534,544,548,562,576,580,594,608,612] branches_1_128_256_8 (mergeGroups [8,256,128,1] [4,18,22,32,36,50,54,64,68,82,86,96,100,114,512,516,530,534,544,548,562,576] [580,594,608,612] g_1_128_256_8_0 g_1_128_256_8_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_128_256_1 : group [256,128,1] [18,26,36,44,54,72,90,108,512,520,530,538,548,556,584] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_128_256 : branches [256,128,1] [8,18,26,36,44,54,72,90,108,512,520,530,538,548,556,584] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_128_256 : node [256,128,1] = true :=
  finishNode [256,128,1] [8,18,26,36,44,54,72,90,108,512,520,530,538,548,556,584] branches_1_128_256 (mergeGroups [256,128,1] [8] [18,26,36,44,54,72,90,108,512,520,530,538,548,556,584] (singleGroup [256,128,1] 8 proof_1_128_256_8) g_1_128_256_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_128_1 : group [128,1] [18,26,54,72,90] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_128_3 : group [128,1] [264,274,282,292,300,328,768,776,786,840] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_128 : branches [128,1] [8,18,26,54,72,90,256,264,274,282,292,300,328,768,776,786,840] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_128 : node [128,1] = true :=
  finishNode [128,1] [8,18,26,54,72,90,256,264,274,282,292,300,328,768,776,786,840] branches_1_128 (mergeGroups [128,1] [8] [18,26,54,72,90,256,264,274,282,292,300,328,768,776,786,840] (singleGroup [128,1] 8 proof_1_128_8) (mergeGroups [128,1] [18,26,54,72,90] [256,264,274,282,292,300,328,768,776,786,840] g_1_128_1 (mergeGroups [128,1] [256] [264,274,282,292,300,328,768,776,786,840] (singleGroup [128,1] 256 proof_1_128_256) g_1_128_3)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_130_0 : group [130,1] [32,36,40,44,48,52,56] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_130_1 : group [130,1] [64,68,72,76,80,84,88,96,100,104,112,288,292,296,304] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_130_2 : group [130,1] [320,324,328,336,352,512,516,520,524,528,532,536] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_130_3 : group [130,1] [544,548,552,560,576,580,584,592,608,768,772,776,784,800,832] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_130 : branches [130,1] [32,36,40,44,48,52,56,64,68,72,76,80,84,88,96,100,104,112,288,292,296,304,320,324,328,336,352,512,516,520,524,528,532,536,544,548,552,560,576,580,584,592,608,768,772,776,784,800,832] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_130 : node [130,1] = true :=
  finishNode [130,1] [32,36,40,44,48,52,56,64,68,72,76,80,84,88,96,100,104,112,288,292,296,304,320,324,328,336,352,512,516,520,524,528,532,536,544,548,552,560,576,580,584,592,608,768,772,776,784,800,832] branches_1_130 (mergeGroups [130,1] [32,36,40,44,48,52,56] [64,68,72,76,80,84,88,96,100,104,112,288,292,296,304,320,324,328,336,352,512,516,520,524,528,532,536,544,548,552,560,576,580,584,592,608,768,772,776,784,800,832] g_1_130_0 (mergeGroups [130,1] [64,68,72,76,80,84,88,96,100,104,112,288,292,296,304] [320,324,328,336,352,512,516,520,524,528,532,536,544,548,552,560,576,580,584,592,608,768,772,776,784,800,832] g_1_130_1 (mergeGroups [130,1] [320,324,328,336,352,512,516,520,524,528,532,536] [544,548,552,560,576,580,584,592,608,768,772,776,784,800,832] g_1_130_2 g_1_130_3)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_136_0 : group [136,1] [16,18,20,22,48,50,64,66,70,80,82,84,112] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_136_1 : group [136,1] [256,260,272,274,276,288] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_136_2 : group [136,1] [290,292,304,320,322,324,336,352,768,770,784,832] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_136 : branches [136,1] [16,18,20,22,48,50,64,66,70,80,82,84,112,256,260,272,274,276,288,290,292,304,320,322,324,336,352,768,770,784,832] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_136 : node [136,1] = true :=
  finishNode [136,1] [16,18,20,22,48,50,64,66,70,80,82,84,112,256,260,272,274,276,288,290,292,304,320,322,324,336,352,768,770,784,832] branches_1_136 (mergeGroups [136,1] [16,18,20,22,48,50,64,66,70,80,82,84,112] [256,260,272,274,276,288,290,292,304,320,322,324,336,352,768,770,784,832] g_1_136_0 (mergeGroups [136,1] [256,260,272,274,276,288] [290,292,304,320,322,324,336,352,768,770,784,832] g_1_136_1 g_1_136_2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_384_0 : group [384,1] [4,12,18,22,36,40] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_384_1 : group [384,1] [44,512,516,524,530,548,552] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1_384 : branches [384,1] [4,12,18,22,36,40,44,512,516,524,530,548,552] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1_384 : node [384,1] = true :=
  finishNode [384,1] [4,12,18,22,36,40,44,512,516,524,530,548,552] branches_1_384 (mergeGroups [384,1] [4,12,18,22,36,40] [44,512,516,524,530,548,552] g_1_384_0 g_1_384_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_1 : group [1] [6,14] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_4 : group [1] [22,28,30,54,58] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_7 : group [1] [134] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_9 : group [1] [138,142,146] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_10 : group [1] [148,150,152,154,156,184,200,202] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_1_12 : group [1] [386,388,390,396,402,404,420,424,896,898] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_1 : branches [1] [2,6,14,18,20,22,28,30,54,58,128,130,134,136,138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_1 : node [1] = true :=
  finishNode [1] [2,6,14,18,20,22,28,30,54,58,128,130,134,136,138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] branches_1 (mergeGroups [1] [2] [6,14,18,20,22,28,30,54,58,128,130,134,136,138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] (singleGroup [1] 2 proof_1_2) (mergeGroups [1] [6,14] [18,20,22,28,30,54,58,128,130,134,136,138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] g_1_1 (mergeGroups [1] [18] [20,22,28,30,54,58,128,130,134,136,138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] (singleGroup [1] 18 proof_1_18) (mergeGroups [1] [20] [22,28,30,54,58,128,130,134,136,138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] (singleGroup [1] 20 proof_1_20) (mergeGroups [1] [22,28,30,54,58] [128,130,134,136,138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] g_1_4 (mergeGroups [1] [128] [130,134,136,138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] (singleGroup [1] 128 proof_1_128) (mergeGroups [1] [130] [134,136,138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] (singleGroup [1] 130 proof_1_130) (mergeGroups [1] [134] [136,138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] g_1_7 (mergeGroups [1] [136] [138,142,146,148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] (singleGroup [1] 136 proof_1_136) (mergeGroups [1] [138,142,146] [148,150,152,154,156,184,200,202,384,386,388,390,396,402,404,420,424,896,898] g_1_9 (mergeGroups [1] [148,150,152,154,156,184,200,202] [384,386,388,390,396,402,404,420,424,896,898] g_1_10 (mergeGroups [1] [384] [386,388,390,396,402,404,420,424,896,898] (singleGroup [1] 384 proof_1_384) g_1_12))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_16_32_0 : group [32,16,3] [4,8,12,64,68,72,76] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_16_32_1 : group [32,16,3] [128,132,136,140,192,196,200,256,260] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_16_32_2 : group [32,16,3] [264,268,320,324,328,384,388,392,448,512,516,520,524,576,580,584,640,644,648,704,768,772,776,832,896] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_3_16_32 : branches [32,16,3] [4,8,12,64,68,72,76,128,132,136,140,192,196,200,256,260,264,268,320,324,328,384,388,392,448,512,516,520,524,576,580,584,640,644,648,704,768,772,776,832,896] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_3_16_32 : node [32,16,3] = true :=
  finishNode [32,16,3] [4,8,12,64,68,72,76,128,132,136,140,192,196,200,256,260,264,268,320,324,328,384,388,392,448,512,516,520,524,576,580,584,640,644,648,704,768,772,776,832,896] branches_3_16_32 (mergeGroups [32,16,3] [4,8,12,64,68,72,76] [128,132,136,140,192,196,200,256,260,264,268,320,324,328,384,388,392,448,512,516,520,524,576,580,584,640,644,648,704,768,772,776,832,896] g_3_16_32_0 (mergeGroups [32,16,3] [128,132,136,140,192,196,200,256,260] [264,268,320,324,328,384,388,392,448,512,516,520,524,576,580,584,640,644,648,704,768,772,776,832,896] g_3_16_32_1 g_3_16_32_2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_16_1 : group [16,3] [36,96,100,160,164,192,196,224,512,544,548,608,672,704] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_3_16 : branches [16,3] [32,36,96,100,160,164,192,196,224,512,544,548,608,672,704] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_3_16 : node [16,3] = true :=
  finishNode [16,3] [32,36,96,100,160,164,192,196,224,512,544,548,608,672,704] branches_3_16 (mergeGroups [16,3] [32] [36,96,100,160,164,192,196,224,512,544,548,608,672,704] (singleGroup [16,3] 32 proof_3_16_32) g_3_16_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_32_4_0 : group [4,32,3] [16,64,80,128,144,192,208,512,528,576] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_32_4_1 : group [4,32,3] [592,640,656,704] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_3_32_4 : branches [4,32,3] [16,64,80,128,144,192,208,512,528,576,592,640,656,704] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_3_32_4 : node [4,32,3] = true :=
  finishNode [4,32,3] [16,64,80,128,144,192,208,512,528,576,592,640,656,704] branches_3_32_4 (mergeGroups [4,32,3] [16,64,80,128,144,192,208,512,528,576] [592,640,656,704] g_3_32_4_0 g_3_32_4_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_32_16_0 : group [16,32,3] [4,68,72,76,128,132,192,196,200,256,260,264,268,320,324,328,384,388,392,448] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_32_16_1 : group [16,32,3] [516,580,584,640,644,704,768,772,776,832,896] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_3_32_16 : branches [16,32,3] [4,68,72,76,128,132,192,196,200,256,260,264,268,320,324,328,384,388,392,448,516,580,584,640,644,704,768,772,776,832,896] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_3_32_16 : node [16,32,3] = true :=
  finishNode [16,32,3] [4,68,72,76,128,132,192,196,200,256,260,264,268,320,324,328,384,388,392,448,516,580,584,640,644,704,768,772,776,832,896] branches_3_32_16 (mergeGroups [16,32,3] [4,68,72,76,128,132,192,196,200,256,260,264,268,320,324,328,384,388,392,448] [516,580,584,640,644,704,768,772,776,832,896] g_3_32_16_0 g_3_32_16_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_32_1 : group [32,3] [12] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_32_3 : group [32,3] [20,24,28,68,72,76,80,84,88] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_32_4 : group [32,3] [128,132,136,140,144,148,152,192,196,200,208] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_32_5 : group [32,3] [256,260,264,268,272,276] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_32_6 : group [32,3] [280,320,324,328,336,384,388,392,400,448,512,516,520,524] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_32_7 : group [32,3] [528,532,536,576,580,584,592,640,644,648,656,704,768,772,776,784,832,896] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_3_32 : branches [32,3] [4,12,16,20,24,28,68,72,76,80,84,88,128,132,136,140,144,148,152,192,196,200,208,256,260,264,268,272,276,280,320,324,328,336,384,388,392,400,448,512,516,520,524,528,532,536,576,580,584,592,640,644,648,656,704,768,772,776,784,832,896] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_3_32 : node [32,3] = true :=
  finishNode [32,3] [4,12,16,20,24,28,68,72,76,80,84,88,128,132,136,140,144,148,152,192,196,200,208,256,260,264,268,272,276,280,320,324,328,336,384,388,392,400,448,512,516,520,524,528,532,536,576,580,584,592,640,644,648,656,704,768,772,776,784,832,896] branches_3_32 (mergeGroups [32,3] [4] [12,16,20,24,28,68,72,76,80,84,88,128,132,136,140,144,148,152,192,196,200,208,256,260,264,268,272,276,280,320,324,328,336,384,388,392,400,448,512,516,520,524,528,532,536,576,580,584,592,640,644,648,656,704,768,772,776,784,832,896] (singleGroup [32,3] 4 proof_3_32_4) (mergeGroups [32,3] [12] [16,20,24,28,68,72,76,80,84,88,128,132,136,140,144,148,152,192,196,200,208,256,260,264,268,272,276,280,320,324,328,336,384,388,392,400,448,512,516,520,524,528,532,536,576,580,584,592,640,644,648,656,704,768,772,776,784,832,896] g_3_32_1 (mergeGroups [32,3] [16] [20,24,28,68,72,76,80,84,88,128,132,136,140,144,148,152,192,196,200,208,256,260,264,268,272,276,280,320,324,328,336,384,388,392,400,448,512,516,520,524,528,532,536,576,580,584,592,640,644,648,656,704,768,772,776,784,832,896] (singleGroup [32,3] 16 proof_3_32_16) (mergeGroups [32,3] [20,24,28,68,72,76,80,84,88] [128,132,136,140,144,148,152,192,196,200,208,256,260,264,268,272,276,280,320,324,328,336,384,388,392,400,448,512,516,520,524,528,532,536,576,580,584,592,640,644,648,656,704,768,772,776,784,832,896] g_3_32_3 (mergeGroups [32,3] [128,132,136,140,144,148,152,192,196,200,208] [256,260,264,268,272,276,280,320,324,328,336,384,388,392,400,448,512,516,520,524,528,532,536,576,580,584,592,640,644,648,656,704,768,772,776,784,832,896] g_3_32_4 (mergeGroups [32,3] [256,260,264,268,272,276] [280,320,324,328,336,384,388,392,400,448,512,516,520,524,528,532,536,576,580,584,592,640,644,648,656,704,768,772,776,784,832,896] g_3_32_5 (mergeGroups [32,3] [280,320,324,328,336,384,388,392,400,448,512,516,520,524] [528,532,536,576,580,584,592,640,644,648,656,704,768,772,776,784,832,896] g_3_32_6 g_3_32_7)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_36_0 : group [36,3] [16,64,72,80,128,144,192,272,320,384,512,520,528] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_36_1 : group [36,3] [576,640,768] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_3_36 : branches [36,3] [16,64,72,80,128,144,192,272,320,384,512,520,528,576,640,768] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_3_36 : node [36,3] = true :=
  finishNode [36,3] [16,64,72,80,128,144,192,272,320,384,512,520,528,576,640,768] branches_3_36 (mergeGroups [36,3] [16,64,72,80,128,144,192,272,320,384,512,520,528] [576,640,768] g_3_36_0 g_3_36_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_48_0 : group [48,3] [4,8,12,64,68,72,128,132,136,192] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_48_1 : group [48,3] [256,260,264,320,384,512,516,520,576,640] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_48_2 : group [48,3] [768] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_3_48 : branches [48,3] [4,8,12,64,68,72,128,132,136,192,256,260,264,320,384,512,516,520,576,640,768] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_3_48 : node [48,3] = true :=
  finishNode [48,3] [4,8,12,64,68,72,128,132,136,192,256,260,264,320,384,512,516,520,576,640,768] branches_3_48 (mergeGroups [48,3] [4,8,12,64,68,72,128,132,136,192] [256,260,264,320,384,512,516,520,576,640,768] g_3_48_0 (mergeGroups [48,3] [256,260,264,320,384,512,516,520,576,640] [768] g_3_48_1 g_3_48_2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_0 : group [3] [4,12] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_2 : group [3] [20,28] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_5 : group [3] [40,44] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_7 : group [3] [52,56,96,100,112,160,164,168] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_8 : group [3] [176,192,196,208,224,512,516,524,528,532] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_9 : group [3] [544] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_3_10 : group [3] [548,552,560,608,672,704] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_3 : branches [3] [4,12,16,20,28,32,36,40,44,48,52,56,96,100,112,160,164,168,176,192,196,208,224,512,516,524,528,532,544,548,552,560,608,672,704] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_3 : node [3] = true :=
  finishNode [3] [4,12,16,20,28,32,36,40,44,48,52,56,96,100,112,160,164,168,176,192,196,208,224,512,516,524,528,532,544,548,552,560,608,672,704] branches_3 (mergeGroups [3] [4,12] [16,20,28,32,36,40,44,48,52,56,96,100,112,160,164,168,176,192,196,208,224,512,516,524,528,532,544,548,552,560,608,672,704] g_3_0 (mergeGroups [3] [16] [20,28,32,36,40,44,48,52,56,96,100,112,160,164,168,176,192,196,208,224,512,516,524,528,532,544,548,552,560,608,672,704] (singleGroup [3] 16 proof_3_16) (mergeGroups [3] [20,28] [32,36,40,44,48,52,56,96,100,112,160,164,168,176,192,196,208,224,512,516,524,528,532,544,548,552,560,608,672,704] g_3_2 (mergeGroups [3] [32] [36,40,44,48,52,56,96,100,112,160,164,168,176,192,196,208,224,512,516,524,528,532,544,548,552,560,608,672,704] (singleGroup [3] 32 proof_3_32) (mergeGroups [3] [36] [40,44,48,52,56,96,100,112,160,164,168,176,192,196,208,224,512,516,524,528,532,544,548,552,560,608,672,704] (singleGroup [3] 36 proof_3_36) (mergeGroups [3] [40,44] [48,52,56,96,100,112,160,164,168,176,192,196,208,224,512,516,524,528,532,544,548,552,560,608,672,704] g_3_5 (mergeGroups [3] [48] [52,56,96,100,112,160,164,168,176,192,196,208,224,512,516,524,528,532,544,548,552,560,608,672,704] (singleGroup [3] 48 proof_3_48) (mergeGroups [3] [52,56,96,100,112,160,164,168] [176,192,196,208,224,512,516,524,528,532,544,548,552,560,608,672,704] g_3_7 (mergeGroups [3] [176,192,196,208,224,512,516,524,528,532] [544,548,552,560,608,672,704] g_3_8 (mergeGroups [3] [544] [548,552,560,608,672,704] g_3_9 g_3_10))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_19_4_0 : group [4,19] [8,32,40,64,72,96,160] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_19_4_1 : group [4,19] [192,320,512,520,544,576] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_19_4 : branches [4,19] [8,32,40,64,72,96,160,192,320,512,520,544,576] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_19_4 : node [4,19] = true :=
  finishNode [4,19] [8,32,40,64,72,96,160,192,320,512,520,544,576] branches_19_4 (mergeGroups [4,19] [8,32,40,64,72,96,160] [192,320,512,520,544,576] g_19_4_0 g_19_4_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_19_1 : group [19] [12,36,40,512,516] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_19 : branches [19] [4,12,36,40,512,516] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_19 : node [19] = true :=
  finishNode [19] [4,12,36,40,512,516] branches_19 (mergeGroups [19] [4] [12,36,40,512,516] (singleGroup [19] 4 proof_19_4) g_19_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_8_32_0 : group [32,8,20] [2,3,66,67,130,131,194,256,257,258,259,320,321,322,384,385,386,448,514] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_8_32_1 : group [32,8,20] [515,578,642,768,769,770,832,896] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_20_8_32 : branches [32,8,20] [2,3,66,67,130,131,194,256,257,258,259,320,321,322,384,385,386,448,514,515,578,642,768,769,770,832,896] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_20_8_32 : node [32,8,20] = true :=
  finishNode [32,8,20] [2,3,66,67,130,131,194,256,257,258,259,320,321,322,384,385,386,448,514,515,578,642,768,769,770,832,896] branches_20_8_32 (mergeGroups [32,8,20] [2,3,66,67,130,131,194,256,257,258,259,320,321,322,384,385,386,448,514] [515,578,642,768,769,770,832,896] g_20_8_32_0 g_20_8_32_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_8_64_0 : group [64,8,20] [3,32,33,35,128,130,131,160,161,162,256,259,288,289,384,386,416,512,515,544,545,640] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_8_64_1 : group [64,8,20] [642,672,768,800,896] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_20_8_64 : branches [64,8,20] [3,32,33,35,128,130,131,160,161,162,256,259,288,289,384,386,416,512,515,544,545,640,642,672,768,800,896] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_20_8_64 : node [64,8,20] = true :=
  finishNode [64,8,20] [3,32,33,35,128,130,131,160,161,162,256,259,288,289,384,386,416,512,515,544,545,640,642,672,768,800,896] branches_20_8_64 (mergeGroups [64,8,20] [3,32,33,35,128,130,131,160,161,162,256,259,288,289,384,386,416,512,515,544,545,640] [642,672,768,800,896] g_20_8_64_0 g_20_8_64_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_8_0 : group [8,20] [3] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_8_2 : group [8,20] [33,35] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_8_4 : group [8,20] [67,96,97,160,161,192,194,224,320,352,512,515,544,545,576,608,672,704,832] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_20_8 : branches [8,20] [3,32,33,35,64,67,96,97,160,161,192,194,224,320,352,512,515,544,545,576,608,672,704,832] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_20_8 : node [8,20] = true :=
  finishNode [8,20] [3,32,33,35,64,67,96,97,160,161,192,194,224,320,352,512,515,544,545,576,608,672,704,832] branches_20_8 (mergeGroups [8,20] [3] [32,33,35,64,67,96,97,160,161,192,194,224,320,352,512,515,544,545,576,608,672,704,832] g_20_8_0 (mergeGroups [8,20] [32] [33,35,64,67,96,97,160,161,192,194,224,320,352,512,515,544,545,576,608,672,704,832] (singleGroup [8,20] 32 proof_20_8_32) (mergeGroups [8,20] [33,35] [64,67,96,97,160,161,192,194,224,320,352,512,515,544,545,576,608,672,704,832] g_20_8_2 (mergeGroups [8,20] [64] [67,96,97,160,161,192,194,224,320,352,512,515,544,545,576,608,672,704,832] (singleGroup [8,20] 64 proof_20_8_64) g_20_8_4))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_0 : group [20] [3] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_2 : group [20] [11,34,35] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_3 : group [20] [40] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_4 : group [20] [41,42,72,74,168,200] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_20_5 : group [20] [320,321,328] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_20 : branches [20] [3,8,11,34,35,40,41,42,72,74,168,200,320,321,328] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_20 : node [20] = true :=
  finishNode [20] [3,8,11,34,35,40,41,42,72,74,168,200,320,321,328] branches_20 (mergeGroups [20] [3] [8,11,34,35,40,41,42,72,74,168,200,320,321,328] g_20_0 (mergeGroups [20] [8] [11,34,35,40,41,42,72,74,168,200,320,321,328] (singleGroup [20] 8 proof_20_8) (mergeGroups [20] [11,34,35] [40,41,42,72,74,168,200,320,321,328] g_20_2 (mergeGroups [20] [40] [41,42,72,74,168,200,320,321,328] g_20_3 (mergeGroups [20] [41,42,72,74,168,200] [320,321,328] g_20_4 g_20_5)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_21_2_0 : group [2,21] [8,32,40,64,72,96,128,136,160,192] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_21_2_1 : group [2,21] [256,264,288,320,384,512,520,544,576,640,768] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_21_2 : branches [2,21] [8,32,40,64,72,96,128,136,160,192,256,264,288,320,384,512,520,544,576,640,768] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_21_2 : node [2,21] = true :=
  finishNode [2,21] [8,32,40,64,72,96,128,136,160,192,256,264,288,320,384,512,520,544,576,640,768] branches_21_2 (mergeGroups [2,21] [8,32,40,64,72,96,128,136,160,192] [256,264,288,320,384,512,520,544,576,640,768] g_21_2_0 g_21_2_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_21_1 : group [21] [10,34,40,72,128] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_21_2 : group [21] [130,136,256] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_21_3 : group [21] [258,264,288,320,384,768] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_21 : branches [21] [2,10,34,40,72,128,130,136,256,258,264,288,320,384,768] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_21 : node [21] = true :=
  finishNode [21] [2,10,34,40,72,128,130,136,256,258,264,288,320,384,768] branches_21 (mergeGroups [21] [2] [10,34,40,72,128,130,136,256,258,264,288,320,384,768] (singleGroup [21] 2 proof_21_2) (mergeGroups [21] [10,34,40,72,128] [130,136,256,258,264,288,320,384,768] g_21_1 (mergeGroups [21] [130,136,256] [258,264,288,320,384,768] g_21_2 g_21_3)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_28_0 : group [28] [3,32] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_28_1 : group [28] [33,34,96,160,192,512,513,544] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_28 : branches [28] [3,32,33,34,96,160,192,512,513,544] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_28 : node [28] = true :=
  finishNode [28] [3,32,33,34,96,160,192,512,513,544] branches_28 (mergeGroups [28] [3,32] [33,34,96,160,192,512,513,544] g_28_0 g_28_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_root_2 : group [] [7,15] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_root_6 : group [] [23] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g_root_8 : group [] [29,54,58,184] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branches_root : branches [] [1,3,7,15,19,20,21,23,28,29,54,58,184] = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem proof_root : node [] = true :=
  finishNode [] [1,3,7,15,19,20,21,23,28,29,54,58,184] branches_root (mergeGroups [] [1] [3,7,15,19,20,21,23,28,29,54,58,184] (singleGroup [] 1 proof_1) (mergeGroups [] [3] [7,15,19,20,21,23,28,29,54,58,184] (singleGroup [] 3 proof_3) (mergeGroups [] [7,15] [19,20,21,23,28,29,54,58,184] g_root_2 (mergeGroups [] [19] [20,21,23,28,29,54,58,184] (singleGroup [] 19 proof_19) (mergeGroups [] [20] [21,23,28,29,54,58,184] (singleGroup [] 20 proof_20) (mergeGroups [] [21] [23,28,29,54,58,184] (singleGroup [] 21 proof_21) (mergeGroups [] [23] [28,29,54,58,184] g_root_6 (mergeGroups [] [28] [29,54,58,184] (singleGroup [] 28 proof_28) g_root_8))))))))

end FiveState.Replay.BitParallel.Certificate

open FiveState.Replay FiveState.Replay.BitParallel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem FiveState.linkFromCertificate (cert : Shard.job fastColumns sparseCheck 7 [] = true) :
    fiveChecked = true := by
  have run (t : Array (Array Nat)) (term : Nat → Array Nat → Bool) (b : Nat)
      (h : Shard.job t term b [] = true) :
      visitBits t term b 10 0 1024 (2^3125-1) (Array.replicate 10 0) renamings = true := h
  have hc : Shard.job columns sparseCheck 7 [] = true :=
    congrArg (fun t => Shard.job t sparseCheck 7 []) fastColumns_eq ▸ cert
  have executed := run columns sparseCheck 7 hc
  have checked := check_of_visitBits sparseCheck sparseCheck_sound 7 10 0 1024 (2^3125-1)
    (Array.replicate 10 0) renamings executed
  rwa [initial_bits] at checked



theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1.H1 :=
  FiveState.verified_step_of_check (FiveState.linkFromCertificate Certificate.proof_root)
