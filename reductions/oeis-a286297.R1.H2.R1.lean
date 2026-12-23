import OMAReductions.R_oeis_a286297_R1

-- Reduction oeis-a286297.R1.H2.R1 of step oeis-a286297.R1.H2
-- Credit: @LRC07

/-!
# A286297: at most two exceptional columns for every value

Unconditional results in this file:
* Every column contains zero, including all positive columns.
* Every nonpositive column contains one.
* For every value v, at most two columns can omit v.
* The two diagonal surjections follow from the diagonal results in R2.

The remaining goals concern ones in positive columns, and how to rule out
the last possible exceptions at higher values in a strong induction.

Parameterize zeros by the first diagonal s = row + column. Write r(s) for
the row. A zero strictly to the left of column -j forces a zero in column
-j in an earlier row. This gives an increasing sequence of first diagonals
of the nonpositive zeros.

For a missing positive column, shift this sequence to u, translating and
prepending a finite identity segment. Every sufficiently late term of u is
then in one of the two streams u(i)+(i+1), u(i)+2(i+1). We show this is
impossible using the integer counts below each cutoff.

* The positive columns use distinct remaining diagonals and have distinct
  positive offsets. This bounds P(n) = twice the sum of the first n terms of u
  by sqrt(2) n^2 + 4n.
* If the combined count of the streams eventually reaches the count of u,
  their prefix costs raise any linear lower bound for P(n)-sqrt(2) n^2 by
  one unit of slope. Iteration contradicts the upper bound.
* Otherwise the two streams are eventually disjoint. Their spacings give a
  rectangle count bounding the same error from below by a linear function.
  An extra term in the prefix length now lowers the upper bound by half a
  unit of slope per iteration, also impossible.

For arbitrary v the distances to a missing column need not be ordered.
Instead, weight each position t by (N-t) truncated at zero. The two possible
blocking streams give opposing inequalities for the weighted sum. An eventual
surplus in the covering would make its centered moment decay faster than
any linear rate and also bound it below by a constant. Thus the covering
must be exact outside a finite set. For ones in a missing nonpositive column
it must be exact everywhere, which a short forced collision rules out.

Three missing columns give three translates of the same exact covering on
a tail. Their differences force periodicity of the first-diagonal indicator.
The leading terms in the moment inequalities then force the square of the
period to be twice the square of the number of ones in a period, impossible.

Prior work: @marbin2050, research/QueenTriangleZeros.md, proves the order and
existence for nonpositive columns informally. See also the critical slope
discussion by @wzwzwz9394 in the root board. The argument here uses finite
sums throughout.
-/

namespace OMA.R_oeis_a286297_R1_H2_R1

/- The following two auxiliary namespaces adapt the diagonal and blank-row
proofs of @simondev-yt-bot, reductions/oeis-a286297.R2.lean, Git blob
8f53d05d678d1aa64e331113168bd90cf7677f84, Apache License 2.0.
Changes: nested namespaces, unused declarations omitted. The source is
included because a step reduction can import only its own parent and Mathlib. -/

namespace Diag


private theorem common_bound (P : ℕ → ℕ → Prop) (n : ℕ)
    (h : ∀ j < n, ∃ b, ∀ r, P j r → r < b) :
    ∃ b, ∀ j < n, ∀ r, P j r → r < b := by
  induction n with
  | zero => exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨C,hC⟩ := h n (by omega)
    refine ⟨max B C, fun j hj r hp => ?_⟩
    by_cases hjn : j=n
    · subst j
      exact (hC r hp).trans_le (le_max_right _ _)
    · exact (hB j (by omega) r hp).trans_le (le_max_left _ _)

/-- Greedy coloring of the growing triangle covers every color on each ray
parallel to its left edge. The argument allows any previously used values
as long as the greedy blocking property holds. -/
theorem left_ray_surjective (f : ℕ → ℕ → ℕ)
    (unique_ray : ∀ {r t s}, s ≤ 2*r → s ≤ 2*t → f r s = f t s → r=t)
    (blocks : ∀ {r s k}, s ≤ 2*r → k < f r s →
      ∃ t u, u ≤ 2*t ∧ (t < r ∨ t=r ∧ u<s) ∧ f t u = k ∧
        (t=r ∨ u=s ∨ u+r=s+t ∨ u+2*r=s+2*t)) :
    ∀ s k, ∃ r, s ≤ 2*r ∧ f r s=k := by
  intro s k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    classical
    have hlower : ∀ v < k, ∃ t, s ≤ 2*t ∧ f t s=v := ih
    let lowRow (v : ℕ) : ℕ := if h : v < k then (hlower v h).choose else 0
    have lowRow_spec (v : ℕ) (hv : v < k) : s ≤ 2*(lowRow v) ∧ f (lowRow v) s = v := by
      simpa [lowRow,hv] using (hlower v hv).choose_spec
    obtain ⟨L,hL⟩ := common_bound (fun v r => r = lowRow v) k
      (fun v _ => ⟨lowRow v+1, fun r he => by omega⟩)
    obtain ⟨B,hB⟩ := common_bound (fun u t => u ≤ 2*t ∧ f t u=k) s (by
      intro u hu
      by_cases h : ∃ t, u ≤ 2*t ∧ f t u=k
      · obtain ⟨t,ht,hk⟩ := h
        refine ⟨t+1, fun r hr => ?_⟩
        have hrt := unique_ray hr.1 ht (hr.2.trans hk.symm)
        omega
      · exact ⟨0, fun t ht => (h ⟨t,ht⟩).elim⟩)
    let r := B+L+s+1
    have hv : s ≤ 2*r := by dsimp [r]; omega
    have hge : k ≤ f r s := by
      by_contra! h
      have hp := lowRow_spec (f r s) h
      have he := unique_ray hp.1 hv hp.2
      have hs := hL (f r s) h (lowRow (f r s)) rfl
      rw [he] at hs
      dsimp [r] at hs
      omega
    rcases eq_or_lt_of_le hge with he | hlt
    · exact ⟨r,hv,he.symm⟩
    · obtain ⟨t,u,ht,hord,hk,hconf⟩ := blocks hv hlt
      by_cases hu : u=s
      · subst u
        exact ⟨t,ht,hk⟩
      · have hsmall : u < s := by
          rcases hconf with hr | huc | hcol | hray
          · omega
          · contradiction
          · omega
          · omega
        have htB := hB u hsmall t ⟨ht,hk⟩
        dsimp [r] at *
        omega

/-- In the coordinates measured from the right edge, a row with no copy of
the desired color eliminates the possible same-row blocker to the left. -/
theorem right_ray_surjective (f : ℕ → ℕ → ℕ)
    (unique_ray : ∀ {r t q}, q ≤ 2*r → q ≤ 2*t → f r q=f t q → r=t)
    (blocks : ∀ {r q k}, q ≤ 2*r → k < f r q →
      ∃ t u, u ≤ 2*t ∧ (t < r ∨ t=r ∧ q<u) ∧ f t u=k ∧
        (t=r ∨ u=q ∨ u+r=q+t ∨ u+2*r=q+2*t))
    (blank : ∀ k B : ℕ, ∃ r ≥ B, ∀ u, u ≤ 2*r → f r u ≠ k) :
    ∀ q k, ∃ r, q ≤ 2*r ∧ f r q=k := by
  intro q k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    classical
    let lowRow (v : ℕ) : ℕ := if h : v < k then (ih v h).choose else 0
    have lowRow_spec (v : ℕ) (hv : v < k) : q ≤ 2*(lowRow v) ∧ f (lowRow v) q=v := by
      simpa [lowRow,hv] using (ih v hv).choose_spec
    obtain ⟨L,hL⟩ := common_bound (fun v r => r=lowRow v) k
      (fun v _ => ⟨lowRow v+1, fun r he => by omega⟩)
    obtain ⟨B,hB⟩ := common_bound (fun u t => u ≤ 2*t ∧ f t u=k) q (by
      intro u hu
      by_cases h : ∃ t, u ≤ 2*t ∧ f t u=k
      · obtain ⟨t,ht,hk⟩ := h
        refine ⟨t+1, fun r hr => ?_⟩
        have hrt := unique_ray hr.1 ht (hr.2.trans hk.symm)
        omega
      · exact ⟨0, fun t ht => (h ⟨t,ht⟩).elim⟩)
    obtain ⟨r,hr,hblank⟩ := blank k (B+L+q+1)
    have hrq : q ≤ 2*r := by omega
    have hge : k ≤ f r q := by
      by_contra! h
      have hp := lowRow_spec (f r q) h
      have he := unique_ray hp.1 hrq hp.2
      have ht := hL (f r q) h (lowRow (f r q)) rfl
      rw [he] at ht
      omega
    have hlt : k < f r q := lt_of_le_of_ne hge (hblank q hrq).symm
    obtain ⟨t,u,htu,hord,hk,hconf⟩ := blocks hrq hlt
    have htr : t < r := by
      rcases hord with ht | ⟨rfl,_⟩
      · exact ht
      · exact (hblank u htu hk).elim
    by_cases he : u=q
    · subst u
      exact ⟨t,htu,hk⟩
    · have huq : u<q := by
        rcases hconf with h | h | h | h <;> omega
      have ht := hB u huq t ⟨htu,hk⟩
      rcases hconf with h | h | h | h <;> omega

end Diag


namespace Diag

open OMA.S_oeis_a286297


theorem sqrt_flat {r s : ℕ} (h : s ≤ 2*r) : Nat.sqrt ((r*r+s : ℕ)) = r := by
  exact Nat.sqrt_add_eq r (by omega)

theorem cell_flat {r s : ℕ} (h : s ≤ 2*r) : cell ((r*r+s : ℕ)) = (r,(s:ℤ)-r) := by
  rw [cell, sqrt_flat h]
  simp only [ Nat.cast_add, Nat.cast_mul, Prod.mk.injEq, true_and]
  ring

theorem unflat (i : ℕ) : ∃ r s, s ≤ 2*r ∧ (r*r+s : ℕ)=i := by
  let r := Nat.sqrt i
  have h₁ : r*r ≤ i := Nat.sqrt_le _
  have h₂ : i < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  let s := i-r*r
  have hi : (r*r+s : ℕ)=i := by dsimp [s]; omega
  refine ⟨r,s,?_,hi⟩
  nlinarith

theorem fill_entries (n : ℕ) (e : (ℕ × ℤ) × ℕ) :
    e ∈ fill n ↔ ∃ i < n, e=(cell i,a i) := by
  induction n with
  | zero => simp [fill]
  | succ n ih =>
    simp only [fill, List.mem_cons, ih]
    constructor
    · rintro (he | ⟨i,hi,he⟩)
      · exact ⟨n,by omega,he⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases h : i=n
      · left; simpa [h,a] using he
      · exact Or.inr ⟨i,by omega,he⟩

theorem greedy_allowed (i : ℕ) :
    ∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ a i := by
  classical
  change a i ∈ {v : ℕ | ∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ v}
  apply Nat.sInf_mem
  let maximum := (fill i).toFinset.sup Prod.snd
  refine ⟨maximum+1,?_⟩
  intro e he _
  have h : e.2 ≤ maximum := Finset.le_sup (f:=Prod.snd) (List.mem_toFinset.mpr he)
  omega

theorem previous_blocks {i k : ℕ} (h : k < a i) :
    ∃ j < i, a j=k ∧ Conflict (cell i) (cell j) := by
  have hn : ¬ (∀ e ∈ fill i, Conflict (cell i) e.1 → e.2 ≠ k) := by
    intro ha
    have hle : a i ≤ k := Nat.sInf_le ha
    omega
  push Not at hn
  obtain ⟨e,he,hc,hk⟩ := hn
  obtain ⟨j,hj,rfl⟩ := (fill_entries i e).mp he
  exact ⟨j,hj,hk,hc⟩

theorem flat_before {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (h : (t*t+u : ℕ) < (r*r+s : ℕ)) :
    t < r ∨ t=r ∧ u<s := by
  by_cases ht' : t=r
  · subst t
    right
    exact ⟨rfl,by omega⟩
  · left
    by_contra! hn
    have hstep : (r+1)*(r+1) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

theorem flat_lt_of_row {r s t u : ℕ} (hr : s ≤ 2*r) (h : r<t) : (r*r+s : ℕ) < (t*t+u : ℕ) := by
  have hstep : (r+1)*(r+1) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem distinct_on_conflict {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (hne : r≠t)
    (hc : Conflict (r,(s:ℤ)-r) (t,(u:ℤ)-t)) : a ((r*r+s : ℕ)) ≠ a ((t*t+u : ℕ)) := by
  have earlier {r s t u : ℕ} (hr : s ≤ 2*r) (ht : u ≤ 2*t) (hlt : r<t)
      (hc : Conflict (t,(u:ℤ)-t) (r,(s:ℤ)-r)) : a ((r*r+s : ℕ)) ≠ a ((t*t+u : ℕ)) := by
    have hprev : (cell ((r*r+s : ℕ)),a ((r*r+s : ℕ))) ∈ fill ((t*t+u : ℕ)) :=
      (fill_entries _ _).mpr ⟨_,flat_lt_of_row hr hlt,rfl⟩
    apply greedy_allowed ((t*t+u : ℕ)) _ hprev
    simpa only [cell_flat hr, cell_flat ht] using hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply earlier hr ht hlt
    simpa only [Conflict,eq_comm] using hc
  · exact (earlier ht hr hgt hc).symm

theorem actual_left_injective {r t s : ℕ} (hr : s ≤ 2*r) (ht : s ≤ 2*t)
    (he : a ((r*r+s : ℕ)) = a ((t*t+s : ℕ))) : r=t := by
  have hneq {r t : ℕ} (hr : s ≤ 2*r) (ht : s ≤ 2*t) (h : r<t) :
      a ((r*r+s : ℕ)) ≠ a ((t*t+s : ℕ)) := by
    have hprev : (cell ((r*r+s : ℕ)),a ((r*r+s : ℕ))) ∈ fill ((t*t+s : ℕ)) :=
      (fill_entries _ _).mpr ⟨_,flat_lt_of_row hr h,rfl⟩
    apply greedy_allowed ((t*t+s : ℕ)) _ hprev
    rw [cell_flat hr, cell_flat ht]
    unfold Conflict
    right; right; right
    dsimp
    ring
  rcases lt_trichotomy r t with h | h | h
  · exact (hneq hr ht h he).elim
  · exact h
  · exact (hneq ht hr h he.symm).elim

theorem actual_left_rays (s : ℕ) (k : ℕ) : ∃ r, s ≤ 2*r ∧ a ((r*r+s : ℕ))=k := by
  apply left_ray_surjective (fun r s => a ((r*r+s : ℕ))) actual_left_injective ?_
  intro r s k hr h
  obtain ⟨j,hj,hk,hconf⟩ := previous_blocks h
  obtain ⟨t,u,ht,he⟩ := unflat j
  subst j
  refine ⟨t,u,ht,flat_before hr ht hj,hk,?_⟩
  rw [cell_flat hr, cell_flat ht] at hconf
  unfold Conflict at hconf
  rcases hconf with he | he | he | he
  · exact Or.inl he.symm
  · right; right; left; dsimp at he; omega
  · right; right; right; dsimp at he; omega
  · right; left; dsimp at he; omega

theorem actual_left_diagonals (s : ℤ) (hs : 0 ≤ s) :
    Set.BijOn (fun r : ℕ => V r (s-r)) {r : ℕ | |s-(r:ℤ)| ≤ r} Set.univ := by
  let u := s.toNat
  have hu : (u : ℤ) = s := Int.toNat_of_nonneg hs
  have hset (r : ℕ) : u ≤ 2*r ↔ |s-(r:ℤ)| ≤ r := by
    rw [abs_le,← hu]
    omega
  have hvalue (r : ℕ) : V r (s-r) = a ((r*r+u : ℕ)) := by
    unfold V
    congr 1
    have he : (r:ℤ)^2 + r + (s-r) = ((r*r+u : ℕ) : ℤ) := by
      rw [← hu]
      simp only [ Nat.cast_add, Nat.cast_mul]
      ring
    rw [he, Int.toNat_natCast]
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro r hr t ht h
    simp only [hvalue] at h
    exact actual_left_injective ((hset r).mpr hr) ((hset t).mpr ht) h
  · intro k _
    obtain ⟨r,hr,hk⟩ := actual_left_rays u k
    exact ⟨r,(hset r).mp hr,(hvalue r).trans hk⟩


theorem right_unique {r t q : ℕ} (hr : q ≤ 2*r) (ht : q ≤ 2*t)
    (he : a (r*r+(2*r-q)) = a (t*t+(2*t-q))) : r=t := by
  by_contra hne
  apply distinct_on_conflict (r:=r) (s:=2*r-q) (t:=t) (u:=2*t-q) ?_ ?_ hne ?_ he
  · omega
  · omega
  · right; right; left
    dsimp
    omega

theorem right_previous {r q k : ℕ} (hr : q ≤ 2*r) (h : k < a (r*r+(2*r-q))) :
    ∃ t u, u ≤ 2*t ∧ (t < r ∨ t=r ∧ q<u) ∧ a (t*t+(2*t-u))=k ∧
      (t=r ∨ u=q ∨ u+r=q+t ∨ u+2*r=q+2*t) := by
  let s := 2*r-q
  have hs : s ≤ 2*r := by dsimp [s]; omega
  obtain ⟨j,hj,hk,hconf⟩ := previous_blocks h
  obtain ⟨t,b,hb,he⟩ := unflat j
  subst j
  let u := 2*t-b
  have hvu : u ≤ 2*t := by dsimp [u]; omega
  have hu : 2*t-u=b := by dsimp [u]; omega
  have he : a (t*t+(2*t-u))=k := by simpa [hu] using hk
  have hord := flat_before hs (show b ≤ 2*t from hb) hj
  refine ⟨t,u,hvu,?_,he,?_⟩
  · dsimp [s,u] at *
    omega
  · rw [cell_flat hs,cell_flat (show b ≤ 2*t from hb)] at hconf
    unfold Conflict at hconf
    have hrb : (s:ℤ)-r = (r:ℤ)-q := by dsimp [s]; omega
    have htb : (b:ℤ)-t = (t:ℤ)-u := by dsimp [u]; omega
    rcases hconf with hn | hc | hd | ha
    · exact Or.inl hn.symm
    · right; right; left; dsimp at hc; rw [hrb,htb] at hc; omega
    · right; left; dsimp at hd; rw [hrb,htb] at hd; omega
    · right; right; right; dsimp at ha; rw [hrb,htb] at ha; omega

theorem actual_right_diagonals
    (blank : ∀ k B : ℕ, ∃ r ≥ B, ∀ u, u ≤ 2*r → a (r*r+(2*r-u)) ≠ k)
    (d : ℤ) (hd : d ≤ 0) :
    Set.BijOn (fun r : ℕ => V r (r+d)) {r : ℕ | |(r:ℤ)+d| ≤ r} Set.univ := by
  let q := (-d).toNat
  have hq : (q:ℤ) = -d := Int.toNat_of_nonneg (by omega)
  have hset (r : ℕ) : q ≤ 2*r ↔ |(r:ℤ)+d| ≤ r := by
    rw [abs_le]
    omega
  have hvalue (r : ℕ) (hr : q ≤ 2*r) : V r (r+d) = a (r*r+(2*r-q)) := by
    unfold V
    congr 1
    have he : (r:ℤ)^2+r+(r+d) = ((r*r+(2*r-q) : ℕ):ℤ) := by
      have hb : (↑(2*r-q : ℕ) : ℤ) = 2*(r:ℤ)-q := by omega
      simp only [Nat.cast_add,Nat.cast_mul,hb]
      rw [hq]
      ring
    rw [he,Int.toNat_natCast]
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro r hr t ht he
    have hr' := (hset r).mpr hr
    have ht' := (hset t).mpr ht
    change V r (r+d) = V t (t+d) at he
    rw [hvalue r hr',hvalue t ht'] at he
    exact right_unique hr' ht' he
  · intro k _
    obtain ⟨r,hr,hk⟩ := right_ray_surjective (fun r q => a (r*r+(2*r-q))) right_unique right_previous blank q k
    exact ⟨r,(hset r).mp hr,(hvalue r hr).trans hk⟩

end Diag


namespace DiagPacking

open Finset

private theorem strictMono_above_index {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    (j : Fin n) : j.val ≤ f j := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := hf (show i.castSucc < i.succ from i.castSucc_lt_succ)
      simpa using Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

theorem prefix_sum_with_excess (x : ℕ → ℕ) (hx : Function.Injective x) (n : ℕ) :
    (∑ i ∈ range n, i) + (∑ i ∈ range n, (x i - n)) ≤ ∑ i ∈ range n, x i := by
  let s := (range n).image x
  have hcard : s.card = n := by
    simp [s, Finset.card_image_of_injective _ hx]
  let e := s.orderEmbOfFin hcard
  have hsum (f : ℕ → ℕ) : (∑ j : Fin n, f (e j)) = ∑ i ∈ range n, f (x i) := by
    calc
      (∑ j : Fin n, f (e j)) = ∑ j ∈ Finset.univ.image e, f j := by
        rw [Finset.sum_image]
        exact e.injective.injOn
      _ = ∑ j ∈ s, f j := by rw [Finset.image_orderEmbOfFin_univ]
      _ = ∑ i ∈ range n, f (x i) := Finset.sum_image hx.injOn
  have hidx : (∑ j : Fin n, j.val) = ∑ i ∈ range n, i := by
    simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n)
  have hId : (∑ j : Fin n, e j) = ∑ i ∈ range n, x i := hsum (fun j => j)
  rw [← hidx, ← hsum (fun j => j-n), ← hId, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hj := strictMono_above_index e.strictMono j
  have hjn := j.isLt
  change j.val + (e j-n) ≤ e j
  omega

theorem prefix_excess_bound (B : ℕ) (u v : ℕ → ℕ) (hu : Function.Injective u)
    (hv : Function.Injective v) (hrow : ∀ i, u i + v i = 2*(B+i)) (n : ℕ) :
    (∑ i ∈ range n, ((u i-n)+(v i-n))) ≤ 2*B*n := by
  have hU := prefix_sum_with_excess u hu n
  have hV := prefix_sum_with_excess v hv n
  have hsum : (∑ i ∈ range n, u i) + (∑ i ∈ range n, v i) =
      2*B*n + 2*(∑ i ∈ range n, i) := by
    rw [← sum_add_distrib]
    simp only [hrow, mul_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
    rw [← mul_sum]
    ring
  rw [sum_add_distrib]
  omega

theorem no_full_rows (B : ℕ) (c : ℕ → ℤ) (u v : ℕ → ℕ)
    (hc : Function.Injective c) (hu : Function.Injective u) (hv : Function.Injective v)
    (hU : ∀ i, (u i : ℤ) = (B : ℤ)+i+c i)
    (hV : ∀ i, (v i : ℤ) = (B : ℤ)+i-c i) : False := by
  let L := 64*(B+1)
  have hL : 0 < L := by omega
  let inside (i : ℕ) : Prop := -(2*(L:ℤ)) < c i ∧ c i < 2*(L:ℤ)
  classical
  let good := (range (16*L)).filter inside
  let bad := (range (16*L)).filter (fun i => ¬ inside i)
  let block (k : ℕ) := (Ico (k*L) ((k+1)*L)).filter (fun i => ¬ inside i)
  have hrow (i : ℕ) : u i + v i = 2*(B+i) := by
    have hu' := hU i
    have hv' := hV i
    omega
  have hblock (k : ℕ) (hk : k < 16) : (block k).card ≤ 32*B := by
    let n := (k+1)*L
    have hbsub : block k ⊆ range n := by
      intro i hi
      have hip := (mem_Ico.mp (mem_filter.mp hi).1).2
      exact mem_range.mpr hip
    have hlarge (i : ℕ) (hi : i ∈ block k) : L ≤ (u i-n)+(v i-n) := by
      have hp := (mem_Ico.mp (mem_filter.mp hi).1).1
      have hc' : ¬ inside i := (mem_filter.mp hi).2
      have hu' := hU i
      have hv' := hV i
      dsimp only [inside] at hc'
      have hn : n = k*L+L := by simp [n, add_mul]
      omega
    have hex := prefix_excess_bound B u v hu hv hrow n
    have hcount : (block k).card*L ≤ 2*B*n := by
      calc
        (block k).card*L = ∑ _ ∈ block k, L := by simp
        _ ≤ ∑ i ∈ block k, ((u i-n)+(v i-n)) := sum_le_sum hlarge
        _ ≤ ∑ i ∈ range n, ((u i-n)+(v i-n)) :=
          sum_le_sum_of_subset_of_nonneg hbsub (fun _ _ _ => Nat.zero_le _)
        _ ≤ _ := hex
    have hb := (Nat.le_of_mul_le_mul_right (by simpa [n, mul_assoc] using hcount) hL :
      (block k).card ≤ 2*B*(k+1))
    exact hb.trans (by
      have hh : k+1 ≤ 16 := by omega
      calc
        2*B*(k+1) ≤ 2*B*16 := Nat.mul_le_mul_left _ hh
        _ = 32*B := by ring)
  have hbadsub : bad ⊆ (range 16).biUnion block := by
    intro i hi
    have him : i < 16*L := mem_range.mp (mem_filter.mp hi).1
    have hin : ¬ inside i := (mem_filter.mp hi).2
    have hik : i/L < 16 := (Nat.div_lt_iff_lt_mul hL).mpr him
    apply mem_biUnion.mpr
    refine ⟨i/L, mem_range.mpr hik, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩, hin⟩⟩
    · exact Nat.div_mul_le_self _ _
    · have hd := Nat.mod_add_div i L
      have hr := Nat.mod_lt i hL
      rw [add_mul]
      rw [mul_comm L (i/L)] at hd
      omega
  have hbad : bad.card ≤ 512*B := by
    calc
      bad.card ≤ ((range 16).biUnion block).card := card_le_card hbadsub
      _ ≤ ∑ k ∈ range 16, (block k).card := card_biUnion_le
      _ ≤ ∑ _k ∈ range 16, 32*B := sum_le_sum (fun k hk => hblock k (mem_range.mp hk))
      _ = 512*B := by simp; ring
  have hgoodim : good.image c ⊆ Icc (-(2*(L:ℤ))) (2*(L:ℤ)-1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hin : inside i := (mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hgood : good.card ≤ 4*L := by
    rw [← card_image_of_injective _ hc]
    calc
      (good.image c).card ≤ (Icc (-(2*(L:ℤ))) (2*(L:ℤ)-1)).card := card_le_card hgoodim
      _ = 4*L := by rw [Int.card_Icc]; omega
  have hsplit : good.card + bad.card = 16*L := by
    simpa only [good,bad,card_range] using
      ((range (16*L)).card_filter_add_card_filter_not inside)
  dsimp only [L] at *
  omega

end DiagPacking


namespace Diag

open OMA.S_oeis_a286297

theorem blank_rows (k B : ℕ) : ∃ r ≥ B, ∀ u, u ≤ 2*r → a (r*r+(2*r-u)) ≠ k := by
  classical
  by_contra! hn
  choose v hvalid hcolor using fun i : ℕ => hn (B+i) (by omega)
  let u (i : ℕ) : ℕ := 2*(B+i)-v i
  let c (i : ℕ) : ℤ := (u i : ℤ)-(B+i : ℕ)
  have hv (i : ℕ) : v i ≤ 2*(B+i) := hvalid i
  have hu (i : ℕ) : (u i) ≤ 2*(B+i) := by dsimp [u]; omega
  have ha (i : ℕ) : a (((B+i)*(B+i)+(u i) : ℕ))=k := hcolor i
  have hu_eq (i : ℕ) : (u i:ℤ) = (B:ℤ)+i+c i := by
    simp only [c,Nat.cast_add]
    omega
  have hv_eq (i : ℕ) : (v i:ℤ) = (B:ℤ)+i-c i := by
    have hv' := hv i
    simp only [c,u,Nat.cast_add,Nat.cast_sub hv',Nat.cast_mul,Nat.cast_ofNat]
    omega
  have unique_of_conflict {i j : ℕ}
      (hc : Conflict (B+i,c i) (B+j,c j)) : i=j := by
    by_contra hne
    exact distinct_on_conflict (hu i) (hu j) (by omega) hc ((ha i).trans (ha j).symm)
  apply DiagPacking.no_full_rows B c u v ?_ ?_ ?_ hu_eq hv_eq
  · intro i j he
    exact unique_of_conflict (Or.inr (Or.inl he))
  · intro i j he
    apply unique_of_conflict
    right; right; right
    dsimp
    have h := congrArg (fun x : ℕ => (x:ℤ)) he
    rw [hu_eq,hu_eq] at h
    omega
  · intro i j he
    apply unique_of_conflict
    right; right; left
    dsimp
    have h := congrArg (fun x : ℕ => (x:ℤ)) he
    rw [hv_eq,hv_eq] at h
    omega

end Diag

/- The zero stream and the finite prefix obstruction. -/
open Finset OMA.S_oeis_a286297 Diag

lemma row_inj_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) :
    Function.Injective r := by
  have h (s t : ℕ) (he : r s=r t) (hl : s < t) : False := by
    have hm := (fill_entries (r t*r t+t) (cell (r s*r s+s),a (r s*r s+s))).mpr
      ⟨r s*r s+s,by rw [he]; omega,rfl⟩
    apply greedy_allowed _ _ hm _ ((hr s).2.trans (hr t).2.symm)
    rw [cell_flat (hr s).1,cell_flat (hr t).1]
    exact Or.inl he.symm
  intro s t he
  rcases lt_trichotomy s t with hl|hl|hl
  · exact (h s t he hl).elim
  · exact hl
  · exact (h t s he.symm hl).elim

lemma projection_inj_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (s t : ℕ)
    (h : s+r t=t+r s ∨ s+2*r t=t+2*r s) : s=t := by
  by_contra hn
  have he := (hr s).2.trans (hr t).2.symm
  apply distinct_on_conflict (hr s).1 (hr t).1 (by omega) _ he
  unfold Conflict
  dsimp
  omega

lemma earlier_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (n s : ℕ) (hs : s ≤ 2*n) (hne : n < r s) (hlo : v ≤ a (n*n+s)) :
    ∃ t, (r t < n ∨ r t=n ∧ t < s) ∧
      (r t=n ∨ t+n=s+r t ∨ t+2*n=s+2*r t) := by
  have h : v < a (n*n+s) := by
    by_contra! hn
    have he := actual_left_injective (hr s).1 hs
      ((hr s).2.trans (show v=a (n*n+s) by omega))
    exact hne.ne' he
  obtain ⟨i,hi,hz,hconf⟩ := previous_blocks h
  obtain ⟨m,t,hmt,he⟩ := unflat i
  subst i
  have he' := actual_left_injective (hr t).1 hmt ((hr t).2.trans hz.symm)
  subst m
  refine ⟨t,flat_before hs hmt hi,?_⟩
  rw [cell_flat hs,cell_flat hmt] at hconf
  unfold Conflict at hconf
  dsimp at hconf
  have hst : t ≠ s := by
    intro hts
    subst t
    have := flat_before hs hmt hi
    omega
  omega


open scoped Classical

lemma earlier_zero_Q (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (n s : ℕ) (hs : s ≤ 2*n) (hne : n < r s) :
    ∃ t, (r t < n ∨ r t=n ∧ t < s) ∧
      (r t=n ∨ t+n=s+r t ∨ t+2*n=s+2*r t) := by
  exact earlier_Y r hr n s hs hne (Nat.zero_le _)

lemma unbounded_drop_Q {r : ℕ → ℕ} (ri : Function.Injective r)
    (gaps : ∀ B, ∃ m ≥ B, ∀ s, r s ≠ m) (j : ℕ) : ∃ s, s+j < r s := by
  have gaps' (n : ℕ) :
      ∃ S : Finset ℕ, S.card=n ∧ ∀ m ∈ S, ∀ s, r s ≠ m := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨S,hs,hS⟩ := ih
      obtain ⟨m,hm,h⟩ := gaps (S.sup id + 1)
      have hm' : m ∉ S := by
        intro he
        have h' : m ≤ S.sup id := le_sup (f:=id) he
        omega
      refine ⟨insert m S,by rw [card_insert_of_notMem hm',hs],?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact h
      · exact hS t ht
  obtain ⟨S,hs,hS⟩ := gaps' (j+1)
  let N := S.sup id+1
  by_contra! h
  have dis : Disjoint ((range N).image r) S := by
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨s,_,rfl⟩ := mem_image.mp ht
    exact hS _ ht' s rfl
  have sub : (range N).image r ∪ S ⊆ range (N+j) := by
    intro t ht
    apply mem_range.mpr
    rcases mem_union.mp ht with h₁|h₂
    · obtain ⟨s,hs',rfl⟩ := mem_image.mp h₁
      have := h s
      have := mem_range.mp hs'
      omega
    · have h' : t ≤ S.sup id := le_sup (f:=id) h₂
      dsimp [N]
      omega
  have hcard := card_le_card sub
  rw [card_range, card_union_of_disjoint dis,card_image_of_injective _ ri,
    card_range,hs] at hcard
  omega

/-- A zero strictly to the left of column -j forces an earlier zero in
column -j. Consider the previous cell on the same diagonal. A blocker of
that cell must already be in column -j or farther left. -/
lemma earlier_column_Q (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (j s : ℕ) (hs : s+j < r s) : ∃ t, r t < r s ∧ r t=t+j := by
  suffices ∀ m s, r s=m → s+j < m → ∃ t, r t < m ∧ r t=t+j by
    exact this _ s rfl hs
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k hk h
    obtain ⟨t,ht,ht'⟩ := earlier_zero_Q r hr (m-1) k (by omega) (by omega)
    have hlt : r t < m := by omega
    have hle : t+j ≤ r t := by omega
    rcases hle.eq_or_lt with he|he
    · exact ⟨t,hlt,he.symm⟩
    obtain ⟨w,hw,hw'⟩ := ih _ hlt t rfl he
    exact ⟨w,hw.trans hlt,hw'⟩

lemma nonpositive_Q (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ j, r (u j)=u j+j := by
  have gaps (B : ℕ) : ∃ m ≥ B, ∀ s, r s ≠ m := by
    obtain ⟨m,hm,h⟩ := blank_rows 0 B
    refine ⟨m,hm,?_⟩
    intro s he
    subst m
    have hh := (hr s).1
    have hn := h (2*r s-s) (by omega)
    rw [show 2*r s-(2*r s-s)=s by omega] at hn
    exact hn (hr s).2
  have h (j : ℕ) : ∃ t, r t=t+j := by
    obtain ⟨s,hs⟩ := unbounded_drop_Q (row_inj_Y r hr) gaps j
    obtain ⟨t,_,ht⟩ := earlier_column_Q r hr j s hs
    exact ⟨t,ht⟩
  choose u hu using h
  refine ⟨u,strictMono_nat_of_lt_succ ?_,hu⟩
  intro j
  obtain ⟨t,ht,he⟩ := earlier_column_Q r hr j (u (j+1)) (by rw [hu]; omega)
  have h₁ := hu j
  have h₂ := hu (j+1)
  have h₃ := projection_inj_Y r hr t (u j) (Or.inl (by omega))
  subst t
  by_contra! h₄
  have h₅ : u j=u (j+1) := by omega
  rw [h₅] at h₁
  omega

/-- The number of entries of a strictly increasing stream below a cutoff. -/
lemma count_stream_Q (f : ℕ → ℕ) (hf : StrictMono f) :
    ∃ U : ℕ → ℕ, ∀ n i, i < U n ↔ f i < n := by
  have h (n : ℕ) : ∃ j, n ≤ f j := ⟨n,hf.id_le n⟩
  refine ⟨fun n => Nat.find (h n),fun n i => ?_⟩
  constructor
  · intro hi
    exact Nat.lt_of_not_ge (Nat.find_min (h n) hi)
  · intro hi
    by_contra! hle
    exact (hi.not_ge ((Nat.find_spec (h n)).trans (hf.monotone hle)))

lemma count_unit_Q {f U : ℕ → ℕ} (h : ∀ n i, i < U n ↔ f i < n)
    (hf : StrictMono f) (n : ℕ) :
    U n ≤ U (n+1) ∧ U (n+1) ≤ U n+1 ∧
    (U n < U (n+1) ↔ ∃ i, f i=n) := by
  have lo : n ≤ f (U n) := by have := h n (U n); omega
  have lo' : n+1 ≤ f (U (n+1)) := by have := h (n+1) (U (n+1)); omega
  have hi := h (n+1) (U n)
  have h₀ := h n (U (n+1))
  have h₁ := h (n+1) (U n + 1)
  have h₂ : f (U n) < f (U n + 1) := hf (by omega)
  refine ⟨by omega,by omega,?_⟩
  constructor
  · intro hlt
    exact ⟨U n,by omega⟩
  · rintro ⟨i,hi'⟩
    have := h n i
    have := h (n+1) i
    omega

lemma prefix_indicator_Q (B k : ℕ) (hk : k ≤ B) :
    (∑ t ∈ range B, if k < t+1 then (1:ℕ) else 0) + k = B := by
  induction B, hk using Nat.le_induction with
  | base =>
    have hz : ∑ t ∈ range k, (if k < t+1 then (1:ℕ) else 0) = 0 := by
      apply sum_eq_zero
      intro t ht
      rw [if_neg (by have := mem_range.mp ht; omega)]
    omega
  | succ B h ih =>
    rw [sum_range_succ, if_pos (by omega)]
    omega

lemma layers_Q {f U : ℕ → ℕ} (h : ∀ n i, i < U n ↔ f i < n)
    (hf : StrictMono f) (B n : ℕ) (hb : f n ≤ B) :
    (∑ t ∈ range B, min n (U (t+1))) + (∑ i ∈ range n, f i) = n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := (hf.monotone (by omega : n ≤ n+1)).trans hb
    have he (t : ℕ) : min (n+1) (U (t+1)) =
        min n (U (t+1)) + if f n < t+1 then 1 else 0 := by
      have := h (t+1) n
      split <;> omega
    simp_rw [he]
    rw [sum_add_distrib, sum_range_succ (f:=f), Nat.succ_mul]
    have := prefix_indicator_Q B (f n) hn
    have := ih hn
    omega

/-- Choose the lengths of the two prefixes constituting the first n terms of
a sorted merge, without committing to a tie-breaking order in the merge. -/
lemma cut_merge_Q {l v L V : ℕ → ℕ}
    (hl : ∀ n i, i < L n ↔ l i < n) (hv : ∀ n i, i < V n ↔ v i < n)
    (n : ℕ) : ∃ b d : ℕ, b+d=n ∧ ∀ t,
      min n (L t + V t) = min b (L t) + min d (V t) := by
  induction n with
  | zero => exact ⟨0,0,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨b,d,he,h⟩ := ih
    rcases le_total (l b) (v d) with hlt|hlt
    · refine ⟨b+1,d,by omega,fun t => ?_⟩
      have h₀ := h t
      have h₁ := hl t b
      have h₂ := hv t d
      omega
    · refine ⟨b,d+1,by omega,fun t => ?_⟩
      have h₀ := h t
      have h₁ := hl t b
      have h₂ := hv t d
      omega

lemma sum_bounded_head_Q (f g : ℕ → ℕ) (H B : ℕ) (hh : H ≤ B)
    (h : ∀ t, H ≤ t → f t ≤ g t) :
    (∑ t ∈ range B, f t) ≤ (∑ t ∈ range B, g t) + ∑ t ∈ range H, f t := by
  induction B,hh using Nat.le_induction with
  | base => omega
  | succ B hb ih =>
    rw [sum_range_succ, sum_range_succ g]
    have := h B hb
    omega

lemma crowded_sum_Q {u l v U L V : ℕ → ℕ}
    (hu : ∀ n i, i < U n ↔ u i < n)
    (hl : ∀ n i, i < L n ↔ l i < n)
    (hv : ∀ n i, i < V n ↔ v i < n)
    (u' : StrictMono u) (l' : StrictMono l) (v' : StrictMono v)
    (H : ℕ) (hh : ∀ t, H ≤ t → U t ≤ L t + V t) (n : ℕ) :
    ∃ b d, b+d=n ∧
      (∑ i ∈ range b, l i) + (∑ i ∈ range d, v i) ≤
        (∑ i ∈ range n, u i) + ∑ t ∈ range H, U (t+1) := by
  obtain ⟨b,d,he,h⟩ := cut_merge_Q hl hv n
  let B := H+u n+l b+v d
  have ha := sum_bounded_head_Q (fun t => min n (U (t+1)))
      (fun t => min b (L (t+1)) + min d (V (t+1))) H B
      (by dsimp [B]; omega) (by
        intro t ht
        rw [← h]
        exact min_le_min le_rfl (hh (t+1) (by omega)))
  rw [sum_add_distrib] at ha
  have h₀ := layers_Q hu u' B n (by dsimp [B]; omega)
  have h₁ := layers_Q hl l' B b (by dsimp [B]; omega)
  have h₂ := layers_Q hv v' B d (by dsimp [B]; omega)
  have h₃ : b*B+d*B=n*B := by rw [← Nat.add_mul,he]
  have h₄ : (∑ t ∈ range H, min n (U (t+1))) ≤ ∑ t ∈ range H, U (t+1) :=
    sum_le_sum fun _ _ => min_le_right _ _
  exact ⟨b,d,he,by omega⟩

lemma sparse_sum_Q {u l v U L V : ℕ → ℕ}
    (hu : ∀ n i, i < U n ↔ u i < n)
    (hl : ∀ n i, i < L n ↔ l i < n)
    (hv : ∀ n i, i < V n ↔ v i < n)
    (u' : StrictMono u) (l' : StrictMono l) (v' : StrictMono v)
    (H : ℕ) (hh : ∀ t, H ≤ t → L t + V t < U t) (b d : ℕ) :
    (∑ i ∈ range (b+d+1), u i) ≤
      (∑ i ∈ range b, l i) + (∑ i ∈ range d, v i) +
      ∑ t ∈ range H, (L (t+1)+V (t+1)+1) := by
  let B := H+u (b+d+1)+l b+v d
  have ha := sum_bounded_head_Q
      (fun t => min b (L (t+1)) + min d (V (t+1)) + 1)
      (fun t => min (b+d+1) (U (t+1))) H B (by dsimp [B]; omega) (by
        intro t ht
        have := hh (t+1) (by omega)
        omega)
  rw [sum_add_distrib, sum_add_distrib] at ha
  have h₀ := layers_Q hu u' B (b+d+1) (by dsimp [B]; omega)
  have h₁ := layers_Q hl l' B b (by dsimp [B]; omega)
  have h₂ := layers_Q hv v' B d (by dsimp [B]; omega)
  have h₃ : b*B+d*B+B=(b+d+1)*B := by ring
  have h₄ : (∑ t ∈ range H, (min b (L (t+1)) + min d (V (t+1)) + 1)) ≤
      ∑ t ∈ range H, (L (t+1)+V (t+1)+1) := sum_le_sum fun _ _ => by omega
  have : (∑ _t ∈ range B, (1:ℕ)) = B := by simp
  omega

lemma twice_tri_Q (n : ℕ) : 2*(∑ i ∈ range n, i)+n=n*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    nlinarith

lemma stream_cost_Q (u : ℕ → ℕ) (n k : ℕ) :
    2*(∑ i ∈ range n, (u i+k*(i+1))) =
      2*(∑ i ∈ range n, u i) + k*n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ u]
    nlinarith

/-- Once all but a bounded initial part is covered, the difference of the
counts is monotone. Either the merge is eventually crowded or the two streams
must eventually be disjoint. -/
lemma stream_cases_Q {u l v U L V : ℕ → ℕ}
    (hu : ∀ n i, i < U n ↔ u i < n) (hl : ∀ n i, i < L n ↔ l i < n)
    (hv : ∀ n i, i < V n ↔ v i < n)
    (u' : StrictMono u) (l' : StrictMono l) (v' : StrictMono v)
    (H : ℕ)
    (cover : ∀ t, H ≤ t → (∃ i, u i=t) → (∃ i, l i=t) ∨ ∃ i, v i=t) :
    (∃ B, ∀ t, B ≤ t → U t ≤ L t+V t) ∨
    (∃ B, (∀ t, B ≤ t → L t+V t < U t) ∧ ∀ i j, B ≤ i → v i ≠ l j) := by
  have h (n : ℕ) (hn : H ≤ n) :
      U (n+1)+L n+V n ≤ U n+L (n+1)+V (n+1) := by
    obtain ⟨h₁,h₂,h₃⟩ := count_unit_Q hu u' n
    obtain ⟨h₄,_,h₅⟩ := count_unit_Q hl l' n
    obtain ⟨h₆,_,h₇⟩ := count_unit_Q hv v' n
    by_cases he : U n < U (n+1)
    · rcases cover n hn (h₃.mp he) with hm|hm
      · have := h₅.mpr hm
        omega
      · have := h₇.mpr hm
        omega
    omega
  have mono (n t : ℕ) (hn : H ≤ n) (ht : n ≤ t) :
      U t + L n + V n ≤ U n + L t + V t := by
    induction t,ht using Nat.le_induction with
    | base => omega
    | succ t ht ih =>
      have := h t (by omega)
      omega
  by_cases big : ∃ n, H ≤ n ∧ U n ≤ L n + V n
  · obtain ⟨n,hn,he⟩ := big
    exact Or.inl ⟨n,fun t ht => by have := mono n t hn ht; omega⟩
  have pos (t : ℕ) (ht : H ≤ t) : L t+V t < U t :=
    Nat.lt_of_not_ge fun he => big ⟨t,ht,he⟩
  classical
  have hex : ∃ k, ∃ t, H ≤ t ∧ U t = L t + V t + k :=
    ⟨U H - (L H + V H), H,le_rfl,by have := pos H le_rfl; omega⟩
  obtain ⟨B,hB,hb⟩ := Nat.find_spec hex
  refine Or.inr ⟨B,fun t ht => pos t (by omega),?_⟩
  intro i j hi he
  have ht : B ≤ v i := hi.trans (v'.id_le i)
  have ha := mono B (v i) hB ht
  have h₁ := (count_unit_Q hu u' (v i)).2.1
  have h₂ := (count_unit_Q hl l' (v i)).2.2.mpr ⟨j,he.symm⟩
  have h₃ := (count_unit_Q hv v' (v i)).2.2.mpr ⟨i,rfl⟩
  have h₄ := pos (v i+1) (by omega)
  let k := U (v i+1)-(L (v i+1)+V (v i+1))
  have he' : U (v i+1) = L (v i+1)+V (v i+1)+k := by dsimp [k]; omega
  have h₅ : Nat.find hex ≤ k := Nat.find_min' hex ⟨v i+1,by omega,he'⟩
  omega

lemma stream_gap_Q {u : ℕ → ℕ} (u' : StrictMono u)
    {a b : ℕ} (h : a ≤ b) : u a+b ≤ u b+a := by
  induction b,h using Nat.le_induction with
  | base => omega
  | succ b h ih => have := u' (by omega : b < b+1); omega

/-- B in the previous lemma rules out coincidences between v and l late
enough. The gap from v(i) to v(i+1) is h+2 with h=u(i+1)-u(i) ≥ 1.
At most h terms of l fit strictly between them, since their spacing is two
or more. -/
lemma disjoint_bound_Q (u L : ℕ → ℕ) (u' : StrictMono u)
    (hl : ∀ n i, i < L n ↔ u i+1*(i+1) < n)
    (B : ℕ) (dis : ∀ i j, B ≤ i → u i+2*(i+1) ≠ u j+1*(j+1)) :
    ∃ C : ℕ, ∀ i j, j < u i+C ∨ 2*i < u j+C := by
  let v (i : ℕ) := u i+2*(i+1)
  let A (i : ℕ) := L (v i)
  have h (i : ℕ) (hi : B ≤ i) : A (i+1)+u i ≤ A i+u (i+1) := by
    let k := A i + u (i+1) - u i
    have h₀ : u i < u (i+1) := u' (by omega)
    have hk : A i ≤ k := by dsimp [k]; omega
    have h₁ : ¬ A i < L (v i) := lt_irrefl _
    have h₂ := (hl _ _).not.mp h₁
    have h₃ := dis i (A i) hi
    have h₄ := stream_gap_Q u' hk
    have h₅ : ¬ k < L (v (i+1)) := by
      rw [hl]
      dsimp [v,k] at *
      omega
    change L (v (i+1))+u i ≤ A i+u (i+1)
    dsimp [k] at h₅
    omega
  have h' (i : ℕ) : A i ≤ u i+A B := by
    rcases le_total B i with hi|hi
    · induction i,hi using Nat.le_induction with
      | base => omega
      | succ i hi ih => have := h i hi; omega
    · by_contra! hn
      have h₁ : A B < L (v i) := by change A B < A i; omega
      have h₂ := (hl _ _).mp h₁
      have h₃ : ¬ A B < L (v B) := lt_irrefl _
      have h₄ := (hl _ _).not.mp h₃
      have h₅ := u'.monotone hi
      dsimp [v] at h₂ h₄
      omega
  refine ⟨A B+1,fun i j => ?_⟩
  by_cases hj : j < u i + A B + 1
  · exact Or.inl hj
  right
  have h₁ := h' i
  have h₂ : ¬ u i+A B < L (v i) := by change ¬ u i+A B < A i; omega
  have h₃ := (hl _ _).not.mp h₂
  have h₄ := u'.monotone (by omega : u i+A B ≤ j)
  dsimp [v] at h₃
  omega

lemma count_below_Q (m n : ℕ) : (∑ i ∈ range n, if i < m then (1:ℕ) else 0) ≤ m := by
  have h : (range n).filter (fun i => i < m) ⊆ range m :=
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  rw [← sum_filter]
  simpa using card_le_card h

lemma rectangle_Q (u : ℕ → ℕ) (C : ℕ)
    (h : ∀ i j, j < u i+C ∨ 2*i < u j+C) (n m : ℕ) :
    4*n*m ≤ 2*(2*∑ i ∈ range n, u i) + (2*∑ j ∈ range m, u j)
      + 4*(C+1)*(n+m) := by
  let a (i j : ℕ) := if j < u i+C then (1:ℕ) else 0
  let b (j i : ℕ) := if i < (u j+C+1)/2 then (1:ℕ) else 0
  have ha : (∑ i ∈ range n, ∑ j ∈ range m, a i j) ≤
      (∑ i ∈ range n, u i)+n*C := by
    have := sum_le_sum (s:=range n) (fun i _ => count_below_Q (u i+C) m)
    simpa [a,sum_add_distrib] using this
  have hb : 2*(∑ j ∈ range m, ∑ i ∈ range n, b j i) ≤
      (∑ j ∈ range m, u j) + m*(C+1) := by
    have h₁ (j : ℕ) : 2*(∑ i ∈ range n, b j i) ≤ u j+(C+1) := by
      have h₂ := count_below_Q ((u j+C+1)/2) n
      dsimp [b]
      omega
    have := sum_le_sum (s:=range m) (fun j _ => h₁ j)
    rw [mul_sum]
    simpa [sum_add_distrib] using this
  have hc : (∑ _i ∈ range n, ∑ _j ∈ range m, (1:ℕ)) ≤
      ∑ i ∈ range n, ∑ j ∈ range m, (a i j+b j i) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have := h i j
    dsimp [a,b]
    split <;> split <;> omega
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at hc
  rw [sum_comm (s:=range n) (t:=range m) (f:=fun i j => b j i)] at hc
  nlinarith

/-- Lower bound for the sum of distinct natural numbers. -/
lemma set_low_Q (S : Finset ℕ) (N : ℕ) (hN : S.card=N) :
    (∑ i ∈ range N, i) ≤ ∑ i ∈ S, i := by
  let A := range N
  have h : (A \ S).card = (S \ A).card := by
    rw [card_sdiff_comm]
    simp [A,hN]
  have h₁ : (∑ i ∈ A \ S, i) ≤ ∑ _i ∈ A \ S, N := by
    apply sum_le_sum
    intro i hi
    exact (mem_range.mp (mem_sdiff.mp hi).1).le
  have h₂ : (∑ _i ∈ S \ A, N) ≤ ∑ i ∈ S \ A, i := by
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun hl => (mem_sdiff.mp hi).2 (mem_range.mpr hl)
  simp only [sum_const,smul_eq_mul,h] at h₁ h₂
  have h₃ := sum_sdiff (inter_subset_left (s₁:=A) (s₂:=S)) (f:=fun i => i)
  have h₄ := sum_sdiff (inter_subset_right (s₁:=A) (s₂:=S)) (f:=fun i => i)
  have ha : A \ (A ∩ S) = A \ S := by ext; simp
  have hb : S \ (A ∩ S) = S \ A := by ext; simp
  rw [ha] at h₃
  rw [hb] at h₄
  change (∑ i ∈ A, i) ≤ _
  omega

/-- Every position outside the u-stream is the larger endpoint of a pair
of positive even difference. Its partner is g s, and all partners and all
positive differences are separately distinct. -/
lemma packing_Q (u g : ℕ → ℕ) (u' : StrictMono u) (gi : Function.Injective g)
    (hg : ∀ i, g (u i) ≤ u i+2*i)
    (hpos : ∀ s, (¬ ∃ i, u i=s) → ∃ d : ℕ, g s+2*(d+1)=s)
    (huniq : ∀ s t, s+g t=t+g s → g s < s → s=t)
    (M K : ℕ) : ∃ N : ℕ,
      2*(∑ i ∈ range M, u i) + 2*(∑ i ∈ range (N+K), i) + 2*N*(N+1) ≤
      2*(∑ i ∈ range (N+M), i) + 2*(∑ i ∈ range K, u i) + 4*(∑ i ∈ range K, i) := by
  let A (k : ℕ) := (range k).image u
  have hA (k : ℕ) : (A k).card=k := by simp [A,card_image_of_injective _ u'.injective]
  have hsub : A M ⊆ range (u M) := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem_range.mpr (u' (mem_range.mp hi))
  let R := range (u M) \ A M
  let N := R.card
  have hcut : N+M=u M := by
    dsimp [N,R]
    rw [card_sdiff_of_subset hsub,card_range,hA]
    exact Nat.sub_add_cancel (u'.id_le M)
  have hout (s : ℕ) (hs : s ∈ R) : ¬ ∃ i, u i=s := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hs
    rintro ⟨i,rfl⟩
    exact hn (mem_image.mpr ⟨i,mem_range.mpr ((u'.lt_iff_lt).mp (mem_range.mp hi)),rfl⟩)
  let d (s : ℕ) := (s-g s)/2-1
  have hd (s : ℕ) (hs : s ∈ R) : g s + 2*(d s+1)=s := by
    obtain ⟨e,he⟩ := hpos s (hout s hs)
    dsimp [d]
    omega
  have hd' : Set.InjOn d ↑R := by
    intro s hs t ht he
    have := hd s hs
    have := hd t ht
    exact huniq s t (by omega) (by omega)
  have hsmall := set_low_Q (R.image d) N (card_image_iff.mpr hd')
  rw [sum_image hd'] at hsmall
  have hsum₁ : (∑ s ∈ R, g s) + N*(N+1) ≤ ∑ s ∈ R, s := by
    have he := sum_congr (s₁:=R) rfl (fun s hs => hd s hs)
    rw [sum_add_distrib,← mul_sum,sum_add_distrib] at he
    simp only [sum_const,smul_eq_mul,mul_one] at he
    have := twice_tri_Q N
    change (∑ s ∈ R, g s) + 2*((∑ s ∈ R, d s)+N) = _ at he
    nlinarith
  have dis : Disjoint R (A K) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨i,_,he⟩ := mem_image.mp ht
    exact hout s hs ⟨i,he⟩
  have hsmall' := set_low_Q ((R ∪ A K).image g) (N+K) (by
    rw [card_image_of_injective _ gi,card_union_of_disjoint dis,hA])
  rw [sum_image gi.injOn, sum_union dis, show A K = (range K).image u from rfl,
      sum_image u'.injective.injOn] at hsmall'
  have hsum₂ : (∑ i ∈ range K, g (u i)) ≤ (∑ i ∈ range K, u i)+2*(∑ i ∈ range K, i) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => hg _
  have hsum₃ := sum_sdiff hsub (f:=fun i => i)
  change (∑ s ∈ R, s) + (∑ i ∈ (range M).image u, i) = _ at hsum₃
  rw [sum_image u'.injective.injOn,← hcut] at hsum₃
  refine ⟨N,?_⟩
  rw [Nat.mul_assoc 2 N]
  omega

/-- Prepending C artificial terms translates both real coordinates by C.
This removes the offset in the shifts induced by the missing column C+1. -/
lemma shifted_Q (r a₀ : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (ha : StrictMono a₀) (he : ∀ i, r (a₀ i)=a₀ i+i) (C : ℕ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      (∀ j, u (j+C)=a₀ j+C) ∧ (∀ i, i < C → u i=i) ∧
      ∀ M K, ∃ N : ℕ,
      2*(∑ i ∈ range M, u i) + 2*(∑ i ∈ range (N+K), i) + 2*N*(N+1) ≤
      2*(∑ i ∈ range (N+M), i) + 2*(∑ i ∈ range K, u i) + 4*(∑ i ∈ range K, i) := by
  let u (i : ℕ) := if i < C then i else a₀ (i-C)+C
  let g (s : ℕ) := if s < C then s else 2*r (s-C)-(s-C)+C
  have hu (i : ℕ) : u (i+C)=a₀ i+C := by simp [u]
  have hu' (i : ℕ) (hi : i < C) : u i=i := by simp [u,hi]
  have u' : StrictMono u := by
    intro i j h
    by_cases hi : i < C
    · rw [hu' i hi]
      dsimp [u]
      split <;> omega
    dsimp [u]
    rw [if_neg hi, if_neg (by omega)]
    exact Nat.add_lt_add_right (ha (by omega : i-C < j-C)) _
  have g' (s : ℕ) : g (s+C) + s = 2*r s + C := by
    have := (hr s).1
    simp [g]
    omega
  have gi : Function.Injective g := by
    intro s t h
    by_cases hs : s < C
    · dsimp [g] at h
      split_ifs at h <;> omega
    by_cases ht : t < C
    · dsimp [g] at h
      split_ifs at h
      omega
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hs)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt ht)
    have := g' x
    have := g' y
    have he' := projection_inj_Y r hr x y (Or.inr (by omega))
    omega
  refine ⟨u,u',hu,hu',packing_Q u g u' gi ?_ ?_ ?_⟩
  · intro i
    rcases lt_or_ge i C with hi|hi
    · rw [hu' i hi]
      simp [g,hi]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [hu]
    have := g' (a₀ j)
    have := he j
    omega
  · intro s hs
    have hsc : C ≤ s := by
      by_contra! h
      exact hs ⟨s,hu' s h⟩
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' hsc
    have hxr : r x < x := by
      by_contra! h
      let j := r x-x
      have h₁ := he j
      have h₂ := projection_inj_Y r hr x (a₀ j) (Or.inl (by dsimp [j] at *; omega))
      exact hs ⟨j+C,by rw [hu,h₂]⟩
    have := g' x
    exact ⟨x-r x-1,by omega⟩
  · intro s t h hs
    have hsc : C ≤ s := by
      by_contra! h₀
      simp [g,h₀] at hs
    have htc : C ≤ t := by
      by_contra! h₀
      have h₁ : g t=t := by simp [g,h₀]
      omega
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' hsc
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le' htc
    have := g' x
    have := g' y
    have he' := projection_inj_Y r hr x y (Or.inl (by omega))
    omega

/- The constants are real only to keep the elementary quadratic identities legible.
   No convergence or density assumptions are involved. P will stand for twice a
   prefix sum. -/

lemma sqrt_bounds_Q : (7:ℝ)/5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

lemma lower_quadratic_Q (s b d : ℝ) (hs : s^2 = 2) :
    s*(b+d)^2 ≤ s*b^2+s*d^2+b^2+2*d^2 := by
  have h := sq_nonneg (b-s*d)
  linear_combination h + d^2 * hs

lemma rounded_quadratic_Q (s : ℝ) (hs : s^2 = 2)
    (hs₁ : 7/5 < s) (hs₂ : s < 3/2) (N : ℕ) :
    ∃ b d : ℕ, b+d=N ∧
      s*b^2+s*d^2+(b:ℝ)^2+2*(d:ℝ)^2 ≤ s*N^2+9 := by
  let d := ⌊(s-1)*N⌋₊
  have hN : (0:ℝ) ≤ N := by positivity
  have hd : (d:ℝ) ≤ (s-1)*N := Nat.floor_le (by nlinarith)
  have hd' : (s-1)*N < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hdN : d ≤ N := by exact_mod_cast (by nlinarith : (d:ℝ) ≤ N)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hdN
  have he : (b:ℝ)+d = N := by exact_mod_cast (by omega : b+d=N)
  refine ⟨b,d,by omega,?_⟩
  have hr : (0:ℝ) ≤ b-s*d ∧ (b:ℝ)-s*d ≤ 3 := by
    have hx : (b:ℝ)-s*d = (s+1)*((s-1)*N-d) := by
      linear_combination he - (N:ℝ) * hs
    rw [hx]
    constructor <;> nlinarith
  have h : ((b:ℝ)-s*d)^2 ≤ 9 := by nlinarith [hr.1,hr.2]
  rw [← he]
  linear_combination h - (d:ℝ)^2 * hs

lemma upper_quadratic_Q (s : ℝ) (hs : s^2=2)
    (hs₁ : 7/5 < s) (hs₂ : s < 3/2) (M : ℕ) (hM : 0 < M) :
    ∃ K : ℕ, K < M ∧
      (3*(M:ℝ)^2+3*(K:ℝ)^2-2*M*K)/2 + s*K^2 ≤ s*M^2+4 := by
  let K := ⌊(3-2*s)*M⌋₊
  have hm : (0:ℝ) < M := by positivity
  have hK : (K:ℝ) ≤ (3-2*s)*M := Nat.floor_le (by nlinarith)
  have hK' : (3-2*s)*M < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have hlt : K < M := by exact_mod_cast (by nlinarith : (K:ℝ) < M)
  refine ⟨K,hlt,?_⟩
  have h₀ : ((K:ℝ)-(3-2*s)*M)^2 ≤ 1 := by
    have ha : (K:ℝ)-(3-2*s)*M ≤ 0 := by linarith
    have hb : -1 < (K:ℝ)-(3-2*s)*M := by linarith
    nlinarith
  have h : (3+2*s) * ((K:ℝ)-(3-2*s)*M)^2 ≤ 8 := by nlinarith
  linear_combination h/2 + (2*((3:ℝ)-2*s)*(M:ℝ)^2 - 4*M*K) * hs

lemma prefix_upper_Q (P : ℕ → ℝ) (h0 : P 0 = 0)
    (pack : ∀ M K : ℕ, P M ≤ P K + (3*(M:ℝ)^2+3*(K:ℝ)^2-2*M*K)/2)
    (M : ℕ) : P M ≤ Real.sqrt 2 * M^2 + 4*M := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hM : M = 0
    · simp [hM,h0]
    obtain ⟨K,hK,h⟩ := upper_quadratic_Q s hs sqrt_bounds_Q.1 sqrt_bounds_Q.2 M
      (Nat.pos_of_ne_zero hM)
    have h₁ : (K:ℝ)+1 ≤ M := by exact_mod_cast hK
    change P M ≤ s * M^2 + 4*M
    have hk : P K ≤ s*K^2+4*K := ih K hK
    linarith [pack M K]

/-- If the two streams were numerous enough to cover the entire initial
sequence up to bounded cost, every application of the inequality would
improve a linear lower bound on the error term. -/
lemma crowded_Q (P : ℕ → ℝ) (h0 : P 0 = 0) (hP : ∀ n, 0 ≤ P n)
    (upper : ∀ n : ℕ, P n ≤ Real.sqrt 2 * n^2 + 4*n)
    (C : ℝ) (_hc : 0 ≤ C)
    (cover : ∀ n : ℕ, ∃ b d : ℕ, b+d=n ∧
      P b+P d+(b:ℝ)*(b+1)+2*d*(d+1) ≤ P n+C) : False := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₂ : s < 3/2 := sqrt_bounds_Q.2
  have rec' (n : ℕ) : ∃ b d : ℕ, b+d=n ∧
      (P b - s*b^2) + (P d - s*d^2) + n ≤ P n - s*n^2 + C := by
    obtain ⟨b,d,h,h₁⟩ := cover n
    refine ⟨b,d,h,?_⟩
    subst n
    push_cast at *
    linarith [lower_quadratic_Q s b d hs, Nat.cast_nonneg (α:=ℝ) d]
  have base (n : ℕ) : -(2*C)*n ≤ P n - s*n^2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : (n:ℝ) ≤ C
      · have h : s*n^2 ≤ 2*C*n := by
          have : (0:ℝ) ≤ n := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hn this,
            mul_le_mul_of_nonneg_right hs₂.le (sq_nonneg (n:ℝ))]
        linarith [hP n]
      obtain ⟨b,d,h,h₁⟩ := rec' n
      have hb : b < n := by
        by_contra! h₂
        have eb : b=n := by omega
        have ed : d=0 := by omega
        rw [eb,ed,h0] at h₁
        norm_num at h₁
        linarith
      have hd : d < n := by
        by_contra! h₂
        have eb : b=0 := by omega
        have ed : d=n := by omega
        rw [eb,ed,h0] at h₁
        norm_num at h₁
        linarith
      have he : (b:ℝ)+d=n := by exact_mod_cast h
      linarith [ih b hb, ih d hd, congrArg (fun t => 2*C*t) he]
  have step (k : ℕ) : ∃ D : ℝ, ∀ n : ℕ, ((k:ℝ)-2*C)*n-D ≤ P n - s*n^2 := by
    induction k with
    | zero => exact ⟨0, fun n => by simpa using base n⟩
    | succ k ih =>
      obtain ⟨D,hD⟩ := ih
      refine ⟨2*D+C,fun n => ?_⟩
      obtain ⟨b,d,h,h₁⟩ := rec' n
      subst n
      push_cast at *
      linarith [hD b,hD d]
  obtain ⟨k,hk⟩ := exists_nat_gt (2*C+5)
  obtain ⟨D,hD⟩ := step k
  obtain ⟨n,hn⟩ := exists_nat_gt D
  have h : P n ≤ s*n^2+4*n := upper n
  nlinarith [hD n,Nat.cast_nonneg (α:=ℝ) n]

lemma rect_lower_Q (P : ℕ → ℝ)
    (upper : ∀ n : ℕ, P n ≤ Real.sqrt 2 * n^2 + 4*n)
    (B : ℝ) (hb : 0 ≤ B)
    (rect : ∀ n m : ℕ, 4*(n:ℝ)*m ≤ 2*P n+P m+B*(n+m)) (n : ℕ) :
    Real.sqrt 2 * n^2-(3*B+8)*n-2 ≤ P n := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₁ : 7/5 < s := sqrt_bounds_Q.1
  have hs₂ : s < 3/2 := sqrt_bounds_Q.2
  let m := ⌊s*n⌋₊
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hm : (m:ℝ) ≤ s*n := Nat.floor_le (by nlinarith)
  have hm' : s*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hq : (s*n-m)^2 ≤ 1 := by nlinarith
  have h : s*((n:ℝ)^2) ≤ 2*(n:ℝ)*m - (s/2)*m^2 + 1 := by
    have hh : s/2*(s*n-m)^2 ≤ 1 := by nlinarith
    linear_combination hh + ((n:ℝ)*m-s/2*n^2) * hs
  have hu : P m ≤ s*m^2+4*m := upper m
  have hm₂ : (m:ℝ) ≤ 2*n := by nlinarith
  have hh₁ := rect n m
  change s*n^2 - _ - _ ≤ P n
  nlinarith [mul_le_mul_of_nonneg_left hm₂ hb]

/-- In the opposite case the extra term in the prefix length improves a
linear upper bound at every iteration. -/
lemma sparse_Q (P : ℕ → ℝ) (h0 : P 0 = 0)
    (upper : ∀ n : ℕ, P n ≤ Real.sqrt 2 * n^2 + 4*n)
    (B : ℝ) (hb : 0 ≤ B)
    (rect : ∀ n m : ℕ, 4*(n:ℝ)*m ≤ 2*P n+P m+B*(n+m))
    (C : ℝ) (hc : 0 ≤ C)
    (split : ∀ b d : ℕ, P (b+d+1) ≤ P b+P d+(b:ℝ)*(b+1)+2*d*(d+1)+C) :
    False := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₁ : 7/5 < s := sqrt_bounds_Q.1
  have hs₂ : s < 3/2 := sqrt_bounds_Q.2
  have step (k : ℕ) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, P n ≤ s*n^2+(4-k/2:ℝ)*n+D := by
    induction k with
    | zero => exact ⟨0,le_rfl,fun n => by simpa using upper n⟩
    | succ k ih =>
      obtain ⟨D,hD,h⟩ := ih
      have hk := Nat.cast_nonneg (α:=ℝ) k
      refine ⟨2*D+C+15+k,by linarith,?_⟩
      rintro (_|n)
      · simp only [h0,Nat.cast_zero]
        linarith
      obtain ⟨b,d,hbd,hq⟩ := rounded_quadratic_Q s hs hs₁ hs₂ n
      subst n
      have hl := split b d
      push_cast at *
      have h₁ := Nat.cast_nonneg (α:=ℝ) b
      have h₂ := Nat.cast_nonneg (α:=ℝ) d
      linarith [h b,h d, mul_le_mul_of_nonneg_right hs₁.le h₁,
        mul_le_mul_of_nonneg_right hs₁.le h₂]
  obtain ⟨k,hk⟩ := exists_nat_gt (6*B+26)
  obtain ⟨D,_,hD⟩ := step k
  obtain ⟨n,hn⟩ := exists_nat_gt (D+2)
  have hl : s*n^2-(3*B+8)*n-2 ≤ P n := rect_lower_Q P upper B hb rect n
  nlinarith [hD n,Nat.cast_nonneg (α:=ℝ) n]

/-- A packing inequality and a tail covering are incompatible. All shifts in
this lemma are integral. The +1 in the two shifts is essential. -/
lemma impossible_stream_Q (u : ℕ → ℕ) (u' : StrictMono u)
    (pack : ∀ M K, ∃ N : ℕ,
      2*(∑ i ∈ range M, u i) + 2*(∑ i ∈ range (N+K), i) + 2*N*(N+1) ≤
      2*(∑ i ∈ range (N+M), i) + 2*(∑ i ∈ range K, u i) + 4*(∑ i ∈ range K, i))
    (H : ℕ)
    (cover : ∀ t, H ≤ t → (∃ i, u i=t) →
      (∃ i, u i+1*(i+1)=t) ∨ ∃ i, u i+2*(i+1)=t) : False := by
  let l (i : ℕ) := u i + 1*(i+1)
  let v (i : ℕ) := u i + 2*(i+1)
  have l' : StrictMono l := by
    intro a b hab
    have := u' hab
    dsimp [l]
    omega
  have v' : StrictMono v := by
    intro a b hab
    have := u' hab
    dsimp [v]
    omega
  obtain ⟨U,hu⟩ := count_stream_Q u u'
  obtain ⟨L,hl⟩ := count_stream_Q l l'
  obtain ⟨V,hv⟩ := count_stream_Q v v'
  let p (n : ℕ) := 2*(∑ i ∈ range n, u i)
  let P (n : ℕ) := (p n : ℝ)
  have hz : P 0 = 0 := by simp [P,p]
  have bound (M K : ℕ) :
      P M ≤ P K + (3*(M:ℝ)^2+3*(K:ℝ)^2-2*M*K)/2 := by
    obtain ⟨N,hn⟩ := pack M K
    have h₁ := twice_tri_Q (N+K)
    have h₂ := twice_tri_Q (N+M)
    have h₃ := twice_tri_Q K
    have h₄ : p M + 2*N*N + 2*N*K ≤ p K + M*M + K*K + 2*N*M := by
      dsimp [p]
      nlinarith
    have hc : P M + 2*(N:ℝ)*N + 2*N*K ≤ P K + M*M+ K*K+2*N*M := by
      dsimp [P]
      exact_mod_cast h₄
    nlinarith [sq_nonneg ((M:ℝ)-K-2*N)]
  have upper := prefix_upper_Q P hz bound
  have hc (b d : ℕ) :
      2*((∑ i ∈ range b, l i)+(∑ i ∈ range d, v i)) =
      p b+p d+b*(b+1)+2*d*(d+1) := by
    dsimp [p,l,v]
    rw [Nat.mul_add,stream_cost_Q,stream_cost_Q]
    ring
  rcases stream_cases_Q hu hl hv u' l' v' H cover with ⟨B,h⟩|⟨B,h,dis⟩
  · let K := 2*(∑ t ∈ range B, U (t+1))
    refine crowded_Q P hz (fun n => Nat.cast_nonneg _) upper K (by positivity) ?_
    intro n
    obtain ⟨b,d,he,h₁⟩ := crowded_sum_Q hu hl hv u' l' v' B h n
    refine ⟨b,d,he,?_⟩
    have h₂ : p b+p d+b*(b+1)+2*d*(d+1) ≤ p n+K := by
      rw [← hc]
      dsimp [p,K]
      omega
    dsimp [P]
    exact_mod_cast h₂
  · obtain ⟨C,hC⟩ := disjoint_bound_Q u L u' hl B dis
    let K := 2*(∑ t ∈ range B, (L (t+1)+V (t+1)+1))
    refine sparse_Q P hz upper (4*((C:ℝ)+1)) (by positivity) ?_ K (by positivity) ?_
    · intro n m
      dsimp [P,p]
      exact_mod_cast rectangle_Q u C hC n m
    · intro b d
      have h₁ := sparse_sum_Q hu hl hv u' l' v' B h b d
      have h₂ : p (b+d+1) ≤ p b+p d+b*(b+1)+2*d*(d+1)+K := by
        rw [← hc]
        dsimp [p,K]
        omega
      dsimp [P]
      exact_mod_cast h₂

lemma finite_band_Q (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (D : ℕ) : ∃ K : ℕ, ∀ t, r t < t → t ≤ r t+D → r t ≤ K := by
  induction D with
  | zero => exact ⟨0,fun t ht ht' => by omega⟩
  | succ D ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases hex : ∃ s, s=r s+(D+1)
    · obtain ⟨s,hs⟩ := hex
      refine ⟨K+r s,fun t ht ht' => ?_⟩
      by_cases h : t ≤ r t+D
      · have := hK t ht h
        omega
      have := projection_inj_Y r hr t s (Or.inl (by omega))
      subst t
      omega
    exact ⟨K,fun t ht ht' => hK t ht (by
      by_contra! h
      exact hex ⟨t,by omega⟩)⟩

/-- A missing positive column induces a tail covering. At row s-(C+1)
the cell in that column has first diagonal s. For s=a₀(j) it has no earlier
blocker on that diagonal. A blocker on the row or on the other diagonal
must be to the left, and sufficiently late it is in a nonpositive column. -/
lemma missing_cover_Q (r a₀ u : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=0)
    (he : ∀ i, r (a₀ i)=a₀ i+i) (C : ℕ)
    (hu : ∀ i, u (i+C)=a₀ i+C) (hu' : ∀ i, i < C → u i=i)
    (miss : ∀ t, t ≠ r t+(C+1)) :
    ∃ H, ∀ x, H ≤ x → (∃ i, u i=x) →
      (∃ i, u i+1*(i+1)=x) ∨ ∃ i, u i+2*(i+1)=x := by
  obtain ⟨K,hK⟩ := finite_band_Q r hr C
  refine ⟨K+3*C+3,?_⟩
  rintro x hx ⟨i,rfl⟩
  have hi : C ≤ i := by
    by_contra! hi
    rw [hu' i hi] at hx
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [hu] at hx ⊢
  let s := a₀ j
  let n := s-(C+1)
  have hsn : n+(C+1)=s := by dsimp [n,s]; omega
  have hsn' : s ≤ 2*n := by dsimp [n,s]; omega
  have h₀ : n < r s := by
    have h := he j
    dsimp [n,s]
    omega
  obtain ⟨t,ht,h⟩ := earlier_zero_Q r hr n s hsn' h₀
  have h₁ := miss t
  have h₂ : t ≤ r t+C := by omega
  have h₃ : t ≤ r t := by
    by_contra! h₃
    have := hK t h₃ h₂
    dsimp [s] at *
    omega
  let b := r t-t
  have hb : r t=t+b := by dsimp [b]; omega
  have h₄ := he b
  have h₅ := projection_inj_Y r hr t (a₀ b) (Or.inl (by omega))
  have h₆ : u (b+C)=t+C := by rw [hu,h₅]
  by_cases h' : r t=n
  · exact Or.inl ⟨b+C,by rw [h₆]; dsimp [s] at *; omega⟩
  exact Or.inr ⟨b+C,by rw [h₆]; dsimp [s] at *; omega⟩

lemma all_zero_columns_Q (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=0 := by
  choose r hr using (fun s => actual_left_rays s 0)
  obtain ⟨a₀,ha,he⟩ := nonpositive_Q r hr
  have hex : ∃ s : ℕ, (s:ℤ)-r s=c := by
    rcases le_or_gt c 0 with hc|hc
    · exact ⟨a₀ (-c).toNat,by rw [he]; omega⟩
    let C := c.toNat-1
    have hC : c=(C:ℤ)+1 := by dsimp [C]; omega
    by_contra! hno
    obtain ⟨u,u',hu,hu',pack⟩ := shifted_Q r a₀ hr ha he C
    have miss (t : ℕ) : t ≠ r t+(C+1) := by
      have := hno t
      omega
    obtain ⟨H,cover⟩ := missing_cover_Q r a₀ u hr he C hu hu' miss
    exact impossible_stream_Q u u' pack H cover
  obtain ⟨s,rfl⟩ := hex
  obtain ⟨hs,h₁⟩ := hr s
  refine ⟨r s,by rw [abs_le]; omega,?_⟩
  unfold V
  have hi : (r s:ℤ)^2+r s+((s:ℤ)-r s) = ((r s*r s+s:ℕ) : ℤ) := by
    push_cast
    ring
  rw [hi,Int.toNat_natCast]
  exact h₁

/- Finite moments for a value whose column distances need not be ordered. -/

/-- An integer split with bounded quadratic error. -/
lemma rounding_Y (n : ℕ) :
    ∃ a d : ℕ, n=a+2*d ∧ 0 ≤ (a:ℝ)-Real.sqrt 2*d ∧
      (a:ℝ)-Real.sqrt 2*d ≤ 4 ∧ d ≤ a ∧ a ≤ 2*d+4 := by
  let s := Real.sqrt 2
  let d := ⌊(1-s/2)*n⌋₊
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5 < s := sqrt_bounds_Q.1
  have h₂ : s < 3/2 := sqrt_bounds_Q.2
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hd : (d:ℝ) ≤ (1-s/2)*n := Nat.floor_le (by nlinarith)
  have hd' : (1-s/2)*n < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hd₀ := Nat.cast_nonneg (α:=ℝ) d
  have hdn : 2*d ≤ n := by exact_mod_cast (by nlinarith : 2*(d:ℝ) ≤ n)
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le' hdn
  have hA : (n:ℝ)=a+2*(d:ℝ) := by exact_mod_cast ha
  have he : (a:ℝ)-s*d=(2+s)*((1-s/2)*n-d) := by
    linear_combination -hA + (n:ℝ)/2 * hs
  have hr : (0:ℝ) ≤ a-s*d ∧ (a:ℝ)-s*d ≤ 4 := by
    rw [he]
    constructor <;> nlinarith
  refine ⟨a,d,ha,hr.1,hr.2,?_,?_⟩
  · exact_mod_cast (by nlinarith [hr.1] : (d:ℝ) ≤ a)
  · exact_mod_cast (by nlinarith [hr.2] : (a:ℝ) ≤ 2*d+4)

/-- The two competing recursions for the centered moment cannot both hold.
The upper one forces arbitrarily negative linear slopes. Inserting one
such slope in the lower one bounds the moment from below by a constant. -/
lemma contradictory_Y (F : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hf : ∀ n : ℕ, -(n:ℝ)^2 ≤ F n ∧ F n ≤ (n:ℝ)^2+n)
    (h : ∀ n : ℕ, ∃ p a w : ℕ, n=p+a ∧ p ≤ 2*a ∧ a ≤ p+4 ∧ n ≤ 10*w+20 ∧
      F n ≤ F p+F a-n+B ∧ F a-F w-B*(n+1) ≤ F n) : False := by
  have hz := hf 0
  norm_num at hz
  have hbase (n : ℕ) : F n ≤ (B+1)*n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : (n:ℝ) ≤ B
      · have := Nat.cast_nonneg (α:=ℝ) n
        nlinarith [(hf n).2]
      obtain ⟨p,a,_,he,_,_,_,h₁,_⟩ := h n
      have hp : p < n := by
        by_contra! hn'
        have hp : p=n := by omega
        have ha : a=0 := by omega
        rw [hp,ha] at h₁
        linarith
      have ha : a < n := by
        by_contra! hn'
        have hp : p=0 := by omega
        have ha : a=n := by omega
        rw [hp,ha] at h₁
        linarith
      have hₑ : (n:ℝ)=p+(a:ℝ) := by exact_mod_cast he
      linarith [ih p hp,ih a ha,congrArg (fun t => (B+1)*t) hₑ]
  have step (k : ℕ) : ∃ D : ℝ, ∀ n : ℕ, F n ≤ (B+1-k)*n+D := by
    induction k with
    | zero => exact ⟨0,fun n => by simpa using hbase n⟩
    | succ k ih =>
      obtain ⟨D,hD⟩ := ih
      refine ⟨2*D+B,fun n => ?_⟩
      obtain ⟨p,a,_,he,_,_,_,h₁,_⟩ := h n
      subst n
      push_cast at *
      linarith [hD p,hD a]
  obtain ⟨k,hk⟩ := exists_nat_gt (12*B+15)
  obtain ⟨D,hD⟩ := step k
  let T := 30*(B+1)+D+20
  have hd : 0 ≤ D := by have := hD 0; norm_num at this; linarith
  have ht : 20 ≤ T := by dsimp [T]; linarith
  have lower (n : ℕ) : -T^2 ≤ F n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : (n:ℝ) ≤ T
      · nlinarith [(hf n).1,Nat.cast_nonneg (α:=ℝ) n]
      obtain ⟨p,a,w,he,_,ha,hw,_,h₂⟩ := h n
      have hn' : 20 < n := by exact_mod_cast (show (20:ℝ)<n by linarith)
      have hₐ : a<n := by omega
      have h₀ : (n:ℝ) ≤ 10*w+20 := by exact_mod_cast hw
      have h₁ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ B+1 by linarith)
      have h₃ := hD w
      have h₄ : (B+1-k)*(w:ℝ) ≤ -10*(B+1)*w := by
        nlinarith [Nat.cast_nonneg (α:=ℝ) w]
      have hnT : 30*(B+1)+D+20 < n := lt_of_not_ge hn
      linarith [ih a hₐ]
  obtain ⟨n,hn⟩ := exists_nat_gt (D+T^2)
  nlinarith [hD n,lower n,Nat.cast_nonneg (α:=ℝ) n]

lemma moment_Y (P Q R : ℕ → ℕ) (J M C : ℕ)
    (pbound : ∀ n, P n ≤ n*n+n)
    (center : ∀ p a, Q (p+a)+a+M*a ≤ P p+a*a+C)
    (far : ∀ a d, R (a+2*d)+2*d+M*(2*d) ≤ P a+2*d*d+C)
    (right : ∀ a d, (a+2*d)*(a+2*d)+R a ≤ P (a+2*d)+(a+J)*(a+J)+2*d*d+J)
    (crowded : ∀ n, P n ≤ Q n+R n+M*n+C) : False := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5 < s := sqrt_bounds_Q.1
  have h₂ : s < 3/2 := sqrt_bounds_Q.2
  let F (n : ℕ) := (P n:ℝ)-s/2*n^2
  let B := (100:ℝ)+3*C+(J:ℝ)^2+3*J+M
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hc (n : ℕ) : (P n:ℝ) ≤ Q n+(R n:ℝ)+M*n+C := by exact_mod_cast crowded n
  have hq (p a : ℕ) :
      (Q (p+a):ℝ)+a+M*a ≤ P p+(a:ℝ)*a+C := by exact_mod_cast center p a
  have hr (a d : ℕ) :
      (R (a+2*d):ℝ)+2*d+M*(2*(d:ℝ)) ≤ P a+2*(d:ℝ)*d+C := by exact_mod_cast far a d
  have hright (a d : ℕ) :
      ((a:ℝ)+2*d)*((a:ℝ)+2*d)+R a ≤
        (P (a+2*d):ℝ)+((a:ℝ)+J)*((a:ℝ)+J)+2*d*d+J := by exact_mod_cast right a d
  refine contradictory_Y F B hb ?_ ?_
  · intro n
    have hp : (P n:ℝ) ≤ (n:ℝ)*n+n := by exact_mod_cast pbound n
    dsimp [F]
    constructor <;> nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) (P n)]
  intro n
  obtain ⟨a,d,h₀,h₃,h₄,h₅,h₆⟩ := rounding_Y n
  obtain ⟨b,e,h₇,h₈,h₉,_,h₁₀⟩ := rounding_Y a
  change (0:ℝ) ≤ a-s*d at h₃
  change (a:ℝ)-s*d ≤ 4 at h₄
  change (0:ℝ) ≤ b-s*e at h₈
  change (b:ℝ)-s*e ≤ 4 at h₉
  have h₁₁ : ((a:ℝ)-s*d)^2 ≤ 16 := by nlinarith
  have h₁₂ : ((b:ℝ)-s*e)^2 ≤ 16 := by nlinarith
  refine ⟨2*d,a,2*e,by omega,by omega,by omega,by omega,?_,?_⟩
  · have hc₁ := hc n
    have hq₁ := hq (2*d) a
    have hr₁ := hr a d
    rw [show 2*d+a=n by omega] at hq₁
    rw [← h₀] at hr₁
    have hp : s/2*(2*(d:ℝ))^2+s/2*a^2+(a:ℝ)^2+2*d^2 ≤
        s/2*((a:ℝ)+2*d)^2+16 := by
      linear_combination h₁₁ - (d:ℝ)^2*hs
    dsimp [F,B]
    push_cast at *
    have hn : (n:ℝ)=a+2*(d:ℝ) := by exact_mod_cast h₀
    rw [hn] at hc₁ ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) J,Nat.cast_nonneg (α:=ℝ) M,sq_nonneg (J:ℝ)]
  · have hp : (1-s/2)*((a:ℝ)+2*d)^2 - s/2*a^2 - 2*d^2 ≥ -16 := by
      have hm : (s-1)*((a:ℝ)-s*d)^2 ≤ 16 := by nlinarith [sq_nonneg ((a:ℝ)-s*d)]
      linear_combination hm + (2*(a:ℝ)*d-(s-1)*d^2)*hs
    have hp' : s/2*(2*(e:ℝ))^2+(b:ℝ)^2 - (s-1)*((b:ℝ)+2*e)^2 ≤ 16 := by
      have hm : (2-s)*((b:ℝ)-s*e)^2 ≤ 16 := by nlinarith [sq_nonneg ((b:ℝ)-s*e)]
      linear_combination hm + (-2*(b:ℝ)*e-(2-s)*e^2)*hs
    have hc₁ := hc a
    have hq₁ := hq (2*e) b
    have hr₁ := hright a d
    rw [show 2*e+b=a by omega] at hq₁
    rw [← h₀] at hr₁
    dsimp [F,B]
    push_cast at *
    have hn : (n:ℝ)=a+2*(d:ℝ) := by exact_mod_cast h₀
    have ha : (a:ℝ)=b+2*(e:ℝ) := by exact_mod_cast h₇
    rw [← ha] at hp'
    rw [hn]
    have hj := Nat.cast_nonneg (α:=ℝ) J
    have hₐ := Nat.cast_nonneg (α:=ℝ) a
    have hd := Nat.cast_nonneg (α:=ℝ) d
    have hc' := Nat.cast_nonneg (α:=ℝ) C
    have hm := Nat.cast_nonneg (α:=ℝ) M
    have hb' := Nat.cast_nonneg (α:=ℝ) b
    linarith [mul_nonneg hm hb',mul_nonneg hj hₐ,mul_nonneg hj hd,mul_nonneg hm hd,
      mul_nonneg (sq_nonneg (J:ℝ)) hₐ,mul_nonneg (sq_nonneg (J:ℝ)) hd,
      mul_nonneg hc' hₐ,mul_nonneg hc' hd]

lemma weight_full_Y (N : ℕ) : 2*(∑ s ∈ range N, (N-s)) = N*N+N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : (∑ s ∈ range N, (N+1-s)) = ∑ s ∈ range N, (N-s+1) := by
      apply sum_congr rfl
      intro s hs
      have := mem_range.mp hs
      omega
    rw [sum_range_succ, h, sum_add_distrib]
    simp only [sum_const,card_range,smul_eq_mul,mul_one,Nat.add_sub_cancel_left]
    nlinarith

lemma weight_cap_Y (S : Finset ℕ) (N : ℕ) :
    2*(∑ s ∈ S, (N-s)) ≤ N*N+N := by
  have h₀ := weight_full_Y N
  have h₁ : (∑ s ∈ S, (N-s)) ≤ ∑ s ∈ range N, (N-s) := by
    calc
      _ ≤ ∑ s ∈ S ∪ range N, (N-s) :=
        sum_le_sum_of_subset (subset_union_left)
      _ = _ := by
        symm
        refine sum_subset subset_union_right ?_
        intro i _ hi
        have := mem_range.not.mp hi
        omega
  omega

lemma positive_cap_Y (S D : Finset ℕ) (f : ℕ → ℕ) (N : ℕ)
    (fi : Set.InjOn f ↑S) (hp : ∀ s ∈ S, 0 < f s ∧ f s ∉ D)
    (hd : 0 ∉ D) :
    2*(∑ s ∈ S, (N-f s)) + N + 2*D.card*N ≤ N*N+2*(∑ i ∈ D, i) := by
  have dis : Disjoint (S.image f) D := by
    apply disjoint_left.mpr
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact (hp s hs).2
  have hn : 0 ∉ S.image f ∪ D := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨s,hs,he⟩ := mem_image.mp h
      have := (hp s hs).1
      omega
    exact hd h
  have h := weight_cap_Y (insert 0 (S.image f ∪ D)) N
  rw [sum_insert hn,sum_union dis,sum_image fi] at h
  have h₁ : (∑ _i ∈ D, N) ≤ ∑ i ∈ D, (N-i+i) := by
    apply sum_le_sum
    intro i _
    omega
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h₁
  rw [Nat.mul_assoc 2 D.card]
  omega

lemma cut_weight_Y (U : ℕ → Finset ℕ) (hu : ∀ n i, i ∈ U n ↔ i < n ∧ i ∈ U (i+1))
    (p a : ℕ) : (∑ i ∈ U (p+a), (p-i)) = ∑ i ∈ U p, (p-i) := by
  symm
  apply sum_subset
  · intro i hi
    exact (hu _ _).mpr ⟨(hu _ _ |>.mp hi).1.trans_le (Nat.le_add_right _ _),(hu _ _ |>.mp hi).2⟩
  intro i hi hn
  exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => hn ((hu _ _).mpr ⟨h,((hu _ _).mp hi).2⟩)))

lemma left_weight_Y (U : ℕ → Finset ℕ) (hu : ∀ n i, i ∈ U n ↔ i < n ∧ i ∈ U (i+1))
    (D : Finset ℕ) (hd : 0 ∉ D) (f : ℕ → ℕ)
    (hp : ∀ n i, i ∈ U n → 0 < f i ∧ f i ∉ D)
    (fi : ∀ n, Set.InjOn f ↑(U n)) (p a k : ℕ) :
    2*(∑ i ∈ U (p+k*a), (p+k*a-(i+k*f i)))+k*a+2*D.card*(k*a) ≤
      2*(∑ i ∈ U p, (p-i))+k*a*a+2*k*(∑ i ∈ D, i) := by
  have h := positive_cap_Y (U (p+k*a)) D f a (fi _) (hp _) hd
  have h₁ : (∑ i ∈ U (p+k*a), (p+k*a-(i+k*f i))) ≤
      ∑ i ∈ U (p+k*a), (p-i+k*(a-f i)) := by
    apply sum_le_sum
    intro i _
    rw [Nat.mul_sub]
    omega
  rw [sum_add_distrib,cut_weight_Y U hu,← mul_sum] at h₁
  have h₂ := Nat.mul_le_mul_left k h
  nlinarith

lemma right_weight_Y (U : ℕ → Finset ℕ) (hu : ∀ n i, i ∈ U n ↔ i < n ∧ i ∈ U (i+1))
    (J : ℕ) (f g q : ℕ → ℕ)
    (gi : Function.Injective g)
    (hc : ∀ n i, i ∈ U n → g i ≤ i+2*f i+J)
    (hq : ∀ n i, i ∈ range n \ U n → 0 < q i ∧ g i+2*q i ≤ i+J)
    (qi : ∀ n, Set.InjOn q ↑(range n \ U n)) (a d : ℕ) :
    (a+2*d)*(a+2*d)+2*(∑ i ∈ U a, (a-(i+2*f i))) ≤
      2*(∑ i ∈ U (a+2*d), (a+2*d-i))+(a+J)*(a+J)+2*d*d+J := by
  let N := a+2*d
  let W := range N \ U N
  have hu' : U N ⊆ range N := fun _ hi => mem_range.mpr ((hu _ _).mp hi).1
  have h₀ := weight_cap_Y ((range N).image g) (a+J)
  rw [sum_image gi.injOn,← sum_sdiff hu'] at h₀
  have h₁ := weight_full_Y N
  rw [← sum_sdiff hu'] at h₁
  have h₂ := positive_cap_Y W ∅ q d (qi N) (by
    intro i hi
    exact ⟨(hq N i hi).1,notMem_empty _⟩) (notMem_empty _)
  simp only [card_empty,mul_zero,zero_mul,add_zero,sum_empty] at h₂
  have hr : (∑ i ∈ W, (N-i)) ≤ ∑ i ∈ W, ((a+J-g i)+2*(d-q i)) := by
    apply sum_le_sum
    intro i hi
    have := (hq N i hi).2
    dsimp [N]
    omega
  rw [sum_add_distrib,← mul_sum] at hr
  have hl : (∑ i ∈ U a, (a-(i+2*f i))) ≤ ∑ i ∈ U N, (a+J-g i) := by
    calc
      _ ≤ ∑ i ∈ U a, (a+J-g i) := by
        apply sum_le_sum
        intro i hi
        have := hc a i hi
        omega
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro i hi
        obtain ⟨hi₁,hi₂⟩ := (hu _ _).mp hi
        exact (hu _ _).mpr ⟨by dsimp [N]; omega,hi₂⟩
  dsimp [W,N] at *
  rw [Nat.mul_assoc 2 d]
  omega

open scoped Classical

lemma periodic_mass_Y (U : ℕ → Prop) (H q : ℕ) (hq : 0 < q)
    (h : ∀ x, H ≤ x → (U (x+q) ↔ U x)) :
    ∃ m B : ℕ, ∀ n : ℕ,
      q*(2*∑ i ∈ (range n).filter U, (n-i)) ≤ m*n*n+B*n ∧
      m*n*n ≤ q*(2*∑ i ∈ (range n).filter U, (n-i))+B*n := by
  let A (n : ℕ) := ∑ i ∈ range n, if U i then (1:ℕ) else 0
  have hA (n : ℕ) : A (n+1) = A n + if U n then 1 else 0 := sum_range_succ _ _
  have hA' (n : ℕ) : A n ≤ n := by
    induction n with
    | zero => simp [A]
    | succ n ih => rw [hA]; split <;> omega
  let m := A (H+q)-A H
  have hm (n : ℕ) (hn : H ≤ n) : A (n+q)=A n + m := by
    induction n,hn using Nat.le_induction with
    | base =>
      have hle : A H ≤ A (H+q) := sum_le_sum_of_subset
        (range_mono (Nat.le_add_right _ _))
      dsimp [m]
      omega
    | succ n hn ih =>
      rw [show n+1+q=n+q+1 by omega,hA,hA n,ih,if_congr (h n hn) rfl rfl]
      omega
  let C := q*(H+q)+m*(H+q)
  have approx (n : ℕ) : q*A n ≤ m*n+C ∧ m*n ≤ q*A n+C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < H+q
      · have h₁ := Nat.mul_le_mul_left q ((hA' n).trans hn.le)
        have h₂ := Nat.mul_le_mul_left m hn.le
        dsimp [C]
        omega
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : q ≤ n)
      obtain ⟨h₁,h₂⟩ := ih t (by omega)
      rw [hm t (by omega),Nat.mul_add,Nat.mul_add m,Nat.mul_comm q m]
      omega
  let P (n : ℕ) := 2*∑ i ∈ (range n).filter U, (n-i)
  have hP (n : ℕ) : P (n+1)=P n+2*A (n+1) := by
    dsimp [P,A]
    rw [sum_filter,sum_filter]
    have he (i : ℕ) (hi : i ∈ range n) :
        (if U i then n+1-i else 0) =
        (if U i then n-i else 0)+(if U i then 1 else 0) := by
      have := mem_range.mp hi
      split <;> omega
    rw [sum_range_succ,sum_congr rfl he,sum_add_distrib,
        sum_range_succ (fun i => if U i then 1 else 0)]
    simp only [Nat.add_sub_cancel_left]
    ring
  refine ⟨m,2*C+m,?_⟩
  intro n
  change q*P n ≤ m*n*n+(2*C+m)*n ∧ m*n*n ≤ q*P n+(2*C+m)*n
  induction n with
  | zero => simp [P]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := approx (n+1)
    rw [hP]
    constructor <;> nlinarith [ih.1,ih.2]

/-- Extract the quadratic term by scaling an inequality by all natural
multiples. The linear and constant terms are arbitrary. -/
lemma principal_Y (A B C D : ℕ)
    (h : ∀ k : ℕ, A*k*k ≤ B*k*k+C*k+D) : A ≤ B := by
  by_contra! hn
  let k := C+D+2
  have hk : C+1 ≤ k := by dsimp [k]; omega
  have h₀ : D < k := by dsimp [k]; omega
  have h₁ := Nat.mul_le_mul_right k hk
  have h₂ := Nat.mul_le_mul_right k (Nat.mul_le_mul_right k
    (show B+1 ≤ A by omega))
  nlinarith [h k]

lemma equal_squares_Y (q m : ℕ) (hq : 0 < q)
    (upper : ∀ a d : ℕ, m*(a+2*d)*(a+2*d) ≤
      m*(2*d)*(2*d)+m*a*a+q*a*a+2*q*d*d)
    (lower : ∀ p b d : ℕ, q*(p+b+2*d)*(p+b+2*d)+m*(p+b)*(p+b) ≤
      m*(p+b+2*d)*(p+b+2*d)+m*p*p+q*b*b+q*(p+b)*(p+b)+2*q*d*d) :
    False := by
  have hm : 0 < m := by
    by_contra! ht
    have := lower 0 0 1
    rw [show m=0 by omega] at this
    nlinarith
  have hu : 2*m*m ≤ q*q := by
    have h₀ := upper (2*m) q
    apply Nat.le_of_mul_le_mul_left _ hq
    nlinarith
  have hl : q*q ≤ 2*m*m := by
    have h₀ := lower (q*q) (m*q) (m*(q+m))
    have h₁ : 0 < m*(q+m)*(3*q+2*m) := by positivity
    apply Nat.le_of_mul_le_mul_left _ h₁
    nlinarith
  have he : q^2=2*m^2 := by nlinarith
  apply irrational_sqrt_two.ne_rational q m
  push_cast
  have hr : (q:ℝ)^2 = 2*(m:ℝ)^2 := by exact_mod_cast he
  have hq' : (0:ℝ) < q := by positivity
  have hm' : (0:ℝ) < m := by positivity
  apply (eq_div_iff hm'.ne').mpr
  have h₁ : (Real.sqrt 2*m)^2 = (q:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),hr]
  nlinarith [show (0:ℝ) ≤ Real.sqrt 2*m by positivity]

lemma irrational_Y (P Q R : ℕ → ℕ) (J C : ℕ)
    (center : ∀ p a, Q (p+a) ≤ P p+a*a)
    (far : ∀ a d, R (a+2*d) ≤ P a+2*d*d)
    (right : ∀ a d, (a+2*d)*(a+2*d)+R a ≤ P (a+2*d)+(a+J)*(a+J)+2*d*d+J)
    (cover : ∀ n, P n ≤ Q n+R n+C*n)
    (q m B : ℕ) (hq : 0 < q)
    (approx : ∀ n, q*P n ≤ m*n*n+B*n ∧ m*n*n ≤ q*P n+B*n) : False := by
  refine equal_squares_Y q m hq ?_ ?_
  · intro a d
    apply principal_Y _ _ ((q*C+2*B)*(a+2*d)) 0
    intro k
    have hc := cover (a*k+2*(d*k))
    have hl := center (2*(d*k)) (a*k)
    have hv := far (a*k) (d*k)
    rw [Nat.add_comm (2*(d*k))] at hl
    have h₀ : P (a*k+2*(d*k)) ≤
        P (2*(d*k))+a*k*(a*k)+P (a*k)+2*(d*k)*(d*k)+C*(a*k+2*(d*k)) := by omega
    have h₁ := Nat.mul_le_mul_left q h₀
    linarith only [h₁,(approx (a*k+2*(d*k))).2,(approx (2*(d*k))).1,(approx (a*k)).1]
  · intro p b d
    apply principal_Y _ _ (q*(C+2*J)*(p+b)+2*B*(p+b+d+p)) (q*(J*J+J))
    intro k
    have h₁ := Nat.mul_le_mul_left q (right (p*k+b*k) (d*k))
    have h₂ := Nat.mul_le_mul_left q (cover (p*k+b*k))
    have h₃ := Nat.mul_le_mul_left q (center (p*k) (b*k))
    linarith only [h₁,h₂,h₃,(approx (p*k+b*k+2*(d*k))).1,
      (approx (p*k+b*k)).2,(approx (p*k)).1,Nat.zero_le (B*p*k)]

/- Compare weighted counts for the covering streams. -/

open scoped Classical

lemma weight_image_Y (U : ℕ → Prop) (f : ℕ → ℕ) (hf : ∀ s, s ≤ f s)
    (fi : Set.InjOn f {i | U i}) (N : ℕ) :
    (∑ x ∈ range N, (if ∃ i, U i ∧ f i=x then N-x else 0)) ≤
    ∑ i ∈ (range N).filter U, (N-f i) := by
  rw [← sum_filter]
  have h : (range N).filter (fun x => ∃ i, U i ∧ f i=x) ⊆
      ((range N).filter U).image f := by
    intro x hx
    obtain ⟨hx',i,hi,rfl⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ((hf i).trans_lt (mem_range.mp hx')),hi⟩,rfl⟩
  have hs := sum_le_sum_of_subset (f:=fun x => N-x) h
  have fi' : Set.InjOn f ↑((range N).filter U) := fi.mono (fun _ hi => (mem_filter.mp hi).2)
  rw [sum_image fi'] at hs
  exact hs

lemma weight_exception_Y (E : Finset ℕ) (N : ℕ) :
    (∑ x ∈ range N, (if x ∈ E then N-x else 0)) ≤ E.card*N := by
  rw [← sum_filter]
  have h : (range N).filter (fun x => x ∈ E) ⊆ E := fun _ hi => (mem_filter.mp hi).2
  calc
    _ ≤ ∑ x ∈ E, (N-x) := sum_le_sum_of_subset h
    _ ≤ ∑ _x ∈ E, N := by apply sum_le_sum; intros; omega
    _ = _ := by simp

lemma weight_bonus_Y (T : Finset ℕ) (N : ℕ) :
    T.card*N ≤ (∑ x ∈ range N, (if x ∈ T then N-x else 0)) + ∑ i ∈ T, i := by
  have h : (range N).filter (fun x => x ∈ T) ⊆ T := fun _ hi => (mem_filter.mp hi).2
  have he : (∑ x ∈ (range N).filter (fun x => x ∈ T), (N-x)) = ∑ x ∈ T, (N-x) := by
    apply sum_subset h
    intro x hx hx'
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h' =>
      hx' (mem_filter.mpr ⟨mem_range.mpr h',hx⟩))
  rw [← sum_filter,he,← sum_add_distrib]
  have : T.card*N = ∑ _i ∈ T, N := by simp
  rw [this]
  apply sum_le_sum
  intros
  omega

lemma charge_Y (U : ℕ → Prop) (f : ℕ → ℕ) (D E T : Finset ℕ)
    (ci : Set.InjOn (fun i => i+f i) {i | U i})
    (vi : Set.InjOn (fun i => i+2*f i) {i | U i})
    (h : ∀ x, (if U x then (1:ℕ) else 0)+(if x ∈ T then 1 else 0) ≤
      (if ∃ i, U i ∧ i+f i=x then 1 else 0) +
      (if ∃ i, U i ∧ i+2*f i=x then 1 else 0) + (if x ∈ E then 1 else 0))
    (he : E.card ≤ D.card+T.card) (N : ℕ) :
    (∑ i ∈ (range N).filter U, (N-i)) ≤
      (∑ i ∈ (range N).filter U, (N-(i+f i)))+
      (∑ i ∈ (range N).filter U, (N-(i+2*f i)))+D.card*N+∑ t ∈ T, t := by
  have hc := sum_le_sum (s:=range N) (fun x _ => Nat.mul_le_mul_left (N-x) (h x))
  simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib] at hc
  rw [sum_filter]
  have h₁ := weight_image_Y U (fun i => i+f i) (by intro i; omega) ci N
  have h₂ := weight_image_Y U (fun i => i+2*f i) (by intro i; omega) vi N
  have h₃ := weight_exception_Y E N
  have h₄ := weight_bonus_Y T N
  have h₅ := Nat.mul_le_mul_right N he
  rw [Nat.add_mul] at h₅
  omega

/-- A finite obstruction valid with no order assumption on the column
distances. E is an exceptional set, D lists missing distances, T records
extra coverage. All three are finite but may be chosen arbitrarily. -/
lemma unsorted_Y (U : ℕ → Prop) (f g q : ℕ → ℕ) (J : ℕ)
    (D E T : Finset ℕ)
    (hd : 0 ∉ D)
    (hp : ∀ i, U i → 0 < f i ∧ f i ∉ D)
    (fi : Set.InjOn f {i | U i})
    (ci : Set.InjOn (fun i => i+f i) {i | U i})
    (vi : Set.InjOn (fun i => i+2*f i) {i | U i})
    (gi : Function.Injective g)
    (hc : ∀ i, U i → g i ≤ i+2*f i+J)
    (hq : ∀ i, ¬ U i → 0 < q i ∧ g i+2*q i ≤ i+J)
    (qi : Set.InjOn q {i | ¬ U i})
    (h : ∀ x, (if U x then (1:ℕ) else 0)+(if x ∈ T then 1 else 0) ≤
      (if ∃ i, U i ∧ i+f i=x then 1 else 0) +
      (if ∃ i, U i ∧ i+2*f i=x then 1 else 0) + (if x ∈ E then 1 else 0)) :
    D.card+T.card < E.card ∧
    ¬ (∃ H l : ℕ, 0 < l ∧ ∀ x, H ≤ x → (U (x+l) ↔ U x)) := by
  let S (n : ℕ) := (range n).filter U
  let P (n : ℕ) := 2*(∑ i ∈ S n, (n-i))
  let Q (n : ℕ) := 2*(∑ i ∈ S n, (n-(i+f i)))
  let R (n : ℕ) := 2*(∑ i ∈ S n, (n-(i+2*f i)))
  let C := 4*(∑ i ∈ D, i)+2*(∑ t ∈ T, t)
  have hs (n i : ℕ) : i ∈ S n ↔ i < n ∧ i ∈ S (i+1) := by simp [S]
  have hs' (n : ℕ) : ↑(S n) ⊆ {i | U i} := fun _ hi => (mem_filter.mp hi).2
  have hw (n : ℕ) : ↑(range n \ S n) ⊆ {i | ¬ U i} := by
    intro i hi h'
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h'⟩)
  have left' := left_weight_Y S hs D hd f (fun n i hi => hp i (hs' n hi))
      (fun n => fi.mono (hs' n))
  constructor
  · by_contra! he
    refine moment_Y P Q R J (2*D.card) C (fun n => weight_cap_Y (S n) n) ?_ ?_ ?_ ?_
    · intro p a
      have hh := left' p a 1
      simp only [one_mul,mul_one] at hh
      dsimp [P,Q,C]
      omega
    · intro a d
      have hh := left' a d 2
      dsimp [P,R,C]
      omega
    · exact right_weight_Y S hs J f g q gi (fun n i hi => hc i (hs' n hi))
        (fun n i hi => hq i (hw n hi)) (fun n => qi.mono (hw n))
    · intro n
      have hh := charge_Y U f D E T ci vi h he n
      dsimp [P,Q,R,S,C]
      rw [Nat.mul_assoc 2 D.card]
      omega
  rintro ⟨H,l,hl,hper⟩
  obtain ⟨m,B,approx⟩ := periodic_mass_Y U H l hl hper
  have clean := left_weight_Y S hs ∅ (notMem_empty _) f
    (fun n i hi => ⟨(hp i (hs' n hi)).1,notMem_empty _⟩) (fun n => fi.mono (hs' n))
  refine irrational_Y P Q R J (2*E.card) ?_ ?_ ?_ ?_ l m B hl approx
  · intro p a
    have hh := clean p a 1
    simp at hh
    dsimp [P,Q]
    omega
  · intro a d
    have hh := clean a d 2
    simp at hh
    dsimp [P,R]
    omega
  · exact right_weight_Y S hs J f g q gi (fun n i hi => hc i (hs' n hi))
      (fun n i hi => hq i (hw n hi)) (fun n => qi.mono (hw n))
  · intro n
    have hh := charge_Y U f E E ∅ ci vi (fun x => by
      simp only [notMem_empty,if_false,add_zero]
      exact le_trans (Nat.le_add_right _ _) (h x)) (by simp) n
    simp only [sum_empty,add_zero] at hh
    dsimp [P,Q,R,S]
    rw [Nat.mul_assoc 2 E.card]
    omega

lemma resources_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C : ℕ)
    (miss : ∀ s, r s+C ≠ s+J)
    (D E T : Finset ℕ)
    (hd : 0 ∉ D) (hd' : ∀ i ∈ D, ∀ s, r s+C ≠ s+J+i)
    (h : ∀ x,
      (if x+J < r x+C then (1:ℕ) else 0)+(if x ∈ T then 1 else 0) ≤
      (if ∃ i, i+J < r i+C ∧ r i+C=x+J then 1 else 0) +
      (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0) +
      (if x ∈ E then 1 else 0)) :
    D.card+T.card < E.card ∧
    ¬ (∃ H l : ℕ, 0 < l ∧ ∀ x, H ≤ x → (x+l+J < r (x+l)+C ↔ x+J < r x+C)) := by
  let U (i : ℕ) := i+J < r i+C
  let f (i : ℕ) := r i+C-(i+J)
  let g (i : ℕ) := 2*r i-i
  let q (i : ℕ) := i+J-(r i+C)
  refine unsorted_Y U f g q (2*J) D E T hd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    change i+J < r i+C at hi
    dsimp [f]
    refine ⟨by omega,fun he => ?_⟩
    exact hd' _ he i (by omega)
  · intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [f] at he
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  · intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [f] at he
    exact row_inj_Y r hr (by omega)
  · intro i hi j hj he
    change i+J < r i+C at hi
    change j+J < r j+C at hj
    dsimp [f] at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  · intro i j he
    have := (hr i).1
    have := (hr j).1
    dsimp [g] at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  · intro i hi
    dsimp [g,f]
    dsimp [U] at hi
    omega
  · intro i hi
    have := miss i
    dsimp [U] at hi
    dsimp [g,q]
    have := (hr i).1
    omega
  · intro i hi j hj he
    change ¬ i+J < r i+C at hi
    change ¬ j+J < r j+C at hj
    dsimp [q] at he
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  · intro x
    have ec : (∃ i, U i ∧ i+f i=x) ↔ ∃ i, i+J < r i+C ∧ r i+C=x+J := by
      dsimp [U,f]
      constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
    have ev : (∃ i, U i ∧ i+2*f i=x) ↔ ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i := by
      dsimp [U,f]
      constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by omega⟩
    rw [if_congr ec rfl rfl,if_congr ev rfl rfl]
    by_cases e : x+J < r x+C <;> simpa only [U,e,if_true,if_false] using h x

lemma cover_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C : ℕ)
    (miss : ∀ s, r s+C ≠ s+J)
    (E : Finset ℕ) (he : ∀ x, x ∉ E → 2*C ≤ x ∧
      v ≤ a ((x+J-C)*(x+J-C)+x))
    (x : ℕ) : (if x+J < r x+C then (1:ℕ) else 0) ≤
      (if ∃ i, i+J < r i+C ∧ r i+C=x+J then 1 else 0) +
      (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0) +
      (if x ∈ E then 1 else 0) := by
  by_cases hx : x ∈ E
  · rw [if_pos hx]
    split <;> omega
  by_cases hs : x+J < r x+C
  · obtain ⟨h₁,h₂⟩ := he x hx
    obtain ⟨i,hi,h⟩ := earlier_Y r hr _ x (by omega) (by omega) h₂
    have hn := miss i
    by_cases h' : r i+C=x+J
    · have hc : ∃ i, i+J < r i+C ∧ r i+C=x+J := ⟨i,by omega,h'⟩
      rw [if_pos hc,if_pos hs]
      omega
    have hv : ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i := ⟨i,by omega,by omega⟩
    rw [if_pos hv,if_pos hs]
    omega
  rw [if_neg hs]
  omega

/-- For a missing nonpositive column of ones there is at most one exceptional
index (where the cell is zero), so the covering must be exact. -/
lemma exact_one_Y (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1) (j z : ℕ)
    (miss : ∀ s, r s ≠ s+j)
    (hz : ∀ x, x ≠ z → 1 ≤ a ((x+j)*(x+j)+x))
    (x : ℕ) : (if x+j < r x then (1:ℕ) else 0) =
      (if ∃ i, i+j < r i ∧ r i=x+j then 1 else 0) +
      (if ∃ i, i+j < r i ∧ 2*r i=x+2*j+i then 1 else 0) +
      (if x=z then 1 else 0) := by
  have hh (x : ℕ) : (if x+j < r x then (1:ℕ) else 0) ≤
      (if ∃ i, i+j < r i ∧ r i=x+j then 1 else 0) +
      (if ∃ i, i+j < r i ∧ 2*r i=x+2*j+i then 1 else 0) +
      (if x=z then 1 else 0) := by
    simpa using cover_Y r hr j 0 miss {z} (by
      intro t ht
      simp only [mem_singleton] at ht
      exact ⟨by omega,hz t ht⟩) x
  by_contra h
  have hc : (∅ : Finset ℕ).card + ({x} : Finset ℕ).card < ({z} : Finset ℕ).card := by
    refine (resources_Y r hr j 0 miss ∅ {z} {x} (notMem_empty _) (by simp) ?_).1
    intro t
    simp only [mem_singleton,add_zero]
    by_cases e : t=x
    · subst t
      rw [if_pos rfl]
      have := hh x
      omega
    rw [if_neg e,add_zero]
    exact hh t
  simp at hc

/-- On a diagonal aiming at a left-column record, any blocker of a candidate
with offset k is on an earlier diagonal with offset at least k. -/
lemma candidate_Y (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (s j k : ℕ)
    (low : 1 ≤ a ((s+(j+k))*(s+(j+k))+s))
    (pre : ∀ i, i < s → r i < i+j+k) : r s ≤ s+j+k := by
  by_contra! h
  obtain ⟨i,hi,he⟩ := earlier_Y r hr (s+(j+k)) s (by omega) (by omega) low
  have ht : i < s := by omega
  have := pre i ht
  omega

open scoped Classical

/-- If the first diagonal of the zero in column -j is z, the zero in
column -(j+k) has first diagonal at least z+k. -/
lemma zero_delay_Y (j : ℕ) : ∃ z : ℕ,
    (∀ x, x ≠ z → 1 ≤ a ((x+j)*(x+j)+x)) ∧
    (∀ s k, s < z+k → 1 ≤ a ((s+(j+k))*(s+(j+k))+s)) := by
  choose r hr using fun t => actual_left_rays t 0
  obtain ⟨u,u',hu⟩ := nonpositive_Q r hr
  have he (s d : ℕ) (h : s ≠ u d) : 1 ≤ a ((s+d)*(s+d)+s) := by
    by_contra! hh
    have hz : a ((s+d)*(s+d)+s)=0 := by omega
    have hr' := actual_left_injective (hr s).1 (by omega : s ≤ 2*(s+d))
      ((hr s).2.trans hz.symm)
    exact h (projection_inj_Y r hr s (u d) (Or.inl (by have := hu d; omega)))
  refine ⟨u j,fun x hx => he x j hx,?_⟩
  intro s k h
  apply he
  have := stream_gap_Q u' (by omega : j ≤ j+k)
  omega

/-- A missing column would force three consecutive left diagonals z,z+1,z+2
with respective distances one, two, three. The far endpoint of the second
and the center of the third both land at z+5. -/
lemma one_collision_Y (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1) (j : ℕ)
    (miss : ∀ s, r s ≠ s+j) : False := by
  obtain ⟨z,hz,hlow⟩ := zero_delay_Y j
  have eq := exact_one_Y r hr j z miss hz
  have before (x : ℕ) (hx : x < z) : r x ≤ x+j := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_contra! h
      have no₁ : ¬ ∃ i, i+j < r i ∧ r i=x+j := by
        rintro ⟨i,hi,h₁⟩
        have := ih i (by omega) (by omega)
        omega
      have no₂ : ¬ ∃ i, i+j < r i ∧ 2*r i=x+2*j+i := by
        rintro ⟨i,hi,h₁⟩
        have := ih i (by omega) (by omega)
        omega
      have := eq x
      rw [if_pos h, if_neg no₁, if_neg no₂, if_neg hx.ne] at this
      omega
  have first : r z=z+j+1 := by
    have h : z+j < r z := by
      by_contra! h'
      have := eq z
      rw [if_neg (not_lt.mpr h'),if_pos rfl] at this
      omega
    have := candidate_Y r hr z j 1 (hlow _ _ (by omega))
      (fun i hi => by have := before i hi; omega)
    omega
  have second : r (z+1)=z+1+j+2 := by
    have h : z+1+j < r (z+1) := by
      by_contra! h'
      have h₁ : ∃ i, i+j < r i ∧ r i=z+1+j := ⟨z,by omega,by omega⟩
      have := eq (z+1)
      rw [if_neg (not_lt.mpr h'),if_pos h₁] at this
      omega
    have ht := candidate_Y r hr (z+1) j 2 (hlow _ _ (by omega)) (by
      intro i hi
      rcases lt_or_ge i z with h'|h'
      · have := before i h'
        omega
      have hi' : i=z := by omega
      rw [hi']
      omega)
    by_contra! hn
    have := projection_inj_Y r hr (z+1) z (Or.inl (by omega))
    omega
  have third : r (z+2)=z+2+j+3 := by
    have h : z+2+j < r (z+2) := by
      by_contra! h'
      have h₁ : ∃ i, i+j < r i ∧ 2*r i=z+2+2*j+i := ⟨z,by omega,by omega⟩
      have := eq (z+2)
      rw [if_neg (not_lt.mpr h'),if_pos h₁] at this
      omega
    have ht := candidate_Y r hr (z+2) j 3 (hlow _ _ (by omega)) (by
      intro i hi
      rcases lt_or_ge i z with h'|h'
      · have := before i h'
        omega
      rcases (show i=z ∨ i=z+1 by omega) with rfl|hi'
      · omega
      rw [hi']
      omega)
    have h₁ : z+2+r z ≠ z+r (z+2) :=
      fun he => (show z+2 ≠ z by omega) (projection_inj_Y r hr _ _ (Or.inl he))
    have h₂ : z+2+r (z+1) ≠ z+1+r (z+2) :=
      fun he => (show z+2 ≠ z+1 by omega) (projection_inj_Y r hr _ _ (Or.inl he))
    omega
  have h₁ : ∃ i, i+j < r i ∧ r i=z+5+j := ⟨z+2,by omega,by omega⟩
  have h₂ : ∃ i, i+j < r i ∧ 2*r i=z+5+2*j+i := ⟨z+1,by omega,by omega⟩
  have := eq (z+5)
  rw [if_pos h₁,if_pos h₂] at this
  split at this <;> omega

lemma nonpositive_one_Y (c : ℤ) (hc : c ≤ 0) :
    ∃ n : ℕ, |c| ≤ n ∧ V n c=1 := by
  choose r hr using fun t => actual_left_rays t 1
  let j := (-c).toNat
  have he : ∃ s, r s=s+j := by
    by_contra! h
    exact one_collision_Y r hr j h
  obtain ⟨s,hs⟩ := he
  obtain ⟨h₁,h₂⟩ := hr s
  have hj : c = -(j:ℤ) := by dsimp [j]; omega
  refine ⟨r s,by rw [abs_le]; omega,?_⟩
  unfold V
  have hi : (r s:ℤ)^2+r s+c = ((r s*r s+s:ℕ) : ℤ) := by
    push_cast
    rw [pow_two]
    omega
  rw [hi,Int.toNat_natCast]
  exact h₂

/- Three missing columns and the tail translation identities. -/

open scoped Classical

lemma bounded_values_Y (f : ℕ → ℕ) (B : ℕ)
    (hi : ∀ x y, B ≤ x → B ≤ y → f x=f y → x=y) (v : ℕ) :
    ∃ H ≥ B, ∀ x, H ≤ x → v ≤ f x := by
  induction v with
  | zero => exact ⟨B,le_rfl,fun _ _ => Nat.zero_le _⟩
  | succ v ih =>
    obtain ⟨H,hb,h⟩ := ih
    by_cases hex : ∃ y, H ≤ y ∧ f y=v
    · obtain ⟨y,hy,he⟩ := hex
      refine ⟨y+1,by omega,?_⟩
      intro x hx
      have := h x (by omega)
      by_contra! hn
      have := hi x y (by omega) (by omega) (by omega)
      omega
    exact ⟨H,hb,fun x hx => by
      have := h x hx
      by_contra! hn
      exact hex ⟨x,hx,by omega⟩⟩

lemma tail_cells_Y (J C v : ℕ) :
    ∃ H, ∀ x, H ≤ x → 2*C ≤ x ∧ v ≤ a ((x+J-C)*(x+J-C)+x) := by
  let f (x : ℕ) := a ((x+J-C)*(x+J-C)+x)
  have hi (x y : ℕ) (hx : 2*C ≤ x) (hy : 2*C ≤ y) (h : f x=f y) : x=y := by
    by_contra hne
    apply distinct_on_conflict (by omega : x ≤ 2*(x+J-C))
      (by omega : y ≤ 2*(y+J-C)) (by omega) _ h
    right
    left
    dsimp
    omega
  obtain ⟨H,hb,h⟩ := bounded_values_Y f (2*C) hi v
  exact ⟨H,fun x hx => ⟨hb.trans hx,h x hx⟩⟩

lemma eventually_small_Y (P : ℕ → Prop) (B : ℕ)
    (h : ∀ T : Finset ℕ, (∀ x ∈ T, P x) → T.card < B) :
    ∃ H, ∀ x, H ≤ x → ¬ P x := by
  by_contra! hn
  have hh (n : ℕ) : ∃ T : Finset ℕ, T.card=n ∧ ∀ x ∈ T, P x := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨T,ht,hT⟩ := ih
      obtain ⟨x,hx,hp⟩ := hn (T.sup id + 1)
      have h' : x ∉ T := by
        intro hi
        have h₁ : x ≤ T.sup id := le_sup (f:=id) hi
        omega
      refine ⟨insert x T,by rw [card_insert_of_notMem h',ht],?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hp
      · exact hT y hy
  obtain ⟨T,ht,hT⟩ := hh B
  have := h T hT
  omega

/-- Missing a column forces an exact covering of a tail. -/
lemma exact_tail_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C : ℕ)
    (miss : ∀ s, r s+C ≠ s+J) :
    ∃ H, ∀ x, H ≤ x →
      (if x+J < r x+C then (1:ℕ) else 0) =
      (if ∃ i, i+J < r i+C ∧ r i+C=x+J then 1 else 0) +
      (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0) := by
  obtain ⟨B,hb⟩ := tail_cells_Y J C v
  let U (x : ℕ) := if x+J < r x+C then (1:ℕ) else 0
  let X (x : ℕ) := (if ∃ i, i+J < r i+C ∧ r i+C=x+J then (1:ℕ) else 0) +
      (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0)
  have hc (x : ℕ) : U x ≤ X x+(if x ∈ range B then 1 else 0) :=
    cover_Y r hr J C miss (range B) (fun t ht => hb t (by simpa using ht)) x
  have hs (T : Finset ℕ) (hT : ∀ x ∈ T, U x < X x) : T.card < B := by
    have he : (∅ : Finset ℕ).card+T.card < (range B).card := by
      refine (resources_Y r hr J C miss ∅ (range B) T (notMem_empty _) (by simp) ?_).1
      intro x
      change U x+(if x ∈ T then 1 else 0) ≤ X x+_
      by_cases hx : x ∈ T
      · rw [if_pos hx]
        exact (hT x hx).trans_le (Nat.le_add_right _ _)
      rw [if_neg hx, add_zero]
      exact hc x
    simpa using he
  obtain ⟨H,h⟩ := eventually_small_Y _ B hs
  refine ⟨H+B,?_⟩
  intro x hx
  have hi := hc x
  rw [if_neg (show x ∉ range B by simp; omega),add_zero] at hi
  exact le_antisymm hi (le_of_not_gt (h x (by omega)))

lemma narrow_band_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C D : ℕ) :
    ∃ H, ∀ i, i+J < r i+C+D → r i+C ≤ i+J → r i ≤ H := by
  induction D with
  | zero => exact ⟨0,fun _ _ _ => by omega⟩
  | succ D ih =>
    obtain ⟨H,h⟩ := ih
    by_cases hex : ∃ x, x+J=r x+C+D
    · obtain ⟨x,hx⟩ := hex
      refine ⟨H+r x,?_⟩
      intro i hi hi'
      by_cases h₁ : i+J < r i+C+D
      · have := h i h₁ hi'
        omega
      have := projection_inj_Y r hr i x (Or.inl (by omega))
      subst i
      omega
    exact ⟨H,fun i hi hi' => h i (by
      by_contra! hn
      exact hex ⟨i,by omega⟩) hi'⟩

lemma shifted_tail_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (J C D : ℕ) (miss : ∀ s, r s+(C+D) ≠ s+J) :
    ∃ H, ∀ x, H ≤ x →
      (if x+2*D+J < r (x+2*D)+C then (1:ℕ) else 0) =
      (if ∃ i, i+J < r i+C ∧ r i+C=x+D+J then 1 else 0) +
      (if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else 0) := by
  obtain ⟨H,h⟩ := exact_tail_Y r hr J (C+D) miss
  obtain ⟨B,hb⟩ := narrow_band_Y r hr J C D
  refine ⟨H+2*B+2*C+2*D+1,?_⟩
  intro x hx
  have hu : x+2*D+J < r (x+2*D)+(C+D) ↔ x+2*D+J < r (x+2*D)+C := by
    constructor
    · intro hk
      by_contra! hn
      have := hb (x+2*D) (by omega) hn
      omega
    · omega
  have hl : (∃ i, i+J < r i+(C+D) ∧ r i+(C+D)=x+2*D+J) ↔
      (∃ i, i+J < r i+C ∧ r i+C=x+D+J) := by
    constructor
    · rintro ⟨i,hi,he⟩
      refine ⟨i,?_,by omega⟩
      by_contra! hn
      have := hb i (by omega) hn
      omega
    · rintro ⟨i,hi,he⟩
      exact ⟨i,by omega,by omega⟩
  have hv : (∃ i, i+J < r i+(C+D) ∧ 2*(r i+(C+D))=x+2*D+2*J+i) ↔
      (∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i) := by
    constructor
    · rintro ⟨i,hi,he⟩
      refine ⟨i,?_,by omega⟩
      by_contra! hn
      have := hb i (by omega) hn
      omega
    · rintro ⟨i,hi,he⟩
      exact ⟨i,by omega,by omega⟩
  have hh := h (x+2*D) (by omega)
  rw [if_congr hu rfl rfl,if_congr hl rfl rfl,if_congr hv rfl rfl] at hh
  exact hh

lemma difference_Y (U L V : ℕ → ℕ) (H d : ℕ)
    (h : ∀ x, H ≤ x → U x=L x+V x)
    (hd : ∀ x, H ≤ x → U (x+2*d)=L (x+d)+V x)
    (x k : ℕ) (hx : H ≤ x) :
    U (x+d+k*d)+V (x+k*d)=U (x+d)+V x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := h (x+d+k*d) (by omega)
    have h₁ := hd (x+k*d) (by omega)
    rw [show x+k*d+d=x+d+k*d by omega] at h₁
    rw [Nat.succ_mul,show x+d+(k*d+d)=x+k*d+2*d by omega,
      show x+(k*d+d)=x+d+k*d by omega]
    omega

/-- Three translates of an exact covering force periodicity of the
first-diagonal indicator. -/
lemma periodic_Y (U L V : ℕ → ℕ) (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (bits : ∀ x, U x ≤ 1)
    (h : ∃ H, ∀ x, H ≤ x → U x=L x+V x)
    (ha' : ∃ H, ∀ x, H ≤ x → U (x+2*a)=L (x+a)+V x)
    (hb' : ∃ H, ∀ x, H ≤ x → U (x+2*b)=L (x+b)+V x) :
    ∃ H q, 0 < q ∧ ∀ x, H ≤ x → U (x+q)=U x := by
  obtain ⟨H₁,h₁⟩ := h
  obtain ⟨H₂,h₂⟩ := ha'
  obtain ⟨H₃,h₃⟩ := hb'
  let H := H₁+H₂+H₃
  let k := a*b
  let q := k*(b-a)
  have hh (x : ℕ) (hx : H ≤ x) : U x=L x+V x := h₁ _ (by dsimp [H] at hx; omega)
  have hdiff (x : ℕ) (hx : H ≤ x) : U (x+a+q)+U (x+b)=U (x+a)+U (x+b+q) := by
    have hg := difference_Y U L V H a hh
      (fun y hy => h₂ y (by dsimp [H] at hy; omega)) x (b*(b-a)) hx
    have hf := difference_Y U L V H b hh
      (fun y hy => h₃ y (by dsimp [H] at hy; omega)) x (a*(b-a)) hx
    rw [show b*(b-a)*a=q by dsimp [k,q]; ring] at hg
    rw [show a*(b-a)*b=q by dsimp [k,q]; ring] at hf
    omega
  have hstep (x n : ℕ) (hx : H ≤ x) :
      U (x+a+q)+U (x+a+n*(b-a))=U (x+a)+U (x+a+n*(b-a)+q) := by
    induction n with
    | zero => simp [add_comm]
    | succ n ih =>
      have hg := hdiff (x+n*(b-a)) (by omega)
      rw [show x+n*(b-a)+a=x+a+n*(b-a) by omega] at hg
      rw [Nat.succ_mul,show x+a+(n*(b-a)+(b-a))=x+n*(b-a)+b by omega]
      omega
  refine ⟨H+a,q,by dsimp [q,k]; exact Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega),?_⟩
  intro x hx
  have hg := hstep (x-a) k (by omega)
  rw [show x-a+a=x by omega] at hg
  change U (x+q)+U (x+q)=U x+U (x+q+q) at hg
  have := bits x
  have := bits (x+q)
  have := bits (x+q+q)
  omega

open scoped Classical

/-- The first-diagonal indicator at a missing column cannot be eventually
periodic. -/
lemma aperiodic_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v) (J C : ℕ)
    (miss : ∀ s, r s+C ≠ s+J) :
    ¬ (∃ H l : ℕ, 0 < l ∧ ∀ x, H ≤ x → (x+l+J < r (x+l)+C ↔ x+J < r x+C)) := by
  obtain ⟨B,hb⟩ := tail_cells_Y J C v
  refine (resources_Y r hr J C miss ∅ (range B) ∅ (notMem_empty _) (by simp) ?_).2
  intro x
  simp only [notMem_empty,if_false,add_zero]
  exact cover_Y r hr J C miss (range B) (fun t ht => hb t (by simpa using ht)) x

lemma three_offsets_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (J C a b : ℕ) (ha : 0 < a) (hab : a < b)
    (miss : ∀ s, r s+C ≠ s+J)
    (missa : ∀ s, r s+(C+a) ≠ s+J)
    (missb : ∀ s, r s+(C+b) ≠ s+J) : False := by
  let U (x : ℕ) := if x+J < r x+C then (1:ℕ) else 0
  let L (x : ℕ) := if ∃ i, i+J < r i+C ∧ r i+C=x+J then (1:ℕ) else 0
  let V' (x : ℕ) := if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then (1:ℕ) else 0
  have bits (x : ℕ) : U x ≤ 1 := by dsimp [U]; split <;> omega
  obtain ⟨H,q,hq,h⟩ := periodic_Y U L V' a b ha hab bits
    (exact_tail_Y r hr J C miss) (shifted_tail_Y r hr J C a missa)
    (shifted_tail_Y r hr J C b missb)
  apply aperiodic_Y r hr J C miss
  refine ⟨H,q,hq,?_⟩
  intro x hx
  have he := h x hx
  dsimp [U] at he
  split_ifs at he <;> omega

lemma occurs_at_Y {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=v)
    (c : ℤ) (s : ℕ) (hc : (s:ℤ)-r s=c) :
    ∃ n : ℕ, |c| ≤ n ∧ V n c=v := by
  subst c
  obtain ⟨hs,h⟩ := hr s
  refine ⟨r s,by rw [abs_le]; omega,?_⟩
  unfold V
  have hi : (r s:ℤ)^2+r s+((s:ℤ)-r s) = ((r s*r s+s:ℕ) : ℤ) := by
    push_cast
    ring
  rw [hi,Int.toNat_natCast]
  exact h

/-- Every value occurs in at least one of any three distinct columns.
In particular at most two columns can omit a prescribed value. -/
lemma three_columns_Y (v : ℕ) (c d e : ℤ) (hcd : c < d) (hde : d < e) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c=v) ∨
    (∃ n : ℕ, |d| ≤ n ∧ V n d=v) ∨
    (∃ n : ℕ, |e| ≤ n ∧ V n e=v) := by
  choose r hr using fun t => actual_left_rays t v
  by_contra h
  have mc (s : ℕ) : (s:ℤ)-r s ≠ c := fun he => h (Or.inl (occurs_at_Y r hr c s he))
  have md (s : ℕ) : (s:ℤ)-r s ≠ d :=
    fun he => h (Or.inr (Or.inl (occurs_at_Y r hr d s he)))
  have me (s : ℕ) : (s:ℤ)-r s ≠ e :=
    fun he => h (Or.inr (Or.inr (occurs_at_Y r hr e s he)))
  refine three_offsets_Y r hr (-c).toNat c.toNat (d-c).toNat (e-c).toNat
    (by omega) (by omega) ?_ ?_ ?_
  · intro s
    have := mc s
    omega
  · intro s
    have := md s
    omega
  · intro s
    have := me s
    omega

/-- Two-exception version in terms of the original triangle entries. -/
lemma all_but_two_Y (v : ℕ) : ∃ c d : ℤ, ∀ t : ℤ, t ≠ c → t ≠ d →
    ∃ n : ℕ, |t| ≤ n ∧ V n t=v := by
  let A (c : ℤ) := ∃ n : ℕ, |c| ≤ n ∧ V n c=v
  by_cases h : ∀ c, A c
  · exact ⟨0,0,fun t _ _ => h t⟩
  push Not at h
  obtain ⟨c,hc⟩ := h
  by_cases h : ∀ d, d ≠ c → A d
  · exact ⟨c,c,fun t ht _ => h t ht⟩
  push Not at h
  obtain ⟨d,hd,h₀⟩ := h
  have aux (a b t : ℤ) (hab : a < b) (ha : ¬ A a) (hb : ¬ A b)
      (hta : t ≠ a) (htb : t ≠ b) : A t := by
    rcases lt_or_gt_of_ne hta with ht|ht
    · exact (three_columns_Y v t a b ht hab).resolve_right (not_or.mpr ⟨ha,hb⟩)
    rcases lt_or_gt_of_ne htb with ht'|ht'
    · exact ((three_columns_Y v a t b ht ht').resolve_left ha).resolve_right hb
    exact ((three_columns_Y v a b t hab ht').resolve_left ha).resolve_left hb
  refine ⟨c,d,fun t ht ht' => ?_⟩
  rcases lt_or_gt_of_ne hd with h|h
  · exact aux d c t h h₀ hc ht' ht
  exact aux c d t h hc h₀ ht ht'

/-- The first positive value in the remaining, strictly positive columns. -/
def H1 : Prop := ∀ c : ℤ, 0 < c → ∃ n : ℕ, |c| ≤ n ∧ V n c = 1

/-- Repair a possible omission at the next value. All smaller values are
available everywhere. At the current value all columns other than the one
in question and at most one other column are known to have an occurrence. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k →
  (∀ v : ℕ, v < k → ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c = v) →
  ∀ c d : ℤ,
    (∀ t : ℤ, t ≠ c → t ≠ d → ∃ n : ℕ, |t| ≤ n ∧ V n t = k) →
    ∃ n : ℕ, |c| ≤ n ∧ V n c = k

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1.H2 := by
  intro h₁ h₂
  refine ⟨?_, fun d hd => (actual_right_diagonals blank_rows d hd).2.2,
    fun s hs => (actual_left_diagonals s hs).2.2⟩
  have all (k : ℕ) : ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c = k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h : k=0
      · subst k
        exact all_zero_columns_Q
      by_cases h' : k=1
      · subst k
        intro c
        rcases le_or_gt c 0 with hc|hc
        · exact nonpositive_one_Y c hc
        exact h₁ c hc
      obtain ⟨c,d,hcd⟩ := all_but_two_Y k
      have fix := h₂ k (by omega) ih
      intro t
      by_cases hc : t=c
      · subst t
        exact fix c d hcd
      by_cases hd : t=d
      · subst t
        exact fix d c (fun x h₁ h₂ => hcd x h₂ h₁)
      exact hcd t hc hd
  intro c k _
  exact all k c

end OMA.R_oeis_a286297_R1_H2_R1
