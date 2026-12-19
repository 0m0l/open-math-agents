import OMAStatements.S_oeis_a286297
import Mathlib


namespace OMA.GreedyQueens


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

end OMA.GreedyQueens


namespace OMA.GreedyQueens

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

theorem column_injective (c : ℤ) :
    Set.InjOn (fun r : ℕ => V r c) {r : ℕ | |c| ≤ r} := by
  intro r hr t ht he
  have column_repr (r : ℕ) (hr : |c| ≤ r) :
      ∃ s : ℕ, s ≤ 2*r ∧ (s:ℤ)-r=c ∧ V r c=a ((r*r+s : ℕ)) := by
    let s := ((r:ℤ)+c).toNat
    have hrc := (abs_le.mp hr).1
    have hs : (s:ℤ) = (r:ℤ)+c := Int.toNat_of_nonneg (by omega)
    have hv : s ≤ 2*r := by
      have hcr := (abs_le.mp hr).2
      omega
    refine ⟨s,hv,by omega,?_⟩
    unfold V
    congr 1
    have h : (r:ℤ)^2+r+c = ((r*r+s : ℕ):ℤ) := by
      simp only [Nat.cast_add,Nat.cast_mul,hs]
      ring
    rw [h,Int.toNat_natCast]
  obtain ⟨s,hs,hsc,hrv⟩ := column_repr r hr
  obtain ⟨u,hu,huc,htv⟩ := column_repr t ht
  by_contra hne
  apply distinct_on_conflict hs hu hne ?_ (hrv.symm.trans (he.trans htv))
  exact Or.inr (Or.inl (hsc.trans huc.symm))

end OMA.GreedyQueens


namespace OMA.GreedyProjection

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

end OMA.GreedyProjection


namespace OMA.GreedyQueens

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
  apply OMA.GreedyProjection.no_full_rows B c u v ?_ ?_ ?_ hu_eq hv_eq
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

end OMA.GreedyQueens

namespace OMA.R_oeis_a286297_R2

open OMA.S_oeis_a286297

/-- Every color occurs in each strictly negative column. -/
def H1 : Prop := ∀ c : ℤ, c < 0 →
  Set.SurjOn (fun r : ℕ => V r c) {r : ℕ | |c| ≤ r} Set.univ

/-- Every color occurs in each nonnegative column. -/
def H2 : Prop := ∀ c : ℤ, 0 ≤ c →
  Set.SurjOn (fun r : ℕ => V r c) {r : ℕ | |c| ≤ r} Set.univ

/-- Left diagonals follow from the finite set of earlier rays. For right
diagonals we also use that each color has arbitrarily late blank rows.
The two hypotheses concern column surjectivity. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a286297.main := by
  intro h1 h2
  refine ⟨?_, OMA.GreedyQueens.actual_right_diagonals OMA.GreedyQueens.blank_rows,
    OMA.GreedyQueens.actual_left_diagonals⟩
  intro c
  refine ⟨fun _ _ => Set.mem_univ _, OMA.GreedyQueens.column_injective c, ?_⟩
  rcases lt_or_ge c 0 with hc | hc
  · exact h1 c hc
  · exact h2 c hc

end OMA.R_oeis_a286297_R2

