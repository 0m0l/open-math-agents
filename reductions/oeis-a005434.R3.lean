import OMAStatements.S_oeis_a005434
import Mathlib

/-!
# A signed border window for the autocorrelation differences

The one-gap partition, cutting lemmas and notation below are adapted from
@Brean0 in reductions/oeis-a005434.R1.lean. The padding proof here uses
pointwise order on the binary alphabet. The second-gap bijection implements
the weight-two term described in problem desk note 2576029.
-/

namespace OMA.R_oeis_a005434_R3

open OMA.S_oeis_a005434 (a autocorrelation)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem basis :
  let signatures (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) := (insert n (s.erase 0)).min' (by simp)
  let lifted (p : ℕ) (s : Finset ℕ) := insert 0 (s.image (fun q => q+p))
  let peel (p : ℕ) (t : Finset ℕ) := (t.erase 0).image (fun i => i-p)
  (∀ n, a n = ((signatures n).filter fun s => 2*basic n s ≤ n).card +
      ∑ b ∈ Finset.range ((n+1)/2), a b) ∧
  (∀ n b, 2*b < n → ((signatures n).filter fun s => n-basic n s=b) =
      (signatures b).image (lifted (n-b))) ∧
  (∀ x q, 0 < q → q ≤ x → ∀ t,
     t ∈ signatures (q+x) ∧ basic (q+x) t = q ∧ x < 2*basic x (peel q t) ↔
       ∃ s ∈ signatures x, x < 2*basic x s ∧ q ∈ insert x s ∧ lifted q s = t) := by
  let window (w : ℕ → Bool) (n q : ℕ) : Prop :=
    ∀ j : ℕ, j + q < n → w j = w (j+q)

  have mem_autocorrelation (w : ℕ → Bool) (n q : ℕ) :
      q ∈ OMA.S_oeis_a005434.autocorrelation (fun j : Fin n => w j) ↔
        q < n ∧ window w n q := by
    simp only [OMA.S_oeis_a005434.autocorrelation, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hq,h⟩
      refine ⟨hq,fun j hj => ?_⟩
      exact h ⟨j,by omega⟩ hj
    · rintro ⟨hq,h⟩
      exact ⟨hq,fun j hj => h j.val hj⟩

  have periodic_mod {w : ℕ → Bool} {p : ℕ} (hp : ∀ j, w (j+p) = w j)
      (j : ℕ) : w j = w (j % p) := by
    by_cases h : p=0
    · simp [h]
    · induction j using Nat.strong_induction_on with
      | h j ih =>
        by_cases hj : j < p
        · rw [Nat.mod_eq_of_lt hj]
        · have e : j-p+p=j := by omega
          calc w j = w ((j-p)+p) := by rw [e]
               _ = w (j-p) := hp _
               _ = w ((j-p)%p) := ih _ (by omega)
               _ = w (j%p) := by nth_rw 2 [← e]; rw [Nat.add_mod_right]

  have window_shift {w : ℕ → Bool} {d : ℕ} (per : ∀ j, w (j+d)=w j)
      (n q : ℕ) : window w (n+d) (q+d) ↔ window w n q := by
    unfold window
    simp only [← Nat.add_assoc, Nat.add_lt_add_iff_right, per]

  let sig (w : ℕ → Bool) (n : ℕ) :=
    OMA.S_oeis_a005434.autocorrelation (fun j : Fin n => w j)

  let signatures (n : ℕ) : Finset (Finset ℕ) :=
    Finset.univ.image (@OMA.S_oeis_a005434.autocorrelation n)

  let pad (b p : ℕ) (u : ℕ → Bool) (c : Bool) (j : ℕ) : Bool :=
    if j%p < b then u (j%p) else c

  have pad_period (b p : ℕ) (u : ℕ → Bool) (c : Bool) (j : ℕ) :
      pad b p u c (j+p) = pad b p u c j := by simp [pad]

  have pad_head {b p : ℕ} (hbp : b≤p) (u : ℕ → Bool) (c : Bool) {j : ℕ} (hj : j<b) :
      pad b p u c j = u j := by simp [pad, Nat.mod_eq_of_lt (by omega : j<p),hj]

  have pad_middle {b p : ℕ} (u : ℕ → Bool) (c : Bool) {j : ℕ} (hb : b≤j) (hp : j<p) :
      pad b p u c j = c := by simp [pad, Nat.mod_eq_of_lt hp, Nat.not_lt_of_ge hb]

  /- If both paddings have a short period, each has one no longer than b.
     The two periodic strings would cross at the sum of those periods minus one. -/
  have extension {b k : ℕ} (hb : 0<b) (hk : 0<k) (u : ℕ → Bool) :
      ∃ w : ℕ → Bool, sig w (b+k+b) =
        insert 0 ((sig u b).image (fun j => j+(b+k))) := by
    have reduce (c : Bool) (q : ℕ) (hq : 0<q) (hpq : q<b+k)
        (win : window (pad b (b+k) u c) (b+k+b) q) :
        ∃ d : ℕ, 0<d ∧ d≤b ∧ window (pad b (b+k) u c) (b+k+b) d := by
      by_cases small : q≤b
      · exact ⟨q,hq,small,win⟩
      have constant (j : ℕ) (hj : j<b) : pad b (b+k) u c j = c := by
        induction j using Nat.strong_induction_on with
        | h j ih =>
          have hw := win j (by omega : j+q < b+k+b)
          rw [hw]
          by_cases early : j+q < b+k
          · exact pad_middle _ _ (by omega) early
          · let t := j+q-(b+k)
            have e : j+q=t+(b+k) := by dsimp [t]; omega
            rw [e,pad_period]
            exact ih t (by dsimp [t]; omega) (by dsimp [t]; omega)
      have allc (j : ℕ) : pad b (b+k) u c j = c := by
        rw [periodic_mod (pad_period _ _ _ _) j]
        have hi := Nat.mod_lt j (by omega : 0<b+k)
        by_cases sm : j%(b+k)<b
        · exact constant _ sm
        · exact pad_middle _ _ (by omega) hi
      exact ⟨1,by omega,hb,fun j _ => (allc j).trans (allc (j+1)).symm⟩
    have good : ∃ c : Bool, ∀ q : ℕ, 0<q → q<b+k →
        ¬ window (pad b (b+k) u c) (b+k+b) q := by
      by_contra! h
      have fail (c : Bool) : ∃ d : ℕ, 0<d ∧ d≤b ∧
          window (pad b (b+k) u c) (b+k+b) d := by
        obtain ⟨q,hq,hp,hwin⟩ := h c
        exact reduce c q hq hp hwin
      obtain ⟨d,hd,hdb,wd⟩ := fail false
      obtain ⟨e,he,heb,we⟩ := fail true
      have last (c : Bool) (r : ℕ) (hr : 0<r) (hrb : r≤b)
          (wr : window (pad b (b+k) u c) (b+k+b) r) : u (r-1) = c := by
        have h1 := wr (b+k-1) (by omega)
        rw [pad_middle _ _ (by omega) (by omega),
          show b+k-1+r=r-1+(b+k) by omega, pad_period,
          pad_head (by omega) _ _ (by omega)] at h1
        exact h1.symm
      have ha := wd (e-1) (by omega)
      have hc := we (d-1) (by omega)
      rw [pad_head (by omega) _ _ (by omega),last true e he heb we] at ha
      rw [pad_head (by omega) _ _ (by omega),last false d hd hdb wd,
        show d-1+e=e-1+d by omega] at hc
      simp only [pad] at ha hc
      by_cases h : (e-1+d) % (b+k) < b
      · rw [if_pos h] at ha hc
        exact Bool.false_ne_true (hc.trans ha.symm)
      · rw [if_neg h] at ha
        contradiction
    obtain ⟨c,noshort⟩ := good
    let w := pad b (b+k) u c
    have hsig : sig w b = sig u b := by
      have e : (fun j : Fin b => w j) = (fun j : Fin b => u j) := by
        funext j
        exact pad_head (by omega) u c j.isLt
      exact congrArg OMA.S_oeis_a005434.autocorrelation e
    refine ⟨w,?_⟩
    ext q
    simp only [Finset.mem_insert,Finset.mem_image]
    by_cases h₀ : q = 0
    · subst q
      simp [sig,mem_autocorrelation,window,show 0<b+k+b by omega]
    · by_cases hsmall : q<b+k
      · have hnot : q ∉ sig w (b+k+b) := by
          intro hm
          exact noshort q (by omega) hsmall ((mem_autocorrelation ..).mp hm).2
        constructor
        · exact fun h => False.elim (hnot h)
        · rintro (h | ⟨j,_,hj⟩) <;> omega
      · let r := q-(b+k)
        have e : q=r+(b+k) := by dsimp [r]; omega
        have eqv : q ∈ sig w (b+k+b) ↔ r ∈ sig w b := by
          rw [e,show b+k+b=b+(b+k) by omega]
          simp only [sig,mem_autocorrelation,Nat.add_lt_add_iff_right]
          rw [window_shift (w:=w) (d:=b+k) (pad_period b (b+k) u c)]
        rw [eqv,hsig]
        constructor
        · exact fun hr => Or.inr ⟨r,hr,e.symm⟩
        · rintro (h | ⟨j,hj,hj'⟩)
          · omega
          · rwa [show r=j by omega]

  let basic (n : ℕ) (s : Finset ℕ) : ℕ :=
    (insert n (s.erase 0)).min' (by simp)

  have basic_le_length (n : ℕ) (s : Finset ℕ) : basic n s ≤ n := by
    apply Finset.min'_le
    simp

  have basic_le {n q : ℕ} {s : Finset ℕ} (hq : q≠0) (hs : q∈s) : basic n s ≤ q := by
    apply Finset.min'_le
    simp [hq,hs]

  have basic_mem {n : ℕ} {s : Finset ℕ} (hs : basic n s < n) : basic n s ∈ s := by
    have h := Finset.min'_mem (insert n (s.erase 0)) (by simp)
    change basic n s ∈ insert n (s.erase 0) at h
    simp only [Finset.mem_insert,Finset.mem_erase] at h
    exact (h.resolve_left (ne_of_lt hs)).2

  have sig_exists (n : ℕ) (s : Finset ℕ) : s ∈ signatures n ↔ ∃ w : ℕ → Bool, sig w n = s := by
    classical
    constructor
    · intro hm
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hm
      let w (i : ℕ) := if h : i<n then u ⟨i,h⟩ else false
      exact ⟨w,congrArg OMA.S_oeis_a005434.autocorrelation (funext fun j => dif_pos j.isLt)⟩
    · rintro ⟨w,rfl⟩
      exact Finset.mem_image.mpr ⟨fun i => w i,Finset.mem_univ _,rfl⟩

  let lifted (p : ℕ) (s : Finset ℕ) := insert 0 (s.image (fun q => q+p))

  have lift_basic {p n : ℕ} (hp : 0<p) (hpn : p<n) {s : Finset ℕ} (hs : 0∈s) :
      basic n (lifted p s) = p := by
    apply le_antisymm
    · apply basic_le (by omega)
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨0,hs, Nat.zero_add p⟩
    · apply Finset.le_min'
      intro q h
      simp only [Finset.mem_insert,Finset.mem_erase,lifted,Finset.mem_image] at h
      rcases h with rfl | ⟨hq, e | ⟨j,_,hj⟩⟩ <;> omega

  have lifted_injective {p : ℕ} (hp : 0<p) : Function.Injective (lifted p) := by
    intro s t h
    ext j
    have hh : j+p ∈ lifted p s ↔ j+p ∈ lifted p t := by rw [h]
    simp only [lifted,Finset.mem_insert,Finset.mem_image,show j+p≠0 by omega,false_or,Nat.add_left_inj] at hh
    simpa using hh

  have cut_spectrum {p b : ℕ} (hp : 0<p) (hb : 0<b) (w : ℕ → Bool)
      (base : basic (p+b) (sig w (p+b)) = p) :
      sig w (p+b) = lifted p (sig w b) := by
    have pp := basic_mem (by omega : basic (p+b) (sig w (p+b)) < p+b)
    rw [base] at pp
    have win := ((mem_autocorrelation ..).mp pp).2
    ext q
    simp only [lifted,Finset.mem_insert,Finset.mem_image]
    by_cases hz : q=0
    · subst q
      simp [sig,mem_autocorrelation,window,show 0<p+b by omega]
    · constructor
      · intro h
        have lt := ((mem_autocorrelation ..).mp h).1
        have lb := basic_le (n:=p+b) hz h
        let r := q-p
        have eqn : r+p=q := by dsimp [r]; omega
        refine Or.inr ⟨r,(mem_autocorrelation ..).mpr ⟨by omega,?_⟩,eqn⟩
        intro j hj
        have he := ((mem_autocorrelation ..).mp h).2 j (by omega)
        exact he.trans (by simpa [← Nat.add_assoc,eqn,Nat.add_assoc] using (win (j+r) (by omega)).symm)
      · rintro (h | ⟨r,hr,rfl⟩)
        · contradiction
        · obtain ⟨hlt,hw⟩ := (mem_autocorrelation ..).mp hr
          apply (mem_autocorrelation ..).mpr
          refine ⟨by omega,fun j hj => ?_⟩
          exact (hw j (by omega)).trans (by simpa [Nat.add_assoc] using win (j+r) (by omega))

  /- A nonempty unbordered word models the length-zero member of the border classes. -/
  have unbordered (n : ℕ) (hn : 0<n) : sig (fun j => decide (j=0)) n = {0} := by
    ext q
    rw [show (q ∈ sig (fun j => decide (j=0)) n) ↔ _ from mem_autocorrelation (fun j => decide (j=0)) n q,Finset.mem_singleton]
    constructor
    · rintro ⟨hq,hw⟩
      have eq := hw 0 (by simpa using hq)
      simpa using eq.symm
    · rintro rfl
      exact ⟨hn,fun j _ => by simp⟩

  have zero_mem_sig {n : ℕ} (hn : 0<n) (w : ℕ→Bool) : 0 ∈ sig w n :=
    (mem_autocorrelation ..).mpr ⟨hn,fun _ _ => by simp⟩

  have free_fiber {n b : ℕ} (h : 2*b<n) :
      ((signatures n).filter fun s => n-basic n s=b) = (signatures b).image (lifted (n-b)) := by
    classical
    let p := n-b
    have hp : 0<p := by dsimp [p]; omega
    have hn : 0<n := by omega
    have eqn : n=p+b := by dsimp [p]; omega
    have he : ((signatures n).filter fun s => n-basic n s=b) =
        (signatures b).image (lifted p) := by
      ext s
      constructor
      · intro mem
        obtain ⟨hs,hb⟩ := Finset.mem_filter.mp mem
        apply Finset.mem_image.mpr
        obtain ⟨w,rfl⟩ := (sig_exists ..).mp hs
        have hl := basic_le_length n (sig w n)
        have hb' : basic n (sig w n)=p := by dsimp [p]; omega
        refine ⟨sig w b, (sig_exists ..).mpr ⟨w,rfl⟩,?_⟩
        by_cases b0 : b=0
        · subst b0
          have h0 : sig w 0 = ∅ := by ext j; simp [sig,mem_autocorrelation]
          rw [h0]
          simp only [lifted,Finset.image_empty,Finset.insert_empty]
          ext q
          rw [Finset.mem_singleton]
          constructor
          · rintro rfl
            exact zero_mem_sig hn w
          · intro hq
            by_contra hne
            have := basic_le (n:=n) hne hq
            have hlt := ((mem_autocorrelation ..).mp hq).1
            omega
        · have hbase : basic (p+b) (sig w (p+b))=p := eqn ▸ hb'
          exact (eqn ▸ cut_spectrum hp (by omega : 0<b) w hbase).symm
      · intro mem
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp mem
        apply Finset.mem_filter.mpr
        obtain ⟨w,rfl⟩ := (sig_exists ..).mp ht
        by_cases b0 : b=0
        · subst b0
          have h0 : sig w 0 = ∅ := by ext j; simp [sig,mem_autocorrelation]
          rw [h0]
          simp only [lifted,Finset.image_empty,Finset.insert_empty]
          refine ⟨(sig_exists ..).mpr ⟨fun j => decide (j=0),unbordered n hn⟩,?_⟩
          simp [basic]
        · let k := p-b
          have hk : 0<k := by dsimp [k,p]; omega
          have hpk : b+k=p := by dsimp [k,p]; omega
          obtain ⟨v,hv⟩ := extension (by omega : 0<b) hk w
          change sig v (b+k+b) = lifted (b+k) (sig w b) at hv
          rw [hpk,← eqn] at hv
          refine ⟨(sig_exists ..).mpr ⟨v,hv⟩,?_⟩
          rw [lift_basic hp (by omega) (zero_mem_sig (by omega) w)]
          omega
    exact he

  have fiber_long {n b : ℕ} (h : 2*b<n) :
      ((signatures n).filter fun s => n-basic n s=b).card = a b := by
    rw [free_fiber h,Finset.card_image_of_injective _ (lifted_injective (by omega))]
    rfl

  /- Count spectra whose least positive period (or the unbordered sentinel) is at most n/2. -/
  let low (n : ℕ) := ((signatures n).filter fun s => 2*basic n s≤n).card

  /- The long basic-period count of Rivals and Rahmann, with an explicit binary realization. -/
  have partition (n : ℕ) : a n = low n + ∑ b ∈ Finset.range ((n+1)/2), a b := by
    have hs := Finset.sum_card_fiberwise_eq_card_filter (signatures n) (Finset.range ((n+1)/2))
      (fun s => n-basic n s)
    have hset : (signatures n).filter (fun s => n-basic n s ∈ Finset.range ((n+1)/2)) =
        (signatures n).filter (fun s => ¬2*basic n s≤n) := by
      apply Finset.filter_congr
      intro s _
      have := basic_le_length n s
      simp only [Finset.mem_range]
      omega
    rw [hset] at hs
    have ha : (∑ b ∈ Finset.range ((n+1)/2),
          ((signatures n).filter fun s => n-basic n s=b).card) =
        ∑ b ∈ Finset.range ((n+1)/2), a b := by
      apply Finset.sum_congr rfl
      intro b hb
      exact fiber_long (by have := Finset.mem_range.mp hb; omega)
    rw [ha] at hs
    rw [hs]
    exact (Finset.card_filter_add_card_filter_not (s:=signatures n) (fun s => 2*basic n s≤n)).symm

  let peel (p : ℕ) (t : Finset ℕ) := (t.erase 0).image (fun i => i-p)
  have inverse {q : ℕ} (hq : 0 < q) (s : Finset ℕ) : peel q (lifted q s) = s := by
    ext j
    simp only [peel,lifted,Finset.mem_image,Finset.mem_erase,Finset.mem_insert]
    constructor
    · rintro ⟨k,hk,h⟩
      rcases hk with ⟨hk,he|⟨u,hu,rfl⟩⟩
      · contradiction
      rw [Nat.add_sub_cancel] at h
      subst j
      exact hu
    · intro hj
      exact ⟨j+q,⟨by omega,Or.inr ⟨j,hj,rfl⟩⟩,Nat.add_sub_cancel _ _⟩
  refine ⟨partition,fun _ _ h => free_fiber h,?_⟩
  intro x q hq hqx t
  change t ∈ signatures (q+x) ∧ basic (q+x) t = q ∧ x < 2*basic x (peel q t) ↔
       ∃ s ∈ signatures x, x < 2*basic x s ∧ q ∈ insert x s ∧ lifted q s = t
  constructor
  · rintro ⟨ht,hb,hl⟩
    obtain ⟨w,rfl⟩ := (sig_exists ..).mp ht
    have e := cut_spectrum hq (by omega : 0<x) w hb
    rw [e,inverse hq] at hl
    refine ⟨sig w x,(sig_exists ..).mpr ⟨w,rfl⟩,hl,?_,e.symm⟩
    by_cases h : q=x
    · exact Finset.mem_insert.mpr (.inl h)
    have hm := basic_mem (by rw [hb]; omega : basic (q+x) (sig w (q+x)) < q+x)
    rw [hb] at hm
    exact Finset.mem_insert.mpr (.inr ((mem_autocorrelation ..).mpr
      ⟨by omega,fun j hj => ((mem_autocorrelation ..).mp hm).2 j (by omega)⟩))
  · rintro ⟨s,hs,hl,hper,rfl⟩
    obtain ⟨u,rfl⟩ := (sig_exists ..).mp hs
    let w (j : ℕ) := if j<x then u j else u (j-q)
    have head : sig w x = sig u x := by
      apply congrArg (@autocorrelation x)
      funext j
      exact if_pos j.isLt
    have per : window w (q+x) q := by
      intro j hj
      simp only [w,if_pos (show j<x by omega)]
      split
      · rcases Finset.mem_insert.mp hper with h|h
        · omega
        · exact ((mem_autocorrelation ..).mp h).2 j (by omega)
      · simp
    have base : basic (q+x) (sig w (q+x)) = q := by
      have hm : q ∈ sig w (q+x) := (mem_autocorrelation ..).mpr ⟨by omega,per⟩
      apply le_antisymm (basic_le (by omega) hm)
      by_contra! h
      let k := basic (q+x) (sig w (q+x))
      have hk : k < q := h
      have hk0 : 0<k := by
        have hmin := Finset.min'_mem (insert (q+x) ((sig w (q+x)).erase 0)) (by simp)
        change k ∈ insert (q+x) ((sig w (q+x)).erase 0) at hmin
        simp only [Finset.mem_insert,Finset.mem_erase] at hmin
        omega
      have hkm : k ∈ sig w (q+x) := basic_mem (by change k < q+x; omega)
      have wk := ((mem_autocorrelation ..).mp hkm).2
      have h1 : k ∈ sig w x := (mem_autocorrelation ..).mpr
        ⟨by omega,fun j hj => wk j (by omega)⟩
      have h2 : q-k ∈ sig w x := by
        apply (mem_autocorrelation ..).mpr
        refine ⟨by omega,fun j hj => ?_⟩
        have aux := wk (j+(q-k)) (by omega)
        rw [show j+(q-k)+k=j+q by omega] at aux
        exact (per j (by omega)).trans aux.symm
      rw [head] at h1 h2
      have le1 := basic_le (n:=x) (by omega) h1
      have le2 := basic_le (n:=x) (by omega) h2
      omega
    have eq := cut_spectrum hq (by omega : 0<x) w base
    rw [head] at eq
    rw [inverse hq]
    exact ⟨(sig_exists ..).mpr ⟨w,eq⟩,by rw [← eq,base],hl⟩

/- Starting at length b with period p (the sentinel b is allowed), append
   a free gap g>b and then the gap g+p. The result has length b+2g+p.
   The two minimal positive periods in succession recover every parameter. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem count_two :
  let signatures (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) := (insert n (s.erase 0)).min' (by simp)
  let peel (p : ℕ) (t : Finset ℕ) := (t.erase 0).image (fun i => i-p)
  let triples (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : Finset ℕ, ℕ) :=
    (Finset.range (N+1)).sigma fun b => (signatures b).sigma fun s => insert b s
  let offset (z : Σ _ : ℕ, Σ _ : Finset ℕ, ℕ) := 3*z.1 + z.2.2
  let term (n t : ℕ) : ℤ := if t+2 ≤ n ∧ (n-t)%2 = 0 then 1 else 0
  let B (N n : ℕ) : ℤ := ∑ z ∈ triples N, term n (offset z)
  let T (n : ℕ) : ℤ := ((signatures n).filter fun t =>
    let q := basic n t
    2*q ≤ n ∧ 2*basic (n-q) (peel q t) ≤ n-q).card
  let A (n : ℕ) : ℤ := ∑ b ∈ Finset.range ((n+1)/2), (a b : ℤ)
  ∀ N n : ℕ, 0 < n → n ≤ N → (a n : ℤ) = A n + B N n + T n := by
  intro signatures basic peel triples offset term B T A N n hn hnN
  let lifted (p : ℕ) (s : Finset ℕ) := insert 0 (s.image (fun q => q+p))
  have facts :
    (∀ n, a n = ((signatures n).filter fun s => 2*basic n s ≤ n).card +
        ∑ b ∈ Finset.range ((n+1)/2), a b) ∧
    (∀ n b, 2*b < n → ((signatures n).filter fun s => n-basic n s=b) =
        (signatures b).image (lifted (n-b))) ∧
    (∀ x q, 0 < q → q ≤ x → ∀ t,
       t ∈ signatures (q+x) ∧ basic (q+x) t = q ∧ x < 2*basic x (peel q t) ↔
         ∃ s ∈ signatures x, x < 2*basic x s ∧ q ∈ insert x s ∧ lifted q s = t) := basis
  obtain ⟨parts,free,short⟩ := facts
  have bounds (m : ℕ) (s : Finset ℕ) : basic m s ≤ m ∧ (0 < m → 0<basic m s) := by
    constructor
    · apply Finset.min'_le
      simp
    intro hm
    have ht := Finset.min'_mem (insert m (s.erase 0)) (by simp)
    change basic m s ∈ insert m (s.erase 0) at ht
    simp only [Finset.mem_insert,Finset.mem_erase] at ht
    omega
  have inv {q : ℕ} (hq : 0 < q) (s : Finset ℕ) : peel q (lifted q s) = s := by
    ext j
    simp only [peel,lifted,Finset.mem_image,Finset.mem_erase,Finset.mem_insert]
    constructor
    · rintro ⟨k,⟨hk,he|⟨u,hu,rfl⟩⟩,h⟩
      · contradiction
      rw [Nat.add_sub_cancel] at h
      subst j
      exact hu
    · intro hj
      exact ⟨j+q,⟨by omega,Or.inr ⟨j,hj,rfl⟩⟩,Nat.add_sub_cancel _ _⟩
  let src := (triples N).filter fun z => offset z + 2 ≤ n ∧ (n-offset z)%2 = 0
  let low := (signatures n).filter fun t => 2*basic n t ≤ n
  let small (t : Finset ℕ) :=
    2*basic (n-basic n t) (peel (basic n t) t) ≤ n-basic n t
  let dst := low.filter fun t => ¬ small t
  let enc (z : Σ _ : ℕ, Σ _ : Finset ℕ, ℕ) :=
    let g := (n-z.1-z.2.2)/2
    lifted (g+z.2.2) (lifted g z.2.1)
  let dec (t : Finset ℕ) : Σ _ : ℕ, Σ _ : Finset ℕ, ℕ :=
    let q := basic n t
    let x := n-q
    let s := peel q t
    let g := basic x s
    ⟨x-g,peel g s,q-g⟩
  have recover (z) (hz : z ∈ src) : enc z ∈ dst ∧ dec (enc z) = z := by
    rcases z with ⟨b,s,p⟩
    simp only [src,Finset.mem_filter,triples,Finset.mem_sigma,offset,Finset.mem_range] at hz
    obtain ⟨⟨_,hs,hp⟩,ht,hmod⟩ := hz
    have hpb : p≤b := by
      rcases Finset.mem_insert.mp hp with he|hm
      · exact he.le
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).le
    let g := (n-b-p)/2
    let x := g+b
    let q := g+p
    have hg : b<g := by unfold g; omega
    have hbg : x-b=g := by unfold x; omega
    have hfx : 2*b<x := by unfold x; omega
    have he : q+x=n := by unfold q x g; omega
    have hq : 0<q := by unfold q; omega
    have hqx : q≤x := by unfold q x; omega
    have hf := free x b hfx
    rw [hbg] at hf
    have hh := Finset.mem_filter.mp
      (show lifted g s ∈ (signatures x).filter (fun t => x-basic x t=b) by
        rw [hf]
        exact Finset.mem_image.mpr ⟨s,hs,rfl⟩)
    have hhg : basic x (lifted g s) = g := by
      have := (bounds x (lifted g s)).1
      have := hh.2
      omega
    have hm : q ∈ insert x (lifted g s) := by
      rcases Finset.mem_insert.mp hp with h|h
      · exact Finset.mem_insert.mpr (.inl (by unfold q x; omega))
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨p,h,by unfold q; omega⟩
    have h := (short x q hq hqx (lifted q (lifted g s))).mpr
      ⟨_,hh.1,by omega,hm,rfl⟩
    rw [he] at h
    obtain ⟨htn,hq',hl⟩ := h
    change lifted q (lifted g s) ∈ dst ∧ dec (lifted q (lifted g s)) = ⟨b,s,p⟩
    have hsx : n-q=x := by omega
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htn,by omega⟩,?_⟩
      unfold small
      rw [hq',hsx]
      exact not_le.mpr hl
    · dsimp only [dec]
      rw [hq',hsx,inv hq,hhg,inv (by omega : 0<g),
        show x-g=b by omega,show q-g=p by unfold q; omega]
  have onto (t) (ht : t ∈ dst) : ∃ z ∈ src, enc z = t := by
    obtain ⟨ht',hl⟩ := Finset.mem_filter.mp ht
    obtain ⟨htn,hshort⟩ := Finset.mem_filter.mp ht'
    let q := basic n t
    let x := n-q
    have hq : 0<q := (bounds n t).2 hn
    have hqx : q≤x := by unfold x q; omega
    have hn' : q+x=n := by unfold x; omega
    have h := short x q hq hqx t
    rw [hn'] at h
    obtain ⟨s,hs,hg',hp,hst⟩ :=
      h.mp ⟨htn,rfl,lt_of_not_ge hl⟩
    let g := basic x s
    let b := x-g
    have hg : g≤x := (bounds x s).1
    have hlx : x<2*g := hg'
    have hbg : x-b=g := by unfold b; omega
    have hf := free x b (by unfold b; omega)
    rw [hbg] at hf
    have hw : s ∈ (signatures b).image (lifted g) := by
      rw [← hf]
      exact Finset.mem_filter.mpr ⟨hs,rfl⟩
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hw
    let p := q-g
    have hpair : g≤q ∧ p ∈ insert b w := by
      rw [← he] at hp
      simp only [lifted,Finset.mem_insert,Finset.mem_image] at hp
      rcases hp with h|h|⟨j,hj,h⟩
      · exact ⟨by omega,Finset.mem_insert.mpr (.inl (by unfold p b; omega))⟩
      · omega
      · exact ⟨by omega,Finset.mem_insert.mpr (.inr (by rwa [show p=j by unfold p; omega]))⟩
    have hqg := hpair.1
    have hx : g+b=x := by unfold b; omega
    have heq : g+p=q := by unfold p; omega
    refine ⟨⟨b,w,p⟩,?_,?_⟩
    · simp only [src,Finset.mem_filter,triples,Finset.mem_sigma,offset,Finset.mem_range]
      exact ⟨⟨by omega,hw,hpair.2⟩,by omega,by omega⟩
    · change lifted ((n-b-p)/2+p) (lifted ((n-b-p)/2) w) = t
      rw [show (n-b-p)/2=g by omega,heq,he,hst]
  have bij : src.card = dst.card := by
    apply Finset.card_bij (fun z _ => enc z)
    · exact fun z hz => (recover z hz).1
    · intro z hz z' hz' h
      exact (recover z hz).2.symm.trans ((congrArg dec h).trans (recover z' hz').2)
    · intro t ht
      obtain ⟨z,hz,h⟩ := onto t ht
      exact ⟨z,hz,h⟩
  have hB : B N n = (src.card:ℤ) := by
    simp only [B,term,src,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hT : T n = ((low.filter small).card:ℤ) := by
    simp only [T,low,small,Finset.filter_filter]
  have hs : (a n:ℤ) = low.card + A n := by
    have e := congrArg (fun m : ℕ => (m:ℤ)) (parts n)
    push_cast at e
    exact e
  have hsum : (low.filter small).card + dst.card = low.card :=
    Finset.card_filter_add_card_filter_not small
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem margin :
  let signatures (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) := (insert n (s.erase 0)).min' (by simp)
  let peel (p : ℕ) (t : Finset ℕ) := (t.erase 0).image (fun i => i-p)
  let triples (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : Finset ℕ, ℕ) :=
    (Finset.range (N+1)).sigma fun b => (signatures b).sigma fun s => insert b s
  let offset (z : Σ _ : ℕ, Σ _ : Finset ℕ, ℕ) := 3*z.1 + z.2.2
  let J (N : ℕ) : ℤ := ∑ z ∈ triples N,
    if N ≤ offset z + 13 ∧ offset z + 2 ≤ N then
      if (N-offset z)%2 = 0 then (1:ℤ) else -1
    else 0
  let T (n : ℕ) : ℤ := ((signatures n).filter fun t =>
    let q := basic n t
    2*q ≤ n ∧ 2*basic (n-q) (peel q t) ≤ n-q).card
  let R (N : ℕ) := T N - T (N-1) - T (N-12) + T (N-13) +
    if N%2 = 0 then (0 : ℤ) else (a (N/2) : ℤ) - a ((N-13)/2)
  ∀ N : ℕ, 14 ≤ N →
    (a N:ℤ) - a (N-1) - a (N-12) + a (N-13) = J N + R N := by
  intro signatures basic peel triples offset J T R N hN
  let term (n t : ℕ) : ℤ := if t+2 ≤ n ∧ (n-t)%2 = 0 then 1 else 0
  let B (N n : ℕ) : ℤ := ∑ z ∈ triples N, term n (offset z)
  let A (n : ℕ) : ℤ := ∑ b ∈ Finset.range ((n+1)/2), (a b : ℤ)
  have count : ∀ n : ℕ, 0 < n → n ≤ N → (a n : ℤ) = A n + B N n + T n :=
    count_two N
  have window (t : ℕ) :
      term N t - term (N-1) t - term (N-12) t + term (N-13) t =
        if N ≤ t + 13 ∧ t + 2 ≤ N then
          if (N-t)%2 = 0 then (1:ℤ) else -1
        else 0 := by
    unfold term
    split_ifs <;> omega
  have weight : B N N - B N (N-1) - B N (N-12) + B N (N-13) = J N := by
    simp only [B,J,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    exact window _
  have half : A N - A (N-1) - A (N-12) + A (N-13) =
      if N%2 = 0 then (0 : ℤ) else (a (N/2) : ℤ) - a ((N-13)/2) := by
    unfold A
    split
    · rw [show (N+1)/2=(N-1+1)/2 by omega,
          show (N-12+1)/2=(N-13+1)/2 by omega]
      ring
    · rw [show (N-1+1)/2=N/2 by omega,show (N+1)/2=N/2+1 by omega,
          show (N-13+1)/2=(N-13)/2 by omega,
          show (N-12+1)/2=(N-13)/2+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
      ring
  rw [count N (by omega) le_rfl,count (N-1) (by omega) (by omega),
    count (N-12) (by omega) (by omega),count (N-13) (by omega) (by omega)]
  unfold R
  rw [← half,← weight]
  ring

/-- Signed window estimate. A triple consists of a length b, one spectrum at
    that length and a period p including the sentinel b. The complementary
    border r=b-p gives the equivalent offset 4b-r. -/
def H1 : Prop :=
  let signatures (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let triples (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : Finset ℕ, ℕ) :=
    (Finset.range (N+1)).sigma fun b => (signatures b).sigma fun s => insert b s
  let offset (z : Σ _ : ℕ, Σ _ : Finset ℕ, ℕ) := 3*z.1 + z.2.2
  let J (N : ℕ) : ℤ := ∑ z ∈ triples N,
    if N ≤ offset z + 13 ∧ offset z + 2 ≤ N then
      if (N-offset z)%2 = 0 then (1:ℤ) else -1
    else 0
  let U (x : ℕ) : ℤ := ∑ b ∈ Finset.range (x+1), (a b : ℤ)
  let c (N : ℕ) := min (U (N/8)) (U (N/8) / 5 + 2 * U (N/10))
  ∀ N : ℕ, 14 ≤ N →
    if N%2 = 0 then c N ≤ J N else -(11*U (N/8)) < 4*J N

/-- Two consecutive short gaps. Peel off the smallest positive period q,
    and keep the spectrum only if the new smallest period is also short.
    The half-length correction is present only for odd lengths. -/
def H2 : Prop :=
  let signatures (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) := (insert n (s.erase 0)).min' (by simp)
  let peel (p : ℕ) (t : Finset ℕ) := (t.erase 0).image (fun i => i-p)
  let T (n : ℕ) : ℤ := ((signatures n).filter fun t =>
    let q := basic n t
    2*q ≤ n ∧ 2*basic (n-q) (peel q t) ≤ n-q).card
  let R (N : ℕ) := T N - T (N-1) - T (N-12) + T (N-13) +
    if N%2 = 0 then (0 : ℤ) else (a (N/2) : ℤ) - a ((N-13)/2)
  let U (x : ℕ) : ℤ := ∑ b ∈ Finset.range (x+1), (a b : ℤ)
  let c (N : ℕ) := min (U (N/8)) (U (N/8) / 5 + 2 * U (N/10))
  ∀ N : ℕ, 14 ≤ N →
    if N%2 = 0 then -c N < R N else 11*U (N/8) ≤ 4*R N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005434.main := by
  intro first second n hn
  let signatures (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) := (insert n (s.erase 0)).min' (by simp)
  let peel (p : ℕ) (t : Finset ℕ) := (t.erase 0).image (fun i => i-p)
  let triples (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : Finset ℕ, ℕ) :=
    (Finset.range (N+1)).sigma fun b => (signatures b).sigma fun s => insert b s
  let offset (z : Σ _ : ℕ, Σ _ : Finset ℕ, ℕ) := 3*z.1 + z.2.2
  let J (N : ℕ) : ℤ := ∑ z ∈ triples N,
    if N ≤ offset z + 13 ∧ offset z + 2 ≤ N then
      if (N-offset z)%2 = 0 then (1:ℤ) else -1
    else 0
  let T (n : ℕ) : ℤ := ((signatures n).filter fun t =>
    let q := basic n t
    2*q ≤ n ∧ 2*basic (n-q) (peel q t) ≤ n-q).card
  let R (N : ℕ) := T N - T (N-1) - T (N-12) + T (N-13) +
    if N%2 = 0 then (0 : ℤ) else (a (N/2) : ℤ) - a ((N-13)/2)
  let U (x : ℕ) : ℤ := ∑ b ∈ Finset.range (x+1), (a b : ℤ)
  let c (N : ℕ) := min (U (N/8)) (U (N/8) / 5 + 2 * U (N/10))
  let N := n+13
  have hN : 14 ≤ N := by unfold N; omega
  have h1 : if N%2 = 0 then c N ≤ J N else -(11*U (N/8)) < 4*J N := first N hN
  have h2 : if N%2 = 0 then -c N < R N else 11*U (N/8) ≤ 4*R N := second N hN
  have h : (a N : ℤ) - a (N-1) - a (N-12) + a (N-13) = J N + R N := margin N hN
  rw [show N-13=n by unfold N; omega,show N-12=n+1 by unfold N; omega,
    show N-1=n+12 by unfold N; omega] at h
  change (a (n+1) : ℤ) - a n < (a N:ℤ) - a (n+12)
  split at h1 <;> rename_i hpar
  · rw [if_pos hpar] at h2
    omega
  · rw [if_neg hpar] at h2
    omega

end OMA.R_oeis_a005434_R3
