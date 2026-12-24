import OMAReductions.R_oeis_a005434_R3_H1_R1
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A005434
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/300562 (@dzako)
/-!
Binary period spectra: a recursive test on positive indecomposable shifts.
The padding, spectrum cutting and parts of the short extension argument
are adapted from @dzako, https://github.com/lefttosolve2/open-math-agents/pull/300562,
and @Brean0 in reductions/oeis-a005434.R1.lean.
The gap language is motivated by @mariebks, note 2576005.
-/

open OMA.S_oeis_a005434 (a autocorrelation)
open Finset

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a005434_R3_H1_R1.H1 := by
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


  intro b p hp
  change ((signatures (p+b)).filter fun t => basic (p+b) t = p) =
    ((signatures b).filter (fun s => b < p ∨
      (p ∈ insert b s ∧ ∀ j ∈ s, 0 < j → j < p → p-j ∉ s))).image (lifted p)
  by_cases h : b < p
  · have eq := free_fiber (n:=p+b) (b:=b) (by omega)
    rw [Nat.add_sub_cancel] at eq
    have test (t) (ht : t ∈ signatures (p+b)) :
        p+b-basic (p+b) t = b ↔ basic (p+b) t = p := by
      have := basic_le_length (p+b) t
      omega
    simpa only [h, true_or, Finset.filter_true] using
      (Finset.filter_congr (s:=signatures (p+b)) test).symm.trans eq
  have hb : 0 < b := by omega
  ext t
  rw [Finset.mem_filter, Finset.mem_image (f := lifted p)]
  constructor
  · rintro ⟨ht,he⟩
    obtain ⟨w,rfl⟩ := (sig_exists ..).mp ht
    have hsp := cut_spectrum hp hb w he
    have pp := basic_mem (by rw [he]; omega : basic (p+b) (sig w (p+b)) < p+b)
    rw [he] at pp
    have pw := ((mem_autocorrelation ..).mp pp).2
    refine ⟨sig w b,Finset.mem_filter.mpr ⟨(sig_exists ..).mpr ⟨w,rfl⟩,
      Or.inr ⟨?_,?_⟩⟩,hsp.symm⟩
    · by_cases e : p=b
      · exact Finset.mem_insert.mpr (.inl e)
      · exact Finset.mem_insert.mpr (.inr ((mem_autocorrelation ..).mpr
          ⟨by omega,fun j hj => pw j (by omega)⟩))
    · intro k hk hk0 hkp hsub
      have qw := ((mem_autocorrelation ..).mp hk).2
      have rw' := ((mem_autocorrelation ..).mp hsub).2
      have small : k ∈ sig w (p+b) := by
        apply (mem_autocorrelation ..).mpr
        refine ⟨by omega, fun j hj => ?_⟩
        by_cases short : j+k < b
        · exact qw j short
        by_cases late : p ≤ j
        · have e := pw (j-p) (by omega)
          have f := pw (j-p+k) (by omega)
          rw [show j-p+p=j by omega] at e
          rw [show j-p+k+p=j+k by omega] at f
          exact e.symm.trans ((qw _ (by omega)).trans f)
        have e := rw' (j+k-p) (by omega)
        have f := pw (j+k-p) (by omega)
        rw [show j+k-p+(p-k)=j by omega] at e
        rw [show j+k-p+p=j+k by omega] at f
        exact e.symm.trans f
      have := basic_le (n:=p+b) (by omega) small
      omega
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨hs,hp'⟩ := Finset.mem_filter.mp hs
    obtain ⟨hper,hprim⟩ := hp'.resolve_left h
    obtain ⟨u,rfl⟩ := (sig_exists ..).mp hs
    let w (j : ℕ) := if j<b then u j else u (j-p)
    have head : sig w b = sig u b := by
      apply congrArg (@autocorrelation b)
      funext j
      exact if_pos j.isLt
    have per : window w (p+b) p := by
      intro j hj
      simp only [w,if_pos (show j<b by omega)]
      split
      · rcases Finset.mem_insert.mp hper with h|h
        · omega
        · exact ((mem_autocorrelation ..).mp h).2 j (by omega)
      · simp
    have base : basic (p+b) (sig w (p+b)) = p := by
      have hm : p ∈ sig w (p+b) := (mem_autocorrelation ..).mpr ⟨by omega,per⟩
      apply le_antisymm (basic_le (by omega) hm)
      by_contra! h
      let k := basic (p+b) (sig w (p+b))
      have hk : k < p := h
      have hk0 : 0<k := by
        have hmin := Finset.min'_mem (insert (p+b) ((sig w (p+b)).erase 0)) (by simp)
        change k ∈ insert (p+b) ((sig w (p+b)).erase 0) at hmin
        simp only [Finset.mem_insert,Finset.mem_erase] at hmin
        omega
      have hkm : k ∈ sig w (p+b) := basic_mem (by change k < p+b; omega)
      have wk := ((mem_autocorrelation ..).mp hkm).2
      have h1 : k ∈ sig w b := (mem_autocorrelation ..).mpr
        ⟨by omega,fun j hj => wk j (by omega)⟩
      have h2 : p-k ∈ sig w b := by
        apply (mem_autocorrelation ..).mpr
        refine ⟨by omega,fun j hj => ?_⟩
        have aux := wk (j+(p-k)) (by omega)
        rw [show j+(p-k)+k=j+p by omega] at aux
        exact (per j (by omega)).trans aux.symm
      rw [head] at h1 h2
      exact hprim k h1 hk0 hk h2
    have eq := cut_spectrum hp hb w base
    rw [head] at eq
    exact ⟨(sig_exists ..).mpr ⟨w,eq⟩,by rw [← eq,base]⟩
