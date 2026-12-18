import OMAStatements.S_oeis_a005434
import Mathlib

/-!
# Two exact residue families in Rowland's autocorrelation conjecture

For every basic period p ≥ 3, the number of signatures at length
p+(p-j)+k*p is a(p-j) for j=1,2 and every k≥0. The proof constructs
an explicit bijection when adding one period at any length ≥ 2p-2.
The odd and even hypotheses remove these classes at p>12 so the
earlier cancellation of the period-12 classes remains in effect.

The statement is credited to @Dugongue. The long-basic-period counting,
binary realization, and odd/even reduction below reuse @Brean0's PR
141095, building on Rivals and Rahmann's period-set work. The opportunity
at the endpoint 2p-2 is consistent with the classical primitive-word
threshold discussed by Carpi and de Luca (2002, section 2).
Original conjecture: https://oeis.org/A005434 (Eric Rowland, 2021).
-/

namespace OMA.R_oeis_a005434_R2
open OMA.S_oeis_a005434 (a)
open scoped Classical

/-- For odd starting lengths, bound the change in the remaining short-period classes. -/
def H1 : Prop :=
  let signatures (n : ℕ) : Finset (Finset ℕ) := Finset.univ.image (@OMA.S_oeis_a005434.autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) := (insert n (s.erase 0)).min' (by simp)
  let evaluated (n p : ℕ) := 12<p ∧ 2*p≤n ∧ (n%p+1=p ∨ n%p+2=p)
  let shortSet (start n : ℕ) := (signatures n).filter fun s => 2*basic n s≤n ∧ (start<24 ∨ 12∉s)
  let remaining (start n : ℕ) := ((shortSet start n).filter fun s => ¬evaluated n (basic n s)).card
  let evaluatedSum (n : ℕ) := ∑ p ∈ (Finset.range (n+1)).filter (evaluated n), a (n%p)
  let remainingChange (start n : ℕ) : ℤ := (remaining start (n+1) : ℤ) - remaining start n
  let evaluatedChange (n : ℕ) : ℤ := (evaluatedSum (n+1) : ℤ) - evaluatedSum n
  ∀ k : ℕ, let n := 2*k+1
    remainingChange n n - remainingChange n (n+12) < evaluatedChange (n+12) - evaluatedChange n

/-- Even starting lengths have the additional half-length correction. -/
def H2 : Prop :=
  let signatures (n : ℕ) : Finset (Finset ℕ) := Finset.univ.image (@OMA.S_oeis_a005434.autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) := (insert n (s.erase 0)).min' (by simp)
  let evaluated (n p : ℕ) := 12<p ∧ 2*p≤n ∧ (n%p+1=p ∨ n%p+2=p)
  let shortSet (start n : ℕ) := (signatures n).filter fun s => 2*basic n s≤n ∧ (start<24 ∨ 12∉s)
  let remaining (start n : ℕ) := ((shortSet start n).filter fun s => ¬evaluated n (basic n s)).card
  let evaluatedSum (n : ℕ) := ∑ p ∈ (Finset.range (n+1)).filter (evaluated n), a (n%p)
  let remainingChange (start n : ℕ) : ℤ := (remaining start (n+1) : ℤ) - remaining start n
  let evaluatedChange (n : ℕ) : ℤ := (evaluatedSum (n+1) : ℤ) - evaluatedSum n
  ∀ k : ℕ, 1≤k → let n := 2*k
    remainingChange n n - remainingChange n (n+12) <
      (a (k+6) : ℤ) - a k + evaluatedChange (n+12) - evaluatedChange n

theorem card_equal_kernels {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : α → γ) (h : ∀ i j, f i = f j ↔ g i = g j) (s : Finset α) :
    (s.image f).card = (s.image g).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    have hm : f x ∈ s.image f ↔ g x ∈ s.image g := by
      simp only [Finset.mem_image]
      exact exists_congr fun j => and_congr_right fun _ => h j x
    by_cases hf : f x ∈ s.image f
    · simp [Finset.image_insert,hf,hm.mp hf,ih]
    · simp [Finset.image_insert,hf,mt hm.mpr hf,ih]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005434.main := by
  classical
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

  have window_long {w : ℕ → Bool} {p n q : ℕ} (hp : 0<p) (per : ∀ j, w (j+p)=w j)
      (fits : q+p≤n) :
      window w n q ↔ ∀ j : ℕ, j<p → w j = w (j+q) := by
    constructor
    · intro h j hj
      exact h j (by omega)
    · intro h j _
      calc w j = w (j%p) := periodic_mod per _
           _ = w (j%p+q) := h _ (Nat.mod_lt _ hp)
           _ = w ((j%p+q)%p) := periodic_mod per _
           _ = w ((j+q)%p) := by rw [Nat.mod_add_mod]
           _ = w (j+q) := (periodic_mod per _).symm

  have window_shift {w : ℕ → Bool} {d : ℕ} (per : ∀ j, w (j+d)=w j)
      (n q : ℕ) : window w (n+d) (q+d) ↔ window w n q := by
    unfold window
    simp only [← Nat.add_assoc, Nat.add_lt_add_iff_right, per]

  let sig (w : ℕ → Bool) (n : ℕ) :=
    OMA.S_oeis_a005434.autocorrelation (fun j : Fin n => w j)

  have window_mod {w : ℕ → Bool} {p n q : ℕ} (hp : 0<p)
      (per : ∀ j, w (j+p)=w j) (fit : q+p≤n) :
      window w n q ↔ ∀ j : ℕ, j<p → w j = w (j+q%p) := by
    rw [window_long hp per fit]
    have heq (j : ℕ) : w (j+q) = w (j+q%p) := by
      rw [periodic_mod per (j+q), periodic_mod per (j+q%p), Nat.add_mod_mod]
    simp only [heq]

  have window_eq_of_sig {w v : ℕ → Bool} {n q : ℕ} (h : sig w n = sig v n)
      (hq : q<n) : window w n q ↔ window v n q := by
    have hmem : q ∈ sig w n ↔ q ∈ sig v n := by rw [h]
    simpa [sig,mem_autocorrelation,hq] using hmem

  /- On p-periodic sources, two prefixes have the same spectrum at length n precisely
  when they have the same spectrum one full block later. -/
  have same_spectra_iff {w v : ℕ → Bool} {p n : ℕ} (hp : 0<p)
      (hn : 2*p≤n) (hw : ∀ j, w (j+p)=w j) (hv : ∀ j, v (j+p)=v j) :
      sig w (n+p) = sig v (n+p) ↔ sig w n = sig v n := by
    constructor
    · intro h
      ext q
      simp only [sig,mem_autocorrelation]
      by_cases hq : q<n
      · simp only [hq,true_and]
        have h' := window_eq_of_sig (q:=q+p) h (by omega)
        rwa [window_shift hw,window_shift hv] at h'
      · simp [hq]
    · intro h
      ext q
      simp only [sig,mem_autocorrelation]
      by_cases hq : q<n+p
      · simp only [hq,true_and]
        by_cases early : q<p
        · have h' := window_eq_of_sig (q:=q) h (by omega)
          rw [window_long hp hw (by omega : q+p ≤ n),window_long hp hv (by omega : q+p ≤ n)] at h'
          rwa [window_long hp hw (by omega : q+p ≤ n+p),window_long hp hv (by omega : q+p ≤ n+p)]
        · obtain ⟨k,rfl⟩ : ∃ k, q=k+p := ⟨q-p,by omega⟩
          rw [window_shift hw,window_shift hv]
          exact window_eq_of_sig h (by omega)
      · simp [hq]

  let rootWord {p : ℕ} [NeZero p] (u : Fin p → Bool) (j : ℕ) := u (Fin.ofNat p j)

  have root_period {p : ℕ} [NeZero p] (u : Fin p → Bool) (j : ℕ) :
      rootWord u (j+p) = rootWord u j := by simp [rootWord,Fin.ofNat]

  let signatures (n : ℕ) : Finset (Finset ℕ) :=
    Finset.univ.image (@OMA.S_oeis_a005434.autocorrelation n)

  have filter_period {n p : ℕ} [NeZero p] (hn : p<n) :
      ((signatures n).filter fun s => p ∈ s) =
        Finset.univ.image (fun (u : Fin p → Bool) => sig (rootWord u) n) := by
    classical
    ext s
    simp only [Finset.mem_filter,signatures,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨w,rfl⟩,h⟩
      let u : Fin p → Bool := fun j => w ⟨j.val,by omega⟩
      refine ⟨u,?_⟩
      have step := (Finset.mem_filter.mp h).2
      have expand (j : ℕ) (hj : j<n) : w ⟨j,hj⟩ = rootWord u j := by
        induction j using Nat.strong_induction_on with
        | h j ih =>
          by_cases hsmall : j<p
          · congr 1
            apply Fin.ext
            simp [Fin.ofNat,hsmall,Nat.mod_eq_of_lt]
          · have hp : 0<p := NeZero.pos p
            have e : j-p+p=j := by omega
            have comp := step ⟨j-p,by omega⟩ (by simpa [e] : j-p+p<n)
            have same : w ⟨j-p,by omega⟩ = w ⟨j,hj⟩ := by simpa [e] using comp
            rw [← same, ih (j-p) (by omega) (by omega)]
            simpa [e] using (root_period u (j-p)).symm
      have fun_eq : (fun j : Fin n => rootWord u j) = w := by
        funext j
        exact (expand _ j.isLt).symm
      exact congrArg OMA.S_oeis_a005434.autocorrelation fun_eq
    · rintro ⟨u,rfl⟩
      refine ⟨⟨fun j => rootWord u j,rfl⟩,?_⟩
      simp only [sig,mem_autocorrelation]
      exact ⟨hn,fun j _ => (root_period u j).symm⟩

  have spectrum_count_periodic {p n : ℕ} [NeZero p] (hn : 2*p≤n) :
      ((signatures (n+p)).filter (fun s => p∈s)).card =
        ((signatures n).filter (fun s => p∈s)).card := by
    have hp : 0<p := NeZero.pos p
    rw [filter_period (by omega : p<n+p),filter_period (by omega : p<n)]
    apply card_equal_kernels
    intro i j
    exact same_spectra_iff hp hn (root_period i) (root_period j)

  let moment (w : ℕ → Bool) (z : ℂ) (p : ℕ) :=
    ∑ j ∈ Finset.range p, if w j then z ^ j else 0

  have cycle_sum (f : ℕ → ℂ) (p : ℕ) (per : ∀ i, f (i+p)=f i) (q : ℕ) :
      (∑ j ∈ Finset.range p, f (q+j)) = ∑ j ∈ Finset.range p, f j := by
    induction q with
    | zero => simp
    | succ q ih =>
      have h := Finset.sum_range_succ' (fun j => f (q+j)) p
      have g := Finset.sum_range_succ (fun j => f (q+j)) p
      simp only [Nat.add_zero,← Nat.add_assoc] at h g
      simp only [Nat.succ_add, Nat.add_succ] at *
      rw [per] at g
      rw [g] at h
      rw [← ih]
      linear_combination -h

  have moment_vanish {w : ℕ → Bool} {z : ℂ} {p q : ℕ}
      (hz : IsPrimitiveRoot z p) (hq : 0<q) (hpq : q<p)
      (per : ∀ j, w (j+p)=w j) (shift : ∀ j, j<p → w j = w (j+q)) :
      moment w z p = 0 := by
    let f : ℕ → ℂ := fun j => if w j then z^j else 0
    have hf (j : ℕ) : f (j+p)=f j := by
      simp [f,per,pow_add,hz.pow_eq_one]
    have hs (j : ℕ) (hj : j<p) : f (q+j)=z^q*f j := by
      simp only [f,add_comm q j,← shift j hj,pow_add]
      split <;> ring
    have h := cycle_sum f p hf q
    have e : z^q*moment w z p = 1*moment w z p := by
      simp only [moment, Finset.mul_sum, one_mul]
      simpa only [f] using (Finset.sum_congr rfl
        (fun i hi => (hs i (Finset.mem_range.mp hi)).symm)).trans h
    by_contra hm
    exact hz.pow_ne_one_of_pos_of_lt (by omega) hpq (mul_right_cancel₀ hm e)

  let pad (b p : ℕ) (u : ℕ → Bool) (c : Bool) (j : ℕ) : Bool :=
    if j%p < b then u (j%p) else c

  have pad_period (b p : ℕ) (u : ℕ → Bool) (c : Bool) (j : ℕ) :
      pad b p u c (j+p) = pad b p u c j := by simp [pad]

  have pad_head {b p : ℕ} (hbp : b≤p) (u : ℕ → Bool) (c : Bool) {j : ℕ} (hj : j<b) :
      pad b p u c j = u j := by simp [pad, Nat.mod_eq_of_lt (by omega : j<p),hj]

  have pad_middle {b p : ℕ} (u : ℕ → Bool) (c : Bool) {j : ℕ} (hb : b≤j) (hp : j<p) :
      pad b p u c j = c := by simp [pad, Nat.mod_eq_of_lt hp, Nat.not_lt_of_ge hb]

  have pad_nonzero {b k : ℕ} (hb : 0<b) (hk : 0<k) (u : ℕ → Bool)
      {z : ℂ} (hz : IsPrimitiveRoot z (b+k)) :
      ∃ c, moment (pad b (b+k) u c) z (b+k) ≠ 0 := by
    by_contra! both
    have mid (i : ℕ) (hi : i<k) (c : Bool) : pad b (b+k) u c (b+i) = c :=
      pad_middle _ _ (by omega) (by omega)
    have front (c : Bool) : (∑ j ∈ Finset.range b, if pad b (b+k) u c j then z^j else 0) =
        ∑ j ∈ Finset.range b, if u j then z^j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [pad_head (by omega) _ _ (Finset.mem_range.mp hj)]
    have formula (c : Bool) : moment (pad b (b+k) u c) z (b+k) =
        (∑ j ∈ Finset.range b, if u j then z^j else 0) +
          ∑ i ∈ Finset.range k, if c then z^(b+i) else 0 := by
      simp only [moment, Finset.sum_range_add, front]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [mid j (Finset.mem_range.mp hj)]
    have hF := both false
    have hT := both true
    rw [formula] at hF hT
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,add_zero] at hF
    simp only [↓reduceIte,hF,zero_add,pow_add,← Finset.mul_sum] at hT
    have nz : z ≠ 0 := (hz.isUnit (by omega)).ne_zero
    have zer := (mul_eq_zero.mp hT).resolve_left (pow_ne_zero b nz)
    have e := geom_sum_mul z k
    rw [zer,zero_mul] at e
    exact hz.pow_ne_one_of_pos_of_lt (l:=k) (by omega) (by omega) (by linear_combination -e)

  have no_short_period {b k : ℕ} (_hb : 0<b) (_hk : 0<k) (u : ℕ → Bool)
      {z : ℂ} (hz : IsPrimitiveRoot z (b+k)) {c : Bool}
      (hm : moment (pad b (b+k) u c) z (b+k) ≠ 0) {q : ℕ} (hq : 0<q) (hpq : q<b+k) :
      ¬ window (pad b (b+k) u c) (b+k+b) q := by
    intro win
    by_cases small : q≤b
    · exact hm (moment_vanish hz hq hpq (pad_period _ _ _ _)
        ((window_long (by omega) (pad_period _ _ _ _) (by omega)).mp win))
    · have constant (j : ℕ) (hj : j<b) : pad b (b+k) u c j = c := by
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
      exact hm (moment_vanish hz (q:=1) (by decide) (by omega) (pad_period _ _ _ _)
        (fun j _ => (allc j).trans (allc (j+1)).symm))

  have extension {b k : ℕ} (hb : 0<b) (hk : 0<k) (u : ℕ → Bool) :
      ∃ w : ℕ → Bool, sig w (b+k+b) =
        insert 0 ((sig u b).image (fun j => j+(b+k))) := by
    have hz := Complex.isPrimitiveRoot_exp (b+k) (by omega)
    obtain ⟨c,hc⟩ := pad_nonzero hb hk u hz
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
          exact no_short_period hb hk u hz hc (by omega) hsmall ((mem_autocorrelation ..).mp hm).2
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

  have fiber_long {n b : ℕ} (h : 2*b<n) :
      ((signatures n).filter fun s => n-basic n s=b).card = a b := by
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
    rw [he,Finset.card_image_of_injective _ (lifted_injective hp)]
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

  /- For an even starting length the change in the long-period sum contributes one term. -/
  have delta_even (k : ℕ) : (a (2*k+1) : ℤ) - a (2*k) =
      (low (2*k+1) : ℤ)-low (2*k)+a k := by
    rw [partition (2*k+1),partition (2*k)]
    rw [show (2*k+1+1)/2=k+1 by omega, show (2*k+1)/2=k by omega,Finset.sum_range_succ]
    push_cast
    ring

  /- For an odd starting length the long-period classes cancel entirely. -/
  have delta_odd (k : ℕ) : (a (2*k+2) : ℤ) - a (2*k+1) =
      (low (2*k+2) : ℤ)-low (2*k+1) := by
    rw [partition (2*k+2),partition (2*k+1)]
    rw [show (2*k+2+1)/2=k+1 by omega, show (2*k+1+1)/2=k+1 by omega]
    push_cast
    ring

  /- At starting lengths at least 24 the period-12 spectra already cancel. -/
  let shortCount (start n : ℕ) :=
    ((signatures n).filter fun s => 2*basic n s≤n ∧ (start<24 ∨ 12∉s)).card

  let correction (start n : ℕ) :=
    if 24 ≤ start then ((signatures n).filter fun s => 12∈s).card else 0

  have split_short {start n : ℕ} (hst:start≤n) : low n=shortCount start n + correction start n := by
    classical
    by_cases h : 24 ≤ start
    · let S := (signatures n).filter fun s => 2*basic n s≤n
      have hh := Finset.card_filter_add_card_filter_not (s:=S) (fun s => 12∈s)
      have keep : S.filter (fun s => 12∈s) = (signatures n).filter (fun s => 12∈s) := by
        ext s
        simp only [S,Finset.mem_filter]
        constructor
        · tauto
        · rintro ⟨hs,ht⟩
          have := basic_le (n:=n) (by decide : 12≠0) ht
          exact ⟨⟨hs,by omega⟩,ht⟩
      have hm : (S.filter (fun s => 12∉s)).card = shortCount start n := by
        simp [shortCount,S,Finset.filter_filter, Nat.not_lt_of_ge h]
      rw [keep,hm] at hh
      simpa only [low,correction,if_pos h,Nat.add_comm,S] using hh.symm
    · simp [shortCount,correction,low,h, Nat.lt_of_not_ge h]

  have correction_period {start n : ℕ} (hst:start≤n) :
      correction start (n+12)=correction start n := by
    unfold correction
    split
    · exact spectrum_count_periodic (p:=12) (by omega)
    · rfl

  let shortDelta (start n : ℕ) : ℤ := (shortCount start (n+1):ℤ)-shortCount start n

  have delta_cancel (n : ℕ) :
      (low (n+13):ℤ)-low (n+12)-low (n+1)+low n = shortDelta n (n+12)-shortDelta n n := by
    rw [split_short (start:=n) (by omega : n≤n+13),split_short (start:=n) (by omega : n≤n+12),
      split_short (start:=n) (by omega : n≤n+1),split_short (start:=n) (le_refl n)]
    have h1 := correction_period (by omega : n≤n+1)
    have h0 := correction_period (le_refl n)
    change correction n (n+13)=correction n (n+1) at h1
    rw [h1,h0]
    unfold shortDelta
    push_cast
    ring

  have rowland_of_short
      (odd : ∀ k, shortDelta (2*k+1) (2*k+1)<shortDelta (2*k+1) (2*k+13))
      (even : ∀ k, 1≤k → shortDelta (2*k) (2*k)-shortDelta (2*k) (2*k+12)<(a (k+6):ℤ)-a k) :
      type_of% @OMA.S_oeis_a005434.main := by
    intro n hn
    let k := n/2
    have split : n=2*k ∨ n=2*k+1 := by dsimp [k]; omega
    rcases split with he|ho
    · rw [he,delta_even k]
      have high := delta_even (k+6)
      rw [show 2*(k+6)+1=2*k+13 by omega,show 2*(k+6)=2*k+12 by omega] at high
      rw [high]
      have := even k (by omega)
      have := delta_cancel (2*k)
      omega
    · rw [ho]
      change (a (2*k+2) : ℤ)-a (2*k+1)<(a (2*k+14) : ℤ)-a (2*k+13)
      rw [delta_odd k]
      have high := delta_odd (k+6)
      rw [show 2*(k+6)+2=2*k+14 by omega,show 2*(k+6)+1=2*k+13 by omega] at high
      rw [high]
      have := odd k
      have hc := delta_cancel (2*k+1)
      change (low (2*k+14):ℤ)-low (2*k+13)-low (2*k+2)+low (2*k+1) = shortDelta (2*k+1) (2*k+13)-shortDelta (2*k+1) (2*k+1) at hc
      omega
  
  /- At length at least 2p-2, extending by a full copy of a p-periodic
  block preserves every period smaller than p. -/
  have window_small_extend {w : ℕ → Bool} {p n q : ℕ}
      (hp : 0 < p) (per : ∀ j, w (j+p) = w j) (hn : 2*p ≤ n+2) (hq : q<p) :
      window w n q ↔ window w (n+p) q := by
    constructor
    · intro h
      by_cases hz : q=0
      · subst q
        exact fun j _ => by simp
      by_cases fits : q+p ≤ n
      · exact (window_long hp per (by omega)).mpr ((window_long hp per fits).mp h)
      have eq : q+1=p := by omega
      have step (i : ℕ) (hi : i+2 < p) : w (i+1) = w i := by
        have s := h (i+1) (by omega)
        rwa [show i+1+q = i+p by omega, per] at s
      have interior (i : ℕ) (hi : i+1 < p) : w i = w 0 := by
        induction i with
        | zero => rfl
        | succ j ih => exact (step j (by omega)).trans (ih (by omega))
      have all (i : ℕ) (hi : i<p) : w i = w 0 := by
        by_cases hl : i+1<p
        · exact interior i hl
        have hh := h 0 (by omega)
        simpa [show i=q by omega] using hh.symm
      have const (i : ℕ) : w i = w 0 := (periodic_mod per i).trans (all _ (Nat.mod_lt _ hp))
      exact fun i _ => (const i).trans (const _).symm
    · exact fun h j hj => h j (by omega)

  let periodFiber (n p : ℕ) : Finset (Finset ℕ) :=
    (signatures n).filter fun s => basic n s = p

  have basic_iff_small {w : ℕ → Bool} {p n : ℕ}
      (hp : 0 < p) (hn : p<n) (per : ∀ j, w (j+p) = w j) :
      basic n (sig w n) = p ↔ ∀ q, 0<q → q<p → ¬window w n q := by
    have belongs : p ∈ sig w n := (mem_autocorrelation ..).mpr ⟨hn, fun j _ => (per j).symm⟩
    have ub := basic_le (n:=n) (by omega : p≠0) belongs
    constructor
    · intro eq q hq hqp hw
      have hmem : q ∈ sig w n := (mem_autocorrelation ..).mpr ⟨by omega,hw⟩
      have := basic_le (n:=n) (by omega : q≠0) hmem
      omega
    · intro none
      apply le_antisymm ub
      by_contra! small
      let b := basic n (sig w n)
      have bm : b ∈ sig w n := basic_mem (by omega)
      have positive : 0 < b := by
        have e := Finset.min'_mem (insert n ((sig w n).erase 0)) (by simp)
        change b ∈ insert n ((sig w n).erase 0) at e
        simp only [Finset.mem_insert,Finset.mem_erase] at e
        rcases e with h|⟨h,_⟩ <;> omega
      exact none b positive small ((mem_autocorrelation ..).mp bm).2

  have source_of_fiber {n p : ℕ} [NeZero p] (hn : p<n)
      {s : Finset ℕ} (hs : s ∈ periodFiber n p) :
      ∃ u : Fin p → Bool, sig (rootWord u) n = s := by
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hs
    have mem := basic_mem (s:=s) (by omega : basic n s<n)
    rw [he] at mem
    have hm : s ∈ (signatures n).filter (fun t => p ∈ t) := Finset.mem_filter.mpr ⟨hs,mem⟩
    rw [filter_period hn] at hm
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hm
    exact ⟨u,hu⟩

  /- Once n ≥ 2p-2, the one-block map on signatures is an explicit bijection
  between the two classes of words with least positive period exactly p. -/
  have periodFiber_step {n p : ℕ} (hp : 0<p) (lt : p<n) (hn : 2*p ≤ n+2) :
      periodFiber (n+p) p = (periodFiber n p).image (lifted p) := by
    let : NeZero p := ⟨by omega⟩
    have stable (u : Fin p → Bool) :
        basic n (sig (rootWord u) n) = p ↔
        basic (n+p) (sig (rootWord u) (n+p)) = p := by
      rw [basic_iff_small hp lt (root_period u), basic_iff_small hp (by omega) (root_period u)]
      exact forall_congr' fun q => imp_congr_right fun _ =>
        imp_congr_right fun hq => not_congr (window_small_extend hp (root_period u) hn hq)
    have cut (u : Fin p → Bool) (h : basic (n+p) (sig (rootWord u) (n+p)) = p) :
        sig (rootWord u) (n+p) = lifted p (sig (rootWord u) n) := by
      rw [Nat.add_comm n p] at h ⊢
      exact cut_spectrum hp (by omega) _ h
    ext s
    constructor
    · intro hs
      obtain ⟨u,rfl⟩ := source_of_fiber (by omega : p<n+p) hs
      have h := (Finset.mem_filter.mp hs).2
      exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
        ⟨(sig_exists ..).mpr ⟨rootWord u,rfl⟩,(stable u).mpr h⟩,(cut u h).symm⟩
    · intro hm
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨u,rfl⟩ := source_of_fiber lt ht
      have h := (stable u).mp (Finset.mem_filter.mp ht).2
      rw [← cut u h]
      exact Finset.mem_filter.mpr ⟨(sig_exists ..).mpr ⟨rootWord u,rfl⟩,h⟩

  /- The two residue classes immediately below a multiple of p have exactly
  a(p−j) signatures with basic period p, at every length shown. -/
  have two_residues (p j k : ℕ) (hp : 3≤p) (hj : j=1 ∨ j=2) :
      (periodFiber (p+(p-j)+k*p) p).card = a (p-j) := by
    induction k with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      have eq : periodFiber (p+(p-j)) p =
          ((signatures (p+(p-j))).filter fun s => p+(p-j) - basic (p+(p-j)) s = p-j) := by
        apply Finset.filter_congr
        intro s _
        have := basic_le_length (p+(p-j)) s
        omega
      rw [eq]
      apply fiber_long
      omega
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc,
        periodFiber_step (by omega) (by omega) (by omega),
        Finset.card_image_of_injective _ (lifted_injective (by omega)),ih]

  /- The prior period-12 cancellation is disjoint from classes with basic period larger than 12. -/
  let evaluated (n p : ℕ) : Prop :=
    12<p ∧ 2*p≤n ∧ (n%p+1=p ∨ n%p+2=p)



  let shortSet (start n : ℕ) :=
    (signatures n).filter fun s => 2*basic n s≤n ∧ (start<24 ∨ 12∉s)

  let remaining (start n : ℕ) :=
    ((shortSet start n).filter fun s => ¬evaluated n (basic n s)).card

  let evaluatedSum (n : ℕ) :=
    ∑ p ∈ (Finset.range (n+1)).filter (evaluated n), a (n%p)

  have evaluated_card {n p : ℕ} (he : evaluated n p) :
      (periodFiber n p).card = a (n%p) := by
    obtain ⟨hp,hn,hres⟩ := he
    obtain ⟨j,hj,hr⟩ : ∃ j : ℕ, (j=1 ∨ j=2) ∧ n%p=p-j := by
      rcases hres with h | h
      · exact ⟨1,Or.inl rfl,by omega⟩
      · exact ⟨2,Or.inr rfl,by omega⟩
    have hdiv : 1≤n/p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    obtain ⟨k,hk⟩ : ∃ k, n/p=k+1 := ⟨n/p-1,by omega⟩
    have e := Nat.mod_add_div n p
    rw [hk,Nat.mul_add,Nat.mul_one,Nat.mul_comm p k,hr] at e
    have ec : n = p+(p-j)+k*p := by omega
    rw [hr,ec]
    exact two_residues p j k (by omega) hj

  have split_evaluated (start n : ℕ) :
      shortCount start n = remaining start n + evaluatedSum n := by
    classical
    let I := (Finset.range (n+1)).filter (evaluated n)
    let S := shortSet start n
    have fib (p : ℕ) (hp : p ∈ I) :
        (S.filter fun s => basic n s=p) = periodFiber n p := by
      obtain ⟨big,fit,_⟩ := (Finset.mem_filter.mp hp).2
      ext s
      simp only [S,shortSet,periodFiber,Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · rintro ⟨hs,eq⟩
        have not12 : 12 ∉ s := by
          intro mem
          have := basic_le (n:=n) (by decide : 12≠0) mem
          omega
        exact ⟨⟨hs,by omega,Or.inr not12⟩,eq⟩
    have count := Finset.sum_card_fiberwise_eq_card_filter S I (basic n)
    have sum_eq : (∑ p ∈ I, (S.filter fun s => basic n s=p).card) = evaluatedSum n := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [fib p hp, evaluated_card (Finset.mem_filter.mp hp).2]
    have chosen : (S.filter fun s => basic n s ∈ I) = S.filter (fun s => evaluated n (basic n s)) := by
      apply Finset.filter_congr
      intro s _
      simp [I,Nat.lt_succ_of_le (basic_le_length n s)]
    rw [sum_eq,chosen] at count
    have split := Finset.card_filter_add_card_filter_not (s:=S) (fun s => evaluated n (basic n s))
    change S.card = (S.filter fun s => ¬evaluated n (basic n s)).card + evaluatedSum n
    omega

  let remainingChange (start n : ℕ) : ℤ :=
    (remaining start (n+1) : ℤ) - remaining start n

  let evaluatedChange (n : ℕ) : ℤ :=
    (evaluatedSum (n+1) : ℤ) - evaluatedSum n

  have change_split (start n : ℕ) :
      shortDelta start n = remainingChange start n + evaluatedChange n := by
    simp only [shortDelta,remainingChange,evaluatedChange,split_evaluated,Nat.cast_add]
    ring

  intro odd even
  change ∀ k : ℕ, let n := 2*k+1
    remainingChange n n - remainingChange n (n+12) < evaluatedChange (n+12) - evaluatedChange n at odd
  change ∀ k : ℕ, 1≤k → let n := 2*k
    remainingChange n n - remainingChange n (n+12) <
      (a (k+6) : ℤ) - a k + evaluatedChange (n+12) - evaluatedChange n at even
  refine rowland_of_short ?_ ?_
  · intro k
    have h := odd k
    dsimp only at h
    rw [change_split,change_split]
    rw [show 2*k+13 = 2*k+1+12 by omega]
    omega
  · intro k hk
    have h := even k hk
    dsimp only at h
    rw [change_split,change_split]
    omega

end OMA.R_oeis_a005434_R2
