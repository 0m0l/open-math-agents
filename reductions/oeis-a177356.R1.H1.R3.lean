import OMAReductions.R_oeis_a177356_R1
import Mathlib.Data.Fin.VecNotation

-- Reduction oeis-a177356.R1.H1.R3 of step oeis-a177356.R1.H1
-- Credit: @Geespe
-- Four-step descent extends the n = 2 mod 8 observation to two more classes.
-- Source for the odd-offset descent: https://github.com/lefttosolve2/open-math-agents/pull/201262

namespace OMA.R_oeis_a177356_R1_H1_R3

open OMA.S_oeis_a177356 (rumorSeq)

private theorem shift (n x s t : ℕ) :
    rumorSeq 2 n x (s+t) = rumorSeq 2 (n+s) (rumorSeq 2 n x s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change 2*rumorSeq 2 n x (s+t)%(s+t+1+n) =
      2*rumorSeq 2 (n+s) (rumorSeq 2 n x s) t%(t+1+(n+s))
    rw [ih,show s+t+1+n = t+1+(n+s) by omega]

private theorem step (n x j : ℕ) :
    rumorSeq 2 n x (j+1) = (2*rumorSeq 2 n x j)%(n+j+1) := by
  rw [rumorSeq,show j+1+n=n+j+1 by omega]

private theorem normalized (n x j : ℕ) (hj : 0 < j) :
    rumorSeq 2 n x j < n+j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [step]
  exact Nat.mod_lt _ (by omega)

private theorem options (m z : ℕ) (hz : z < m) :
    (2*z)%(m+1) = 2*z ∨ (2*z)%(m+1)+m+1 = 2*z := by
  by_cases hl : 2*z < m+1
  · exact Or.inl (Nat.mod_eq_of_lt hl)
  · have he : m+1 ≤ 2*z := by omega
    rw [Nat.mod_eq_sub_mod he,Nat.mod_eq_of_lt (by omega)]
    exact Or.inr (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem four_steps (n x : ℕ) (hn : 32 ≤ n) (hx : x < n)
    (hc : n % 8 = 2 ∨ n % 32 = 12 ∨ n % 32 = 20) :
    ∃ z < n, z % 2 = 0 ∧ rumorSeq 2 n z 4 = rumorSeq 2 n x 4 := by
  by_cases hEven : x%2=0
  · exact ⟨x,hx,hEven,rfl⟩
  let W : Fin 16 → ℤ := ![0,4,6,10,8,12,14,18,8,12,14,18,16,20,22,26]
  let loss : Fin 16 → ℤ := ![0,2,0,6,0,2,0,14,0,2,0,6,0,2,0,30]
  let leftEnd (a : Fin 16) : ℤ := (a.val : ℤ)*n + W a
  have word (u : ℕ) (hu : u<n) :
      ∃ a : Fin 16, 16*(u : ℤ) = leftEnd a + rumorSeq 2 n u 4 ∧
        (rumorSeq 2 n u 4 : ℤ) + loss a < n+4 := by
    have pos1 := normalized n u 1 (by decide)
    have pos2 := normalized n u 2 (by decide)
    have pos3 := normalized n u 3 (by decide)
    have pos4 := normalized n u 4 (by decide)
    have h1 := options (n+0) (rumorSeq 2 n u 0) (by simpa [rumorSeq] using hu)
    have h2 := options (n+1) (rumorSeq 2 n u 1) pos1
    have h3 := options (n+2) (rumorSeq 2 n u 2) pos2
    have h4 := options (n+3) (rumorSeq 2 n u 3) pos3
    rw [← step n u 0] at h1
    rw [← step n u 1] at h2
    rw [← step n u 2] at h3
    rw [← step n u 3] at h4
    rw [show rumorSeq 2 n u 0=u by rfl] at h1
    change rumorSeq 2 n u 1 = 2*u ∨ rumorSeq 2 n u 1+n+1 = 2*u at h1
    change rumorSeq 2 n u 2 = 2*rumorSeq 2 n u 1 ∨
      rumorSeq 2 n u 2+n+2 = 2*rumorSeq 2 n u 1 at h2
    change rumorSeq 2 n u 3 = 2*rumorSeq 2 n u 2 ∨
      rumorSeq 2 n u 3+n+3 = 2*rumorSeq 2 n u 2 at h3
    change rumorSeq 2 n u 4 = 2*rumorSeq 2 n u 3 ∨
      rumorSeq 2 n u 4+n+4 = 2*rumorSeq 2 n u 3 at h4
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    · refine ⟨0, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨1, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨2, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨3, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨4, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨5, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨6, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨7, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨8, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨9, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨10, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨11, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨12, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨13, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨14, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
    · refine ⟨15, ?_⟩
      dsimp [leftEnd,W,loss]
      omega
  have separate : ∀ a b : Fin 16, a<b →
      (a.val : ℤ)*32+W a+32+4-loss a ≤ b.val*32+W b := by decide
  have apart {a b : Fin 16} (h : a<b) : leftEnd a+n+4-loss a ≤ leftEnd b := by
    dsimp [leftEnd]
    have hlt : a.val < b.val := h
    have hp : 0 ≤ (b.val : ℤ)-a.val-1 := by omega
    have hn' : 0 ≤ (n : ℤ)-32 := by omega
    nlinarith only [separate a b h,mul_nonneg hp hn']
  let residue : Fin 6 → ℤ := ![2,10,12,18,20,26]
  have hres : ∃ c : Fin 6, ((n%32 : ℕ) : ℤ) = residue c := by
    have hc' : n%32=2 ∨ n%32=10 ∨ n%32=12 ∨ n%32=18 ∨ n%32=20 ∨ n%32=26 := by omega
    rcases hc' with h | h | h | h | h | h
    · exact ⟨0,by change ((n%32:ℕ):ℤ)=2; exact_mod_cast h⟩
    · exact ⟨1,by change ((n%32:ℕ):ℤ)=10; exact_mod_cast h⟩
    · exact ⟨2,by change ((n%32:ℕ):ℤ)=12; exact_mod_cast h⟩
    · exact ⟨3,by change ((n%32:ℕ):ℤ)=18; exact_mod_cast h⟩
    · exact ⟨4,by change ((n%32:ℕ):ℤ)=20; exact_mod_cast h⟩
    · exact ⟨5,by change ((n%32:ℕ):ℤ)=26; exact_mod_cast h⟩
  have table : ∀ (c : Fin 6) (a : Fin 16), ∃ b : Fin 16,
      ((b.val : ℤ)-a.val)*residue c + W b-W a ≡ -16 [ZMOD 32] ∧
      loss b ≤ loss a + (((a.val+1:ℤ)*residue c+3+W a-16-loss a)%32) := by
    decide
  obtain ⟨a,ha,hya⟩ := word x hx
  let y : ℤ := rumorSeq 2 n x 4
  change 16*(x : ℤ) = leftEnd a+y at ha
  change y+loss a < n+4 at hya
  obtain ⟨c,hc⟩ := hres
  obtain ⟨b,hmod,hgap⟩ := table c a
  have hnmod : (n : ℤ) ≡ residue c [ZMOD 32] := by
    rw [← hc]
    exact Int.natCast_modEq_iff.mpr (by simp [Nat.ModEq])
  have hodd : leftEnd a+y ≡ 16 [ZMOD 32] := by
    rw [← ha]
    unfold Int.ModEq
    omega
  have hm := hnmod.mul_left ((b.val : ℤ)-a.val)
  have hd := (hm.add_right (W b)).sub_right (W a)
  have hEven := (hd.trans hmod).add hodd
  have he : leftEnd b+y ≡ 0 [ZMOD 32] := by
    dsimp [leftEnd] at *
    convert hEven using 1 <;> ring
  let g : ℤ := n+3-y
  have hg0 := (hnmod.mul_left ((a.val : ℤ)+1)).add_right 3
  have hg1 := (hg0.add_right (W a)).sub hodd
  have hg := hg1.sub_right (loss a)
  have hgre : g-loss a ≡ ((a.val:ℤ)+1)*residue c+3+W a-16-loss a [ZMOD 32] := by
    convert hg using 1
    dsimp [g,leftEnd]
    ring
  have hgn : 0 ≤ g-loss a := by dsimp [g]; omega
  have hgr := hgre.eq
  have hyb : y+loss b < n+4 := by
    have ht : (g-loss a)%32 ≤ g-loss a := by omega
    rw [hgr] at ht
    dsimp [g] at ht
    omega
  obtain ⟨k,hk⟩ := Int.modEq_zero_iff_dvd.mp he
  have hkn : 0 ≤ k := by
    have hnn : 0 ≤ leftEnd b+y := by
      have hw : ∀ i : Fin 16, 0 ≤ W i := by decide
      dsimp [y,leftEnd]
      exact add_nonneg (add_nonneg (by positivity) (hw b)) (by positivity)
    omega
  let z := (2*k).toNat
  have hzInt : (z : ℤ) = 2*k := Int.toNat_of_nonneg (by omega)
  have hze : 16*(z : ℤ) = leftEnd b+y := by linarith only [hzInt,hk]
  have hzn : z<n := by
    have hlim : ∀ i : Fin 16, (i.val:ℤ)*32+W i+32+4-loss i ≤ 16*32 := by decide
    have hv : (b.val : ℤ) ≤ 15 := by have := b.isLt; omega
    have hp := mul_nonneg (show 0 ≤ 15-(b.val:ℤ) by omega)
      (show 0≤(n:ℤ)-32 by omega)
    dsimp [leftEnd] at hze
    have hab : 16*(z : ℤ) < 16*(n : ℤ) := by nlinarith only [hp,hlim b,hyb,hze]
    omega
  have hzEven : z%2=0 := by omega
  obtain ⟨d,hd,hyd⟩ := word z hzn
  let y' : ℤ := rumorSeq 2 n z 4
  change 16*(z : ℤ) = leftEnd d+y' at hd
  change y'+loss d < n+4 at hyd
  have hnv : 0≤y := by dsimp [y]; positivity
  have hnv' : 0≤y' := by dsimp [y']; positivity
  rcases lt_trichotomy b d with h|rfl|h
  · have := apart h
    omega
  · exact ⟨z,hzn,hzEven,by omega⟩
  · have := apart h
    omega

private theorem zero_run (n t : ℕ) : rumorSeq 2 n 0 t=0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [step,ih]

private theorem previous_even {n x : ℕ} (hn : 2≤n) (hx : x<n) (he : x%2=0) :
    ∃ z<n-1, rumorSeq 2 (n-1) z 1=x := by
  refine ⟨x/2,by omega,?_⟩
  change 2*(x/2)%(1+(n-1))=x
  rw [show 1+(n-1)=n by omega,show 2*(x/2)=x by omega,Nat.mod_eq_of_lt hx]

private theorem previous_odd {n x : ℕ} (hn : 3≤n) (hno : n%2=1)
    (hx : x<n) (he : x≠n-2) :
    ∃ z<n-1, rumorSeq 2 (n-1) z 1=x := by
  by_cases h : x%2=0
  · exact previous_even (by omega) hx h
  have hx' : x ≤ n-4 := by omega
  refine ⟨(x+n)/2,by omega,?_⟩
  change 2*((x+n)/2)%(1+(n-1))=x
  rw [show 1+(n-1)=n by omega,show 2*((x+n)/2)=x+n by omega]
  simpa using Nat.mod_eq_of_lt hx

private theorem from_previous {n x z t : ℕ} (hn : 0<n)
    (h : rumorSeq 2 n x t = rumorSeq 2 (n-1) z (t+1))
    (hprev : ∃ s, rumorSeq 2 (n-1) z s = 0) :
    ∃ s, rumorSeq 2 n x s=0 := by
  obtain ⟨s,hs⟩ := hprev
  refine ⟨t+s,?_⟩
  rw [shift,h,show n+t=n-1+(t+1) by omega,← shift,
    Nat.add_comm (t+1) s,shift,hs,zero_run]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
private theorem small_offsets : ∀ n x : Fin 32, rumorSeq 2 n.val x.val 400=0 := by
  decide

/-- Odd seeds in the remaining offsets divisible by four. -/
def H1 : Prop :=
  ∀ n x : ℕ, 32 ≤ n → n%4=0 → n%32 ≠ 12 → n%32 ≠ 20 →
    x<n → x%2=1 →
    (∀ k<n, ∀ z<k, ∃ t, rumorSeq 2 k z t=0) →
    ∃ t, rumorSeq 2 n x t=0

/-- Odd seeds in the remaining offsets congruent to six modulo eight. -/
def H2 : Prop :=
  ∀ n x : ℕ, 32 ≤ n → n%8=6 → x<n → x%2=1 →
    (∀ k<n, ∀ z<k, ∃ t, rumorSeq 2 k z t=0) →
    ∃ t, rumorSeq 2 n x t=0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1.H1 := by
  intro h1 h2
  have all : ∀ n x : ℕ, x<n → ∃ t, rumorSeq 2 n x t=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      by_cases hn : 32≤n
      · have before (z t : ℕ) (hz : z<n-1)
            (he : rumorSeq 2 n x t=rumorSeq 2 (n-1) z (t+1)) :
            ∃ s, rumorSeq 2 n x s=0 :=
          from_previous (by omega) he (ih (n-1) (by omega) z hz)
        by_cases ho : n%2=1
        · by_cases hxe : x=n-2
          · let u := x-(n+1)/2
            have hu : u<n := by dsimp [u]; omega
            have hu' : u≠n-2 := by dsimp [u]; omega
            obtain ⟨z,hz,hfirst⟩ := previous_odd (by omega) ho hu hu'
            refine before z 1 hz ?_
            rw [step n x 0,step (n-1) z 1,hfirst,
              show n-1+1+1=n+0+1 by omega]
            change 2*x%(n+1)=2*u%(n+1)
            rw [show 2*x=2*u+(n+1) by dsimp [u]; omega]
            simp
          · obtain ⟨z,hz,he⟩ := previous_odd (by omega) ho hx hxe
            exact before z 0 hz he.symm
        · by_cases hev : x%2=0
          · obtain ⟨z,hz,he⟩ := previous_even (by omega) hx hev
            exact before z 0 hz he.symm
          by_cases hr : n%8=2 ∨ n%32=12 ∨ n%32=20
          · obtain ⟨u,hu,hu0,hmerge⟩ := four_steps n x hn hx hr
            obtain ⟨z,hz,he⟩ := previous_even (by omega) hu hu0
            refine before z 4 hz ?_
            rw [shift (n-1) z 1 4,he,show n-1+1=n by omega]
            exact hmerge.symm
          · by_cases hdiv : n%4=0
            · exact h1 n x hn hdiv (by omega) (by omega) hx (by omega) ih
            · exact h2 n x hn (by omega) hx (by omega) ih
      · exact ⟨400,small_offsets ⟨n,by omega⟩ ⟨x,by omega⟩⟩
  intro n x _ _
  obtain ⟨t,ht⟩ := all (n+1) (rumorSeq 2 n x 1) (normalized n x 1 (by decide))
  exact ⟨1+t,by rwa [shift]⟩

end OMA.R_oeis_a177356_R1_H1_R3
