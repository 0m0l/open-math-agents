import OMAReductions.R_oeis_a240821_R3
import Mathlib

/-!
# Two mortality intervals for OEIS A240821

Write n = k+d. Assume a trajectory survives and consider a proposed obstruction T.
A triple (a,b,c) records a*k+b*d+c*T. Each chart evaluates only the ancestors needed
to force T ≤ f(T-k). The integer inequalities in its hypotheses justify every lookup.
The affine method and conversion to integers build on AlexxRussell's reduction #171458.
The twelve charts here address the lower exterior wedge.

For k ≥ 532 elementary linear inequalities suffice, choosing the smallest integral T
consistent with each chart's lower bounds. For smaller k the kernel checks the exact
inequalities first. It runs a bounded recurrence when none of these witnesses apply.
Two additional charts handle 7k/2 < n ≤ 4k-2 via T = ceil((19k+8n)/3).
The only remaining cases are n=2k and the high region from 4k-1 onwards.
-/

namespace Lifetime
open OMA.S_oeis_a240821

-- The trajectory conversion follows AlexxRussell, #171458 (Apache-2.0).
private theorem extendTrajectory {n k : ℕ} (hk : k ≤ n) (h : Immortal n k) :
    ∃ F : ℤ → ℤ, (∀ i : ℤ, 1 ≤ i → i ≤ n → F i = i) ∧
      (∀ i : ℤ, n < i → F (i-k) < i ∧ F (i-n) < i ∧ F i = F (i-F (i-k)) + F (i-F (i-n))) := by
  obtain ⟨f, init, step⟩ := h
  let F (i : ℤ) : ℤ := f i.toNat
  refine ⟨F, ?_, ?_⟩
  · intro i lo hi
    have eq := init i.toNat (by omega) (by omega)
    dsimp [F]
    omega
  · intro i hi
    have q := step i.toNat (by omega)
    obtain ⟨x,y,z⟩ := q
    have p : (i - (k:ℤ)).toNat = i.toNat - k := by omega
    have r : (i - (n:ℤ)).toNat = i.toNat - n := by omega
    dsimp [F]
    rw [p,r]
    have a : (i - (f (i.toNat - k) : ℤ)).toNat = i.toNat - f (i.toNat-k) := by omega
    have b : (i - (f (i.toNat - n) : ℤ)).toNat = i.toNat - f (i.toNat-n) := by omega
    rw [a,b,z]
    omega

private theorem machine (K D T : ℤ)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) :
    let v := fun p : ℤ × ℤ × ℤ => p.1*K+p.2.1*D+p.2.2*T
    let R := fun i u => F (v i) = v u
    (∀ i, 1 ≤ v i ∧ v i ≤ K+D → R i i) ∧
    (∀ i z {a b c d x y u w}, K+D < v i →
      R a x → R b y → R c u → R d w →
      (i-(1,0,0),i-(1,1,0),i-x,i-y,u+w) = (a,b,c,d,z) → R i z) ∧
    (∀ i {a x}, R a x → i-(1,0,0) = a → K+D < v i ∧ v i ≤ v x → False) := by
  intro v R
  have sub (a b : ℤ × ℤ × ℤ) : v (a-b) = v a - v b := by simp [v]; ring
  have add (a b : ℤ × ℤ × ℤ) : v (a+b) = v a + v b := by simp [v]; ring
  have ek : v (1,0,0) = K := by simp [v]
  have en : v (1,1,0) = K+D := by simp [v]
  refine ⟨fun i h => init _ h.1 h.2, ?_, ?_⟩
  · intro i z a b c d x y u w hi ha hb hc hd h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    unfold R at ha hb hc hd ⊢
    rw [sub,ek] at ha
    rw [sub,en] at hb
    rw [sub] at hc hd
    rw [(step _ hi).2.2,ha,hb,hc,hd,add]
  · intro i a x ha h1 h
    subst a
    unfold R at ha
    rw [sub,ek] at ha
    have z := (step _ h.1).1
    rw [ha] at z
    exact h.2.not_gt z

set_option maxHeartbeats 6400000 in
private theorem chart0 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 28*K+15*D < 5*T) (_b4 : 41*T ≤ 232*K+96*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-5,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r1 := s (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r4 := e (-4,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r6 := e (-4,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-3,0,1) (-10,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r9 := e (-4,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-3,-1,1) (-10,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (6,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r12 := s (6,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r13 := e (7,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (6,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r15 := e (7,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (8,2,-1) (12,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (6,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r18 := s (6,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r19 := e (7,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (7,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (8,4,-1) (12,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-2,0,1) (24,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r24 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-3,-2,1) (-10,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (8,3,-1) (12,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (6,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r28 := e (7,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (8,5,-1) (12,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-2,-1,1) (24,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-28,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r32 := s (-28,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r33 := e (-27,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-28,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r35 := e (-27,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-26,-8,5) (-56,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-28,-11,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r38 := e (-27,-10,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r34 r37 r2 r3 (by decide +kernel)
  have r39 := e (-26,-9,5) (-56,-20,10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r35 r38 r34 r34 (by decide +kernel)
  have r40 := s (29,10,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r41 := s (29,9,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r42 := e (30,10,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r40 r41 r2 r3 (by decide +kernel)
  have r43 := s (29,8,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r44 := e (30,9,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r41 r43 r2 r3 (by decide +kernel)
  have r45 := e (31,10,-5) (58,18,-10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r42 r44 r41 r41 (by decide +kernel)
  have r46 := s (29,12,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r47 := s (29,11,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r48 := e (30,12,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r46 r47 r2 r3 (by decide +kernel)
  have r49 := e (30,11,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r47 r40 r2 r3 (by decide +kernel)
  have r50 := e (31,12,-5) (58,22,-10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r48 r49 r47 r47 (by decide +kernel)
  have r51 := e (-25,-8,5) (116,40,-20) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r36 r39 r45 r50 (by decide +kernel)
  have r52 := s (-28,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r53 := s (-28,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r54 := e (-27,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r52 r53 r2 r3 (by decide +kernel)
  have r55 := s (-28,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r56 := e (-27,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r53 r55 r2 r3 (by decide +kernel)
  have r57 := e (-26,-12,5) (-56,-26,10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r54 r56 r53 r53 (by decide +kernel)
  have r58 := s (-28,-15,5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r59 := e (-27,-14,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r55 r58 r2 r3 (by decide +kernel)
  have r60 := e (-26,-13,5) (-56,-28,10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r56 r59 r55 r55 (by decide +kernel)
  have r61 := s (29,14,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r62 := s (29,13,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r63 := e (30,14,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r61 r62 r2 r3 (by decide +kernel)
  have r64 := e (30,13,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r62 r46 r2 r3 (by decide +kernel)
  have r65 := e (31,14,-5) (58,26,-10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r63 r64 r62 r62 (by decide +kernel)
  have r66 := s (29,16,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r67 := s (29,15,-5) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r68 := e (30,16,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r66 r67 r2 r3 (by decide +kernel)
  have r69 := e (30,15,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r67 r61 r2 r3 (by decide +kernel)
  have r70 := e (31,16,-5) (58,30,-10) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r68 r69 r67 r67 (by decide +kernel)
  have r71 := e (-25,-12,5) (116,56,-20) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r57 r60 r65 r70 (by decide +kernel)
  have r72 := e (-1,0,1) (232,96,-40) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r22 r30 r51 r71 (by decide +kernel)
  exact stop (0,0,1) r72 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart16 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 28*K+14*D < 5*T) (_b4 : 5*T ≤ 28*K+15*D) (_b5 : 31*T ≤ 176*K+67*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-5,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r1 := s (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r4 := e (-4,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r6 := e (-4,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-3,0,1) (-10,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r9 := e (-4,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-3,-1,1) (-10,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (6,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r12 := s (6,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r13 := e (7,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (6,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r15 := e (7,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (8,2,-1) (12,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (6,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r18 := s (6,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r19 := e (7,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (7,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (8,4,-1) (12,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-2,0,1) (24,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r24 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-3,-2,1) (-10,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (8,3,-1) (12,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (6,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r28 := e (7,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (8,5,-1) (12,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-2,-1,1) (24,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-28,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r32 := s (-28,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r33 := e (-27,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-28,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r35 := e (-27,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-26,-8,5) (-56,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-28,-11,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r38 := e (-27,-10,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r34 r37 r2 r3 (by decide +kernel)
  have r39 := e (-26,-9,5) (-56,-20,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r35 r38 r34 r34 (by decide +kernel)
  have r40 := s (29,10,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r41 := s (29,9,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r42 := e (30,10,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r40 r41 r2 r3 (by decide +kernel)
  have r43 := s (29,8,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r44 := e (30,9,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r41 r43 r2 r3 (by decide +kernel)
  have r45 := e (31,10,-5) (58,18,-10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r42 r44 r41 r41 (by decide +kernel)
  have r46 := s (29,12,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r47 := s (29,11,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r48 := e (30,12,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r46 r47 r2 r3 (by decide +kernel)
  have r49 := e (30,11,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r47 r40 r2 r3 (by decide +kernel)
  have r50 := e (31,12,-5) (58,22,-10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r48 r49 r47 r47 (by decide +kernel)
  have r51 := e (-25,-8,5) (116,40,-20) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r36 r39 r45 r50 (by decide +kernel)
  have r52 := s (-28,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r53 := s (-28,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r54 := e (-27,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r52 r53 r2 r3 (by decide +kernel)
  have r55 := s (-28,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r56 := e (-27,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r53 r55 r2 r3 (by decide +kernel)
  have r57 := e (-26,-12,5) (-56,-26,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r54 r56 r53 r53 (by decide +kernel)
  have r58 := s (-27,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r59 := e (-26,-13,5) (-27,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r56 r58 r55 r3 (by decide +kernel)
  have r60 := s (29,14,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r61 := s (29,13,-5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r62 := e (30,14,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r60 r61 r2 r3 (by decide +kernel)
  have r63 := e (30,13,-5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r61 r46 r2 r3 (by decide +kernel)
  have r64 := e (31,14,-5) (58,26,-10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r62 r63 r61 r61 (by decide +kernel)
  have r65 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r66 := e (-25,-12,5) (60,27,-10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r57 r59 r64 r65 (by decide +kernel)
  have r67 := e (-1,0,1) (176,67,-30) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r22 r30 r51 r66 (by decide +kernel)
  exact stop (0,0,1) r67 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart41 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 19*T < 124*K+42*D) (_b4 : 124*K+41*D ≤ 19*T) (_b5 : 9*T < 58*K+26*D) (_b6 : 58*K+25*D ≤ 9*T)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r9 := e (-5,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-4,-1,1) (-12,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r12 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r13 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r15 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (7,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r18 := s (7,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r19 := e (8,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (8,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (9,4,-1) (14,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-3,0,1) (28,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-6,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r24 := e (-5,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-4,-2,1) (-12,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (9,3,-1) (14,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (7,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r28 := e (8,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (9,5,-1) (14,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-3,-1,1) (28,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-32,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r32 := s (-32,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r33 := e (-31,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-32,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r35 := e (-31,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-30,-8,5) (-64,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-32,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r38 := s (-32,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r39 := e (-31,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r37 r38 r2 r3 (by decide +kernel)
  have r40 := s (-32,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r41 := e (-31,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r38 r40 r2 r3 (by decide +kernel)
  have r42 := e (-30,-12,5) (-64,-26,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r39 r41 r38 r38 (by decide +kernel)
  have r43 := e (-2,0,1) (-128,-44,20) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r22 r30 r36 r42 (by decide +kernel)
  have r44 := s (-6,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r45 := e (-5,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r23 r44 r2 r3 (by decide +kernel)
  have r46 := e (-4,-3,1) (-12,-8,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r24 r45 r23 r23 (by decide +kernel)
  have r47 := s (7,6,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r48 := e (8,6,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r47 r27 r2 r3 (by decide +kernel)
  have r49 := e (9,6,-1) (14,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r48 r28 r27 r27 (by decide +kernel)
  have r50 := e (-3,-2,1) (28,16,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r25 r46 r21 r49 (by decide +kernel)
  have r51 := s (-32,-15,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r52 := e (-31,-14,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r40 r51 r2 r3 (by decide +kernel)
  have r53 := e (-30,-13,5) (-64,-28,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r41 r52 r40 r40 (by decide +kernel)
  have r54 := s (-31,-17,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r55 := s (-31,-18,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r56 := e (-30,-17,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r54 r55 r2 r3 (by decide +kernel)
  have r57 := e (-2,-1,1) (-62,-27,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r30 r50 r53 r56 (by decide +kernel)
  have r58 := s (124,44,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r59 := s (124,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r60 := e (125,44,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r58 r59 r2 r3 (by decide +kernel)
  have r61 := s (124,42,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r62 := e (125,43,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r59 r61 r2 r3 (by decide +kernel)
  have r63 := e (126,44,-19) (248,86,-38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r60 r62 r59 r59 (by decide +kernel)
  have r64 := s (125,42,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r65 := e (126,43,-19) (125,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r62 r64 r61 r3 (by decide +kernel)
  have r66 := s (-123,-42,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r67 := s (-123,-43,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r68 := e (-122,-42,19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r66 r67 r2 r3 (by decide +kernel)
  have r69 := s (-123,-44,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r70 := e (-122,-43,19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r67 r69 r2 r3 (by decide +kernel)
  have r71 := e (-121,-42,19) (-246,-86,38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r68 r70 r67 r67 (by decide +kernel)
  have r72 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r73 := e (127,44,-19) (-244,-85,38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r63 r65 r71 r72 (by decide +kernel)
  have r74 := s (58,27,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r75 := s (58,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r76 := e (59,27,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r74 r75 r2 r3 (by decide +kernel)
  have r77 := s (59,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r78 := e (60,27,-9) (59,27,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r76 r77 r75 r3 (by decide +kernel)
  have r79 := s (59,25,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r80 := e (60,26,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r77 r79 r2 r3 (by decide +kernel)
  have r81 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r82 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r2 r81 r2 r3 (by decide +kernel)
  have r83 := e (61,27,-9) (61,27,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r78 r80 r82 r77 (by decide +kernel)
  have r84 := e (-1,0,1) (-183,-58,29) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r43 r57 r73 r83 (by decide +kernel)
  exact stop (0,0,1) r84 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart43 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 32*K+15*D < 5*T) (_b4 : 19*T < 124*K+42*D) (_b5 : 124*K+41*D ≤ 19*T) (_b6 : 9*T < 58*K+25*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r9 := e (-5,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-4,-1,1) (-12,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r12 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r13 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r15 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (7,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r18 := s (7,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r19 := e (8,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (8,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (9,4,-1) (14,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-3,0,1) (28,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-6,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r24 := e (-5,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-4,-2,1) (-12,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (9,3,-1) (14,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (7,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r28 := e (8,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (9,5,-1) (14,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-3,-1,1) (28,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-32,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r32 := s (-32,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r33 := e (-31,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-32,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r35 := e (-31,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-30,-8,5) (-64,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-32,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r38 := s (-32,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r39 := e (-31,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r37 r38 r2 r3 (by decide +kernel)
  have r40 := s (-32,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r41 := e (-31,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r38 r40 r2 r3 (by decide +kernel)
  have r42 := e (-30,-12,5) (-64,-26,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r39 r41 r38 r38 (by decide +kernel)
  have r43 := e (-2,0,1) (-128,-44,20) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r22 r30 r36 r42 (by decide +kernel)
  have r44 := s (-6,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r45 := e (-5,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r23 r44 r2 r3 (by decide +kernel)
  have r46 := e (-4,-3,1) (-12,-8,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r24 r45 r23 r23 (by decide +kernel)
  have r47 := s (7,6,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r48 := e (8,6,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r47 r27 r2 r3 (by decide +kernel)
  have r49 := e (9,6,-1) (14,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r48 r28 r27 r27 (by decide +kernel)
  have r50 := e (-3,-2,1) (28,16,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r25 r46 r21 r49 (by decide +kernel)
  have r51 := s (-32,-15,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r52 := e (-31,-14,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r40 r51 r2 r3 (by decide +kernel)
  have r53 := e (-30,-13,5) (-64,-28,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r41 r52 r40 r40 (by decide +kernel)
  have r54 := s (-31,-17,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r55 := s (-31,-18,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r56 := e (-30,-17,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r54 r55 r2 r3 (by decide +kernel)
  have r57 := e (-2,-1,1) (-62,-27,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r30 r50 r53 r56 (by decide +kernel)
  have r58 := s (124,44,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r59 := s (124,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r60 := e (125,44,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r58 r59 r2 r3 (by decide +kernel)
  have r61 := s (124,42,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r62 := e (125,43,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r59 r61 r2 r3 (by decide +kernel)
  have r63 := e (126,44,-19) (248,86,-38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r60 r62 r59 r59 (by decide +kernel)
  have r64 := s (125,42,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r65 := e (126,43,-19) (125,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r62 r64 r61 r3 (by decide +kernel)
  have r66 := s (-123,-42,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r67 := s (-123,-43,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r68 := e (-122,-42,19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r66 r67 r2 r3 (by decide +kernel)
  have r69 := s (-123,-44,19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r70 := e (-122,-43,19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r67 r69 r2 r3 (by decide +kernel)
  have r71 := e (-121,-42,19) (-246,-86,38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r68 r70 r67 r67 (by decide +kernel)
  have r72 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r73 := e (127,44,-19) (-244,-85,38) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r63 r65 r71 r72 (by decide +kernel)
  have r74 := s (58,27,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r75 := s (58,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r76 := e (59,27,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r74 r75 r2 r3 (by decide +kernel)
  have r77 := s (58,25,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r78 := e (59,26,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r75 r77 r2 r3 (by decide +kernel)
  have r79 := e (60,27,-9) (116,52,-18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r76 r78 r75 r75 (by decide +kernel)
  have r80 := s (59,25,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r81 := e (60,26,-9) (59,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r78 r80 r77 r3 (by decide +kernel)
  have r82 := s (-57,-25,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r83 := s (-57,-26,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r84 := e (-56,-25,9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r82 r83 r2 r3 (by decide +kernel)
  have r85 := s (-57,-27,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r86 := e (-56,-26,9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r83 r85 r2 r3 (by decide +kernel)
  have r87 := e (-55,-25,9) (-114,-52,18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r84 r86 r83 r83 (by decide +kernel)
  have r88 := e (61,27,-9) (-112,-51,18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r79 r81 r87 r72 (by decide +kernel)
  have r89 := e (-1,0,1) (-356,-136,56) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r43 r57 r73 r88 (by decide +kernel)
  exact stop (0,0,1) r89 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart45 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 5*T ≤ 33*K+9*D) (_b4 : 32*K+15*D < 5*T) (_b5 : 124*K+42*D ≤ 19*T) (_b6 : 9*T < 58*K+25*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r9 := e (-5,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-4,-1,1) (-12,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r12 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r13 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r15 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (7,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r18 := s (7,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r19 := e (8,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (8,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (9,4,-1) (14,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-3,0,1) (28,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-6,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r24 := e (-5,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-4,-2,1) (-12,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (9,3,-1) (14,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (7,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r28 := e (8,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (9,5,-1) (14,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-3,-1,1) (28,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-32,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r32 := s (-32,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r33 := e (-31,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-32,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r35 := e (-31,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-30,-8,5) (-64,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-32,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r38 := s (-32,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r39 := e (-31,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r37 r38 r2 r3 (by decide +kernel)
  have r40 := s (-32,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r41 := e (-31,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r38 r40 r2 r3 (by decide +kernel)
  have r42 := e (-30,-12,5) (-64,-26,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r39 r41 r38 r38 (by decide +kernel)
  have r43 := e (-2,0,1) (-128,-44,20) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r22 r30 r36 r42 (by decide +kernel)
  have r44 := s (-6,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r45 := e (-5,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r23 r44 r2 r3 (by decide +kernel)
  have r46 := e (-4,-3,1) (-12,-8,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r24 r45 r23 r23 (by decide +kernel)
  have r47 := s (7,6,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r48 := e (8,6,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r47 r27 r2 r3 (by decide +kernel)
  have r49 := e (9,6,-1) (14,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r48 r28 r27 r27 (by decide +kernel)
  have r50 := e (-3,-2,1) (28,16,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r25 r46 r21 r49 (by decide +kernel)
  have r51 := s (-32,-15,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r52 := e (-31,-14,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r40 r51 r2 r3 (by decide +kernel)
  have r53 := e (-30,-13,5) (-64,-28,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r41 r52 r40 r40 (by decide +kernel)
  have r54 := s (-31,-17,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r55 := s (-31,-18,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r56 := e (-30,-17,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r54 r55 r2 r3 (by decide +kernel)
  have r57 := e (-2,-1,1) (-62,-27,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r30 r50 r53 r56 (by decide +kernel)
  have r58 := s (124,44,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r59 := s (124,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r60 := e (125,44,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r58 r59 r2 r3 (by decide +kernel)
  have r61 := s (125,43,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r62 := e (126,44,-19) (125,44,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r60 r61 r59 r3 (by decide +kernel)
  have r63 := s (125,42,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r64 := e (126,43,-19) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r61 r63 r2 r3 (by decide +kernel)
  have r65 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r66 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r2 r65 r2 r3 (by decide +kernel)
  have r67 := e (127,44,-19) (127,44,-19) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r62 r64 r66 r61 (by decide +kernel)
  have r68 := s (58,27,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r69 := s (58,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r70 := e (59,27,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r68 r69 r2 r3 (by decide +kernel)
  have r71 := s (58,25,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r72 := e (59,26,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r69 r71 r2 r3 (by decide +kernel)
  have r73 := e (60,27,-9) (116,52,-18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r70 r72 r69 r69 (by decide +kernel)
  have r74 := s (59,25,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r75 := e (60,26,-9) (59,26,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r72 r74 r71 r3 (by decide +kernel)
  have r76 := s (-57,-25,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r77 := s (-57,-26,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r78 := e (-56,-25,9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r76 r77 r2 r3 (by decide +kernel)
  have r79 := s (-57,-27,9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r80 := e (-56,-26,9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r77 r79 r2 r3 (by decide +kernel)
  have r81 := e (-55,-25,9) (-114,-52,18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r78 r80 r77 r77 (by decide +kernel)
  have r82 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r83 := e (61,27,-9) (-112,-51,18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r73 r75 r81 r82 (by decide +kernel)
  have r84 := e (-1,0,1) (15,-7,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r43 r57 r67 r83 (by decide +kernel)
  exact stop (0,0,1) r84 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart85 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : T ≤ 7*K+5*D) (_b4 : 23*T < 172*K+47*D) (_b5 : 46*T < 345*K+88*D) (_b6 : 516*K+140*D ≤ 69*T)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-7,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r1 := s (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r4 := e (-6,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-7,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r6 := e (-6,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-5,0,1) (-14,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-7,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r9 := e (-6,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-5,-1,1) (-14,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (8,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r12 := s (8,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r13 := e (9,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (8,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r15 := e (9,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (10,2,-1) (16,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (8,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r18 := s (8,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r19 := e (9,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (9,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (10,4,-1) (16,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-4,0,1) (32,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-7,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r24 := e (-6,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-5,-2,1) (-14,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (10,3,-1) (16,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (8,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r28 := e (9,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (10,5,-1) (16,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-4,-1,1) (32,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-37,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r32 := s (-37,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r33 := e (-36,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-37,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r35 := e (-36,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-35,-8,5) (-74,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-36,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r38 := s (-36,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r39 := e (-35,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r37 r38 r2 r3 (by decide +kernel)
  have r40 := e (-3,0,1) (-72,-17,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r22 r30 r36 r39 (by decide +kernel)
  have r41 := s (-6,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r42 := e (-5,-3,1) (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r24 r41 r23 r3 (by decide +kernel)
  have r43 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r44 := e (-4,-2,1) (18,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r25 r42 r21 r43 (by decide +kernel)
  have r45 := s (-36,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r46 := e (-35,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r38 r45 r2 r3 (by decide +kernel)
  have r47 := s (-21,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r48 := e (-3,-1,1) (-19,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r30 r44 r46 r47 (by decide +kernel)
  have r49 := s (68,17,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r50 := s (68,16,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r51 := e (69,17,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r49 r50 r2 r3 (by decide +kernel)
  have r52 := s (68,15,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r53 := e (69,16,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r50 r52 r2 r3 (by decide +kernel)
  have r54 := e (70,17,-9) (136,32,-18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r51 r53 r50 r50 (by decide +kernel)
  have r55 := s (15,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r56 := s (15,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r57 := e (16,7,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r55 r56 r2 r3 (by decide +kernel)
  have r58 := s (15,5,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r59 := e (16,6,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r56 r58 r2 r3 (by decide +kernel)
  have r60 := e (17,7,-2) (30,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r57 r59 r56 r56 (by decide +kernel)
  have r61 := e (-2,0,1) (166,44,-22) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r40 r48 r54 r60 (by decide +kernel)
  have r62 := s (-6,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r63 := e (-5,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r41 r62 r2 r3 (by decide +kernel)
  have r64 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r65 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r2 r64 r2 r3 (by decide +kernel)
  have r66 := e (-4,-3,1) (-4,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r42 r63 r65 r41 (by decide +kernel)
  have r67 := s (-21,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r68 := e (-3,-2,1) (-20,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r44 r66 r67 r3 (by decide +kernel)
  have r69 := s (15,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r70 := e (16,5,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r58 r69 r2 r3 (by decide +kernel)
  have r71 := e (17,6,-2) (30,10,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r59 r70 r58 r58 (by decide +kernel)
  have r72 := s (-14,-5,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r73 := s (-14,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r74 := e (-13,-5,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r72 r73 r2 r3 (by decide +kernel)
  have r75 := s (-14,-7,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r76 := e (-13,-6,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r73 r75 r2 r3 (by decide +kernel)
  have r77 := e (-12,-5,2) (-28,-12,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r74 r76 r73 r73 (by decide +kernel)
  have r78 := s (-14,-3,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r79 := s (-14,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r80 := e (-13,-3,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r78 r79 r2 r3 (by decide +kernel)
  have r81 := e (-13,-4,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r79 r72 r2 r3 (by decide +kernel)
  have r82 := e (-12,-3,2) (-28,-8,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r80 r81 r79 r79 (by decide +kernel)
  have r83 := e (18,7,-2) (-56,-20,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r60 r71 r77 r82 (by decide +kernel)
  have r84 := e (-2,-1,1) (-26,-10,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r48 r68 r71 r83 (by decide +kernel)
  have r85 := s (-172,-44,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r86 := s (-172,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r87 := e (-171,-44,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r85 r86 r2 r3 (by decide +kernel)
  have r88 := s (-172,-46,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r89 := e (-171,-45,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r86 r88 r2 r3 (by decide +kernel)
  have r90 := e (-170,-44,23) (-344,-90,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r87 r89 r86 r86 (by decide +kernel)
  have r91 := s (-171,-46,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r92 := e (-170,-45,23) (-171,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r89 r91 r88 r3 (by decide +kernel)
  have r93 := s (173,46,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r94 := s (173,45,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r95 := e (174,46,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r93 r94 r2 r3 (by decide +kernel)
  have r96 := s (173,44,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r97 := e (174,45,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r94 r96 r2 r3 (by decide +kernel)
  have r98 := e (175,46,-23) (346,90,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r95 r97 r94 r94 (by decide +kernel)
  have r99 := e (-169,-44,23) (348,91,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r90 r92 r98 r43 (by decide +kernel)
  have r100 := s (-171,-47,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r101 := e (-170,-46,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r91 r100 r2 r3 (by decide +kernel)
  have r102 := e (-169,-45,23) (-169,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r92 r101 r65 r91 (by decide +kernel)
  have r103 := s (-516,-135,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r104 := e (-168,-44,23) (-515,-134,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r99 r102 r103 r3 (by decide +kernel)
  have r105 := s (-171,-48,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r106 := e (-170,-47,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r100 r105 r2 r3 (by decide +kernel)
  have r107 := e (-169,-46,23) (-342,-94,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r101 r106 r100 r100 (by decide +kernel)
  have r108 := s (172,49,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r109 := s (172,48,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r110 := e (173,49,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r108 r109 r2 r3 (by decide +kernel)
  have r111 := s (172,47,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r112 := e (173,48,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r109 r111 r2 r3 (by decide +kernel)
  have r113 := e (174,49,-23) (344,96,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r110 r112 r109 r109 (by decide +kernel)
  have r114 := e (-168,-45,23) (345,96,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r102 r107 r2 r113 (by decide +kernel)
  have r115 := s (345,90,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r116 := s (345,89,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r117 := e (346,90,-46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r115 r116 r2 r3 (by decide +kernel)
  have r118 := s (345,88,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r119 := e (346,89,-46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r116 r118 r2 r3 (by decide +kernel)
  have r120 := e (347,90,-46) (690,178,-92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r117 r119 r116 r116 (by decide +kernel)
  have r121 := s (346,88,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r122 := e (347,89,-46) (346,89,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r119 r121 r118 r3 (by decide +kernel)
  have r123 := s (-344,-88,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r124 := s (-344,-89,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r125 := e (-343,-88,46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r123 r124 r2 r3 (by decide +kernel)
  have r126 := s (-344,-90,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r127 := e (-343,-89,46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r124 r126 r2 r3 (by decide +kernel)
  have r128 := e (-342,-88,46) (-688,-178,92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r125 r127 r124 r124 (by decide +kernel)
  have r129 := e (348,90,-46) (-686,-177,92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r120 r122 r128 r43 (by decide +kernel)
  have r130 := s (-515,-140,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r131 := s (-515,-141,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r132 := e (-514,-140,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r130 r131 r2 r3 (by decide +kernel)
  have r133 := s (-515,-142,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r134 := e (-514,-141,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r131 r133 r2 r3 (by decide +kernel)
  have r135 := e (-513,-140,69) (-1030,-282,138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r132 r134 r131 r131 (by decide +kernel)
  have r136 := s (-515,-143,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r137 := e (-514,-142,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r133 r136 r2 r3 (by decide +kernel)
  have r138 := e (-513,-141,69) (-1030,-284,138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r134 r137 r133 r133 (by decide +kernel)
  have r139 := s (516,142,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r140 := s (516,141,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r141 := e (517,142,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r139 r140 r2 r3 (by decide +kernel)
  have r142 := s (517,141,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r143 := e (518,142,-69) (517,142,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r141 r142 r140 r3 (by decide +kernel)
  have r144 := s (516,144,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r145 := s (516,143,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r146 := e (517,144,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r144 r145 r2 r3 (by decide +kernel)
  have r147 := e (517,143,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r145 r139 r2 r3 (by decide +kernel)
  have r148 := e (518,144,-69) (1032,286,-138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r146 r147 r145 r145 (by decide +kernel)
  have r149 := e (-512,-140,69) (1549,428,-207) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r135 r138 r143 r148 (by decide +kernel)
  have r150 := e (-167,-44,23) (863,251,-115) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r104 r114 r129 r149 (by decide +kernel)
  have r151 := s (22,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r152 := s (22,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r153 := e (23,10,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r151 r152 r2 r3 (by decide +kernel)
  have r154 := s (23,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r155 := e (24,10,-3) (23,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r153 r154 r152 r3 (by decide +kernel)
  have r156 := s (23,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r157 := e (24,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r154 r156 r2 r3 (by decide +kernel)
  have r158 := e (25,10,-3) (25,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r155 r157 r65 r154 (by decide +kernel)
  have r159 := e (-1,0,1) (888,261,-118) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r61 r84 r150 r158 (by decide +kernel)
  exact stop (0,0,1) r159 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart138 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : T ≤ 7*K+5*D) (_b4 : 46*T < 345*K+88*D) (_b5 : 345*K+87*D ≤ 46*T) (_b6 : 515*K+143*D < 69*T) (_b7 : 69*T < 516*K+140*D) (_b8 : 22*K+8*D ≤ 3*T)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-7,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r1 := s (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r4 := e (-6,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-7,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r6 := e (-6,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-5,0,1) (-14,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-7,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r9 := e (-6,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-5,-1,1) (-14,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (8,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r12 := s (8,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r13 := e (9,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (8,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r15 := e (9,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r12 r14 r2 r3 (by decide +kernel)
  have r16 := e (10,2,-1) (16,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r13 r15 r12 r12 (by decide +kernel)
  have r17 := s (8,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r18 := s (8,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r19 := e (9,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r17 r18 r2 r3 (by decide +kernel)
  have r20 := e (9,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r18 r11 r2 r3 (by decide +kernel)
  have r21 := e (10,4,-1) (16,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r19 r20 r18 r18 (by decide +kernel)
  have r22 := e (-4,0,1) (32,8,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r7 r10 r16 r21 (by decide +kernel)
  have r23 := s (-7,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r24 := e (-6,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r8 r23 r2 r3 (by decide +kernel)
  have r25 := e (-5,-2,1) (-14,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r9 r24 r8 r8 (by decide +kernel)
  have r26 := e (10,3,-1) (16,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r20 r13 r11 r11 (by decide +kernel)
  have r27 := s (8,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r28 := e (9,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r27 r17 r2 r3 (by decide +kernel)
  have r29 := e (10,5,-1) (16,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r28 r19 r17 r17 (by decide +kernel)
  have r30 := e (-4,-1,1) (32,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r10 r25 r26 r29 (by decide +kernel)
  have r31 := s (-37,-8,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r32 := s (-37,-9,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r33 := e (-36,-8,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r31 r32 r2 r3 (by decide +kernel)
  have r34 := s (-37,-10,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r35 := e (-36,-9,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r32 r34 r2 r3 (by decide +kernel)
  have r36 := e (-35,-8,5) (-74,-18,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r33 r35 r32 r32 (by decide +kernel)
  have r37 := s (-36,-12,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r38 := s (-36,-13,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r39 := e (-35,-12,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r37 r38 r2 r3 (by decide +kernel)
  have r40 := e (-3,0,1) (-72,-17,10) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r22 r30 r36 r39 (by decide +kernel)
  have r41 := s (-6,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r42 := e (-5,-3,1) (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r24 r41 r23 r3 (by decide +kernel)
  have r43 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r44 := e (-4,-2,1) (18,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r25 r42 r21 r43 (by decide +kernel)
  have r45 := s (-36,-14,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r46 := e (-35,-13,5) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r38 r45 r2 r3 (by decide +kernel)
  have r47 := s (-21,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r48 := e (-3,-1,1) (-19,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r30 r44 r46 r47 (by decide +kernel)
  have r49 := s (68,17,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r50 := s (68,16,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r51 := e (69,17,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r49 r50 r2 r3 (by decide +kernel)
  have r52 := s (68,15,-9) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r53 := e (69,16,-9) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r50 r52 r2 r3 (by decide +kernel)
  have r54 := e (70,17,-9) (136,32,-18) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r51 r53 r50 r50 (by decide +kernel)
  have r55 := s (15,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r56 := s (15,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r57 := e (16,7,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r55 r56 r2 r3 (by decide +kernel)
  have r58 := s (15,5,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r59 := e (16,6,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r56 r58 r2 r3 (by decide +kernel)
  have r60 := e (17,7,-2) (30,12,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r57 r59 r56 r56 (by decide +kernel)
  have r61 := e (-2,0,1) (166,44,-22) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r40 r48 r54 r60 (by decide +kernel)
  have r62 := s (-6,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r63 := e (-5,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r41 r62 r2 r3 (by decide +kernel)
  have r64 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r65 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r2 r64 r2 r3 (by decide +kernel)
  have r66 := e (-4,-3,1) (-4,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r42 r63 r65 r41 (by decide +kernel)
  have r67 := s (-21,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r68 := e (-3,-2,1) (-20,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r44 r66 r67 r3 (by decide +kernel)
  have r69 := s (15,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r70 := e (16,5,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r58 r69 r2 r3 (by decide +kernel)
  have r71 := e (17,6,-2) (30,10,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r59 r70 r58 r58 (by decide +kernel)
  have r72 := s (-14,-5,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r73 := s (-14,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r74 := e (-13,-5,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r72 r73 r2 r3 (by decide +kernel)
  have r75 := s (-14,-7,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r76 := e (-13,-6,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r73 r75 r2 r3 (by decide +kernel)
  have r77 := e (-12,-5,2) (-28,-12,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r74 r76 r73 r73 (by decide +kernel)
  have r78 := s (-14,-3,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r79 := s (-14,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r80 := e (-13,-3,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r78 r79 r2 r3 (by decide +kernel)
  have r81 := e (-13,-4,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r79 r72 r2 r3 (by decide +kernel)
  have r82 := e (-12,-3,2) (-28,-8,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r80 r81 r79 r79 (by decide +kernel)
  have r83 := e (18,7,-2) (-56,-20,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r60 r71 r77 r82 (by decide +kernel)
  have r84 := e (-2,-1,1) (-26,-10,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r48 r68 r71 r83 (by decide +kernel)
  have r85 := s (-172,-44,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r86 := s (-172,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r87 := e (-171,-44,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r85 r86 r2 r3 (by decide +kernel)
  have r88 := s (-172,-46,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r89 := e (-171,-45,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r86 r88 r2 r3 (by decide +kernel)
  have r90 := e (-170,-44,23) (-344,-90,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r87 r89 r86 r86 (by decide +kernel)
  have r91 := s (-171,-46,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r92 := e (-170,-45,23) (-171,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r89 r91 r88 r3 (by decide +kernel)
  have r93 := s (173,46,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r94 := s (173,45,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r95 := e (174,46,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r93 r94 r2 r3 (by decide +kernel)
  have r96 := s (173,44,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r97 := e (174,45,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r94 r96 r2 r3 (by decide +kernel)
  have r98 := e (175,46,-23) (346,90,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r95 r97 r94 r94 (by decide +kernel)
  have r99 := e (-169,-44,23) (348,91,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r90 r92 r98 r43 (by decide +kernel)
  have r100 := s (-171,-47,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r101 := e (-170,-46,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r91 r100 r2 r3 (by decide +kernel)
  have r102 := e (-169,-45,23) (-169,-45,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r92 r101 r65 r91 (by decide +kernel)
  have r103 := s (-516,-135,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r104 := e (-168,-44,23) (-515,-134,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r99 r102 r103 r3 (by decide +kernel)
  have r105 := s (-171,-48,23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r106 := e (-170,-47,23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r100 r105 r2 r3 (by decide +kernel)
  have r107 := e (-169,-46,23) (-342,-94,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r101 r106 r100 r100 (by decide +kernel)
  have r108 := s (172,49,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r109 := s (172,48,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r110 := e (173,49,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r108 r109 r2 r3 (by decide +kernel)
  have r111 := s (172,47,-23) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r112 := e (173,48,-23) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r109 r111 r2 r3 (by decide +kernel)
  have r113 := e (174,49,-23) (344,96,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r110 r112 r109 r109 (by decide +kernel)
  have r114 := e (-168,-45,23) (345,96,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r102 r107 r2 r113 (by decide +kernel)
  have r115 := s (345,90,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r116 := s (345,89,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r117 := e (346,90,-46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r115 r116 r2 r3 (by decide +kernel)
  have r118 := s (345,88,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r119 := e (346,89,-46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r116 r118 r2 r3 (by decide +kernel)
  have r120 := e (347,90,-46) (690,178,-92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r117 r119 r116 r116 (by decide +kernel)
  have r121 := s (346,88,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r122 := e (347,89,-46) (346,89,-46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r119 r121 r118 r3 (by decide +kernel)
  have r123 := s (-344,-88,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r124 := s (-344,-89,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r125 := e (-343,-88,46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r123 r124 r2 r3 (by decide +kernel)
  have r126 := s (-344,-90,46) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r127 := e (-343,-89,46) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r124 r126 r2 r3 (by decide +kernel)
  have r128 := e (-342,-88,46) (-688,-178,92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r125 r127 r124 r124 (by decide +kernel)
  have r129 := e (348,90,-46) (-686,-177,92) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r120 r122 r128 r43 (by decide +kernel)
  have r130 := s (-515,-140,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r131 := s (-515,-141,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r132 := e (-514,-140,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r130 r131 r2 r3 (by decide +kernel)
  have r133 := s (-515,-142,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r134 := e (-514,-141,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r131 r133 r2 r3 (by decide +kernel)
  have r135 := e (-513,-140,69) (-1030,-282,138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r132 r134 r131 r131 (by decide +kernel)
  have r136 := s (-515,-143,69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r137 := e (-514,-142,69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r133 r136 r2 r3 (by decide +kernel)
  have r138 := e (-513,-141,69) (-1030,-284,138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r134 r137 r133 r133 (by decide +kernel)
  have r139 := s (516,142,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r140 := s (516,141,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r141 := e (517,142,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r139 r140 r2 r3 (by decide +kernel)
  have r142 := s (516,140,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r143 := e (517,141,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r140 r142 r2 r3 (by decide +kernel)
  have r144 := e (518,142,-69) (1032,282,-138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r141 r143 r140 r140 (by decide +kernel)
  have r145 := s (516,144,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r146 := s (516,143,-69) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r147 := e (517,144,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r145 r146 r2 r3 (by decide +kernel)
  have r148 := e (517,143,-69) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r146 r139 r2 r3 (by decide +kernel)
  have r149 := e (518,144,-69) (1032,286,-138) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r147 r148 r146 r146 (by decide +kernel)
  have r150 := e (-512,-140,69) (2064,568,-276) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r135 r138 r144 r149 (by decide +kernel)
  have r151 := e (-167,-44,23) (1378,391,-184) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r104 r114 r129 r150 (by decide +kernel)
  have r152 := s (22,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r153 := s (22,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r154 := e (23,10,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r152 r153 r2 r3 (by decide +kernel)
  have r155 := s (23,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r156 := e (24,10,-3) (23,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r154 r155 r153 r3 (by decide +kernel)
  have r157 := s (23,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)
  have r158 := e (24,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r155 r157 r2 r3 (by decide +kernel)
  have r159 := e (25,10,-3) (25,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r156 r158 r65 r155 (by decide +kernel)
  have r160 := e (-1,0,1) (1403,401,-187) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega) r61 r84 r151 r159 (by decide +kernel)
  exact stop (0,0,1) r160 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7 _b8; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart50 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 6*K+2*D < T) (_b4 : 2*T < 13*K) (_b5 : 3*T ≤ 17*K+11*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r9 := e (-4,-1,1) (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r6 r8 r5 r3 (by decide +kernel)
  have r10 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r11 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r12 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r10 r11 r2 r3 (by decide +kernel)
  have r13 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r14 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r11 r13 r2 r3 (by decide +kernel)
  have r15 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r12 r14 r11 r11 (by decide +kernel)
  have r16 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r17 := e (-3,0,1) (16,3,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r7 r9 r15 r16 (by decide +kernel)
  have r18 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r19 := e (-4,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r8 r18 r2 r3 (by decide +kernel)
  have r20 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r21 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r2 r20 r2 r3 (by decide +kernel)
  have r22 := e (-3,-1,1) (-3,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r9 r19 r21 r8 (by decide +kernel)
  have r23 := s (-18,-3,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r24 := e (-2,0,1) (-17,-2,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r17 r22 r23 r3 (by decide +kernel)
  have r25 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r26 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r18 r25 r2 r3 (by decide +kernel)
  have r27 := e (-3,-2,1) (-10,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r19 r26 r18 r18 (by decide +kernel)
  have r28 := s (6,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r29 := s (6,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r30 := e (7,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r28 r29 r2 r3 (by decide +kernel)
  have r31 := s (6,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r32 := e (7,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r29 r31 r2 r3 (by decide +kernel)
  have r33 := e (8,5,-1) (12,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r30 r32 r29 r29 (by decide +kernel)
  have r34 := e (-2,-1,1) (13,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r22 r27 r2 r33 (by decide +kernel)
  have r35 := s (13,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r36 := s (13,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r37 := e (14,2,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r35 r36 r2 r3 (by decide +kernel)
  have r38 := s (13,0,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r39 := e (14,1,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r36 r38 r2 r3 (by decide +kernel)
  have r40 := e (15,2,-2) (26,2,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r37 r39 r36 r36 (by decide +kernel)
  have r41 := s (14,0,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r42 := e (15,1,-2) (14,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r39 r41 r38 r3 (by decide +kernel)
  have r43 := s (-12,0,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r44 := s (-12,-1,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r45 := e (-11,0,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r43 r44 r2 r3 (by decide +kernel)
  have r46 := s (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r47 := e (-11,-1,2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r44 r46 r2 r3 (by decide +kernel)
  have r48 := e (-10,0,2) (-24,-2,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r45 r47 r44 r44 (by decide +kernel)
  have r49 := e (16,2,-2) (-22,-1,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r40 r42 r48 r16 (by decide +kernel)
  have r50 := s (-17,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r51 := s (-17,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r52 := e (-16,-8,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r50 r51 r2 r3 (by decide +kernel)
  have r53 := s (-17,-10,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r54 := e (-16,-9,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r51 r53 r2 r3 (by decide +kernel)
  have r55 := e (-15,-8,3) (-34,-18,6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r52 r54 r51 r51 (by decide +kernel)
  have r56 := s (-16,-10,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r57 := e (-15,-9,3) (-16,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r54 r56 r53 r3 (by decide +kernel)
  have r58 := s (18,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r59 := s (18,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r60 := e (19,10,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r58 r59 r2 r3 (by decide +kernel)
  have r61 := s (18,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r62 := e (19,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r59 r61 r2 r3 (by decide +kernel)
  have r63 := e (20,10,-3) (36,18,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r60 r62 r59 r59 (by decide +kernel)
  have r64 := e (-14,-8,3) (38,19,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r55 r57 r63 r16 (by decide +kernel)
  have r65 := e (-1,0,1) (16,18,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r24 r34 r49 r64 (by decide +kernel)
  exact stop (0,0,1) r65 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart51 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 2*T < 13*K+D) (_b4 : 13*K ≤ 2*T) (_b5 : 17*K+10*D < 3*T) (_b6 : 3*T ≤ 17*K+11*D) (_b7 : 3*T ≤ 18*K+7*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r9 := e (-4,-1,1) (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r6 r8 r5 r3 (by decide +kernel)
  have r10 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r11 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r12 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r10 r11 r2 r3 (by decide +kernel)
  have r13 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r14 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r11 r13 r2 r3 (by decide +kernel)
  have r15 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r12 r14 r11 r11 (by decide +kernel)
  have r16 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r17 := e (-3,0,1) (16,3,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r7 r9 r15 r16 (by decide +kernel)
  have r18 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r19 := e (-4,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r8 r18 r2 r3 (by decide +kernel)
  have r20 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r21 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r2 r20 r2 r3 (by decide +kernel)
  have r22 := e (-3,-1,1) (-3,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r9 r19 r21 r8 (by decide +kernel)
  have r23 := s (-18,-3,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r24 := e (-2,0,1) (-17,-2,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r17 r22 r23 r3 (by decide +kernel)
  have r25 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r26 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r18 r25 r2 r3 (by decide +kernel)
  have r27 := e (-3,-2,1) (-10,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r19 r26 r18 r18 (by decide +kernel)
  have r28 := s (6,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r29 := s (6,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r30 := e (7,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r28 r29 r2 r3 (by decide +kernel)
  have r31 := s (6,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r32 := e (7,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r29 r31 r2 r3 (by decide +kernel)
  have r33 := e (8,5,-1) (12,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r30 r32 r29 r29 (by decide +kernel)
  have r34 := e (-2,-1,1) (13,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r22 r27 r2 r33 (by decide +kernel)
  have r35 := s (13,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r36 := s (13,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r37 := e (14,2,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r35 r36 r2 r3 (by decide +kernel)
  have r38 := s (14,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r39 := e (15,2,-2) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r37 r38 r36 r3 (by decide +kernel)
  have r40 := s (14,0,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r41 := e (15,1,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r38 r40 r2 r3 (by decide +kernel)
  have r42 := e (16,2,-2) (16,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r39 r41 r21 r38 (by decide +kernel)
  have r43 := s (-17,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r44 := s (-17,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r45 := e (-16,-8,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r43 r44 r2 r3 (by decide +kernel)
  have r46 := s (-17,-10,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r47 := e (-16,-9,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r44 r46 r2 r3 (by decide +kernel)
  have r48 := e (-15,-8,3) (-34,-18,6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r45 r47 r44 r44 (by decide +kernel)
  have r49 := s (-16,-10,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r50 := e (-15,-9,3) (-16,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r47 r49 r46 r3 (by decide +kernel)
  have r51 := s (18,10,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r52 := s (18,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r53 := e (19,10,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r51 r52 r2 r3 (by decide +kernel)
  have r54 := s (18,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)
  have r55 := e (19,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r52 r54 r2 r3 (by decide +kernel)
  have r56 := e (20,10,-3) (36,18,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r53 r55 r52 r52 (by decide +kernel)
  have r57 := e (-14,-8,3) (38,19,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r48 r50 r56 r16 (by decide +kernel)
  have r58 := e (-1,0,1) (54,21,-8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega) r24 r34 r42 r57 (by decide +kernel)
  exact stop (0,0,1) r58 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6 _b7; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart53 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 6*K+2*D < T) (_b4 : 2*T < 13*K+D) (_b5 : 3*T ≤ 17*K+10*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r1 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r4 := e (-5,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r6 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-4,0,1) (-12,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r9 := e (-4,-1,1) (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r6 r8 r5 r3 (by decide +kernel)
  have r10 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r11 := s (7,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r12 := e (8,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r10 r11 r2 r3 (by decide +kernel)
  have r13 := s (7,0,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r14 := e (8,1,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r11 r13 r2 r3 (by decide +kernel)
  have r15 := e (9,2,-1) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r12 r14 r11 r11 (by decide +kernel)
  have r16 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r17 := e (-3,0,1) (16,3,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r7 r9 r15 r16 (by decide +kernel)
  have r18 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r19 := e (-4,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r8 r18 r2 r3 (by decide +kernel)
  have r20 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r21 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r2 r20 r2 r3 (by decide +kernel)
  have r22 := e (-3,-1,1) (-3,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r9 r19 r21 r8 (by decide +kernel)
  have r23 := s (-18,-3,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r24 := e (-2,0,1) (-17,-2,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r17 r22 r23 r3 (by decide +kernel)
  have r25 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r26 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r18 r25 r2 r3 (by decide +kernel)
  have r27 := e (-3,-2,1) (-10,-6,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r19 r26 r18 r18 (by decide +kernel)
  have r28 := s (6,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r29 := s (6,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r30 := e (7,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r28 r29 r2 r3 (by decide +kernel)
  have r31 := s (6,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r32 := e (7,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r29 r31 r2 r3 (by decide +kernel)
  have r33 := e (8,5,-1) (12,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r30 r32 r29 r29 (by decide +kernel)
  have r34 := e (-2,-1,1) (13,8,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r22 r27 r2 r33 (by decide +kernel)
  have r35 := s (13,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r36 := s (13,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r37 := e (14,2,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r35 r36 r2 r3 (by decide +kernel)
  have r38 := s (14,1,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r39 := e (15,2,-2) (14,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r37 r38 r36 r3 (by decide +kernel)
  have r40 := s (14,0,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r41 := e (15,1,-2) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r38 r40 r2 r3 (by decide +kernel)
  have r42 := e (16,2,-2) (16,2,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r39 r41 r21 r38 (by decide +kernel)
  have r43 := s (-17,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r44 := s (-17,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r45 := e (-16,-8,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r43 r44 r2 r3 (by decide +kernel)
  have r46 := s (-16,-9,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r47 := e (-15,-8,3) (-16,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r45 r46 r44 r3 (by decide +kernel)
  have r48 := s (-16,-10,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r49 := e (-15,-9,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r46 r48 r2 r3 (by decide +kernel)
  have r50 := e (-14,-8,3) (-14,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r47 r49 r21 r46 (by decide +kernel)
  have r51 := e (-1,0,1) (2,-6,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r24 r34 r42 r50 (by decide +kernel)
  exact stop (0,0,1) r51 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart56 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 55*K+27*D < 7*T) (_b4 : 2*T ≤ 15*K+10*D) (_b5 : 2*T < 16*K+7*D) (_b6 : 38*K+23*D ≤ 5*T)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-8,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r1 := s (-8,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r4 := e (-7,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-8,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r6 := e (-7,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r1 r5 r2 r3 (by decide +kernel)
  have r7 := e (-6,0,1) (-16,-2,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r4 r6 r1 r1 (by decide +kernel)
  have r8 := s (-8,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r9 := e (-7,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r5 r8 r2 r3 (by decide +kernel)
  have r10 := e (-6,-1,1) (-16,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r6 r9 r5 r5 (by decide +kernel)
  have r11 := s (9,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r12 := s (9,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r13 := e (10,2,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r11 r12 r2 r3 (by decide +kernel)
  have r14 := s (10,1,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r15 := e (11,2,-1) (10,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r13 r14 r12 r3 (by decide +kernel)
  have r16 := s (9,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r17 := s (9,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r18 := e (10,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r16 r17 r2 r3 (by decide +kernel)
  have r19 := e (10,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r17 r11 r2 r3 (by decide +kernel)
  have r20 := e (11,4,-1) (18,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r18 r19 r17 r17 (by decide +kernel)
  have r21 := e (-5,0,1) (28,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r7 r10 r15 r20 (by decide +kernel)
  have r22 := s (-7,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r23 := e (-6,-2,1) (-7,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r9 r22 r8 r3 (by decide +kernel)
  have r24 := e (11,3,-1) (18,4,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r19 r13 r11 r11 (by decide +kernel)
  have r25 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r26 := e (-5,-1,1) (20,5,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r10 r23 r24 r25 (by decide +kernel)
  have r27 := s (-33,-8,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r28 := s (-33,-9,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r29 := e (-32,-8,4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r27 r28 r2 r3 (by decide +kernel)
  have r30 := s (-25,-5,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r31 := s (-25,-6,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r32 := e (-24,-5,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r30 r31 r2 r3 (by decide +kernel)
  have r33 := e (-4,0,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r21 r26 r29 r32 (by decide +kernel)
  have r34 := s (-7,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r35 := e (-6,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r22 r34 r2 r3 (by decide +kernel)
  have r36 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r37 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r2 r36 r2 r3 (by decide +kernel)
  have r38 := e (-5,-2,1) (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r23 r35 r37 r22 (by decide +kernel)
  have r39 := s (-25,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r40 := e (-24,-6,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r31 r39 r2 r3 (by decide +kernel)
  have r41 := e (-4,-1,1) (3,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r26 r38 r40 r3 (by decide +kernel)
  have r42 := e (-3,0,1) (-5,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r33 r41 r9 r23 (by decide +kernel)
  have r43 := s (-7,-5,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r44 := e (-6,-4,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r34 r43 r2 r3 (by decide +kernel)
  have r45 := e (-5,-3,1) (-14,-8,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r35 r44 r34 r34 (by decide +kernel)
  have r46 := s (8,6,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r47 := s (8,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r48 := e (9,6,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r46 r47 r2 r3 (by decide +kernel)
  have r49 := s (8,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r50 := e (9,5,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r47 r49 r2 r3 (by decide +kernel)
  have r51 := e (10,6,-1) (16,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r48 r50 r47 r47 (by decide +kernel)
  have r52 := e (-4,-2,1) (17,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r38 r45 r2 r51 (by decide +kernel)
  have r53 := s (-23,-11,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r54 := s (-23,-12,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r55 := e (-22,-11,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r53 r54 r2 r3 (by decide +kernel)
  have r56 := s (-23,-13,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r57 := e (-22,-12,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r54 r56 r2 r3 (by decide +kernel)
  have r58 := e (-21,-11,3) (-46,-24,6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r55 r57 r54 r54 (by decide +kernel)
  have r59 := s (-22,-13,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r60 := e (-21,-12,3) (-22,-12,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r57 r59 r56 r3 (by decide +kernel)
  have r61 := s (24,13,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r62 := s (24,12,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r63 := e (25,13,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r61 r62 r2 r3 (by decide +kernel)
  have r64 := s (24,11,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r65 := e (25,12,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r62 r64 r2 r3 (by decide +kernel)
  have r66 := e (26,13,-3) (48,24,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r63 r65 r62 r62 (by decide +kernel)
  have r67 := e (-20,-11,3) (50,25,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r58 r60 r66 r25 (by decide +kernel)
  have r68 := e (-3,-1,1) (52,26,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r41 r52 r35 r67 (by decide +kernel)
  have r69 := e (3,1,0) (2,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r25 r37 r2 r2 (by decide +kernel)
  have r70 := s (-55,-26,7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r71 := s (-55,-27,7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r72 := e (-54,-26,7) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r70 r71 r2 r3 (by decide +kernel)
  have r73 := e (-2,0,1) (4,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r42 r68 r69 r72 (by decide +kernel)
  have r74 := s (-7,-6,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r75 := e (-6,-5,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r43 r74 r2 r3 (by decide +kernel)
  have r76 := e (-5,-4,1) (-14,-10,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r44 r75 r43 r43 (by decide +kernel)
  have r77 := e (10,5,-1) (9,5,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r50 r16 r49 r3 (by decide +kernel)
  have r78 := s (8,7,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r79 := e (9,7,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r78 r46 r2 r3 (by decide +kernel)
  have r80 := e (10,7,-1) (16,12,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r79 r48 r46 r46 (by decide +kernel)
  have r81 := e (-4,-3,1) (25,17,-3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r45 r76 r77 r80 (by decide +kernel)
  have r82 := s (-22,-14,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r83 := e (-21,-13,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r59 r82 r2 r3 (by decide +kernel)
  have r84 := e (-20,-12,3) (-20,-12,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r60 r83 r37 r59 (by decide +kernel)
  have r85 := s (-29,-19,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r86 := s (-29,-20,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r87 := e (-28,-19,4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r85 r86 r2 r3 (by decide +kernel)
  have r88 := e (-3,-2,1) (-18,-11,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r52 r81 r84 r87 (by decide +kernel)
  have r89 := s (-54,-27,7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r90 := s (16,10,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r91 := e (-2,-1,1) (-38,-17,5) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r68 r88 r89 r90 (by decide +kernel)
  have r92 := s (32,17,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r93 := s (32,16,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r94 := e (33,17,-4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r92 r93 r2 r3 (by decide +kernel)
  have r95 := s (32,15,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r96 := e (33,16,-4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r93 r95 r2 r3 (by decide +kernel)
  have r97 := e (34,17,-4) (64,32,-8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r94 r96 r93 r93 (by decide +kernel)
  have r98 := s (32,14,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r99 := e (33,15,-4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r95 r98 r2 r3 (by decide +kernel)
  have r100 := e (34,16,-4) (64,30,-8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r96 r99 r95 r95 (by decide +kernel)
  have r101 := s (-31,-15,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r102 := s (-31,-16,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r103 := e (-30,-15,4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r101 r102 r2 r3 (by decide +kernel)
  have r104 := s (-30,-16,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r105 := e (-29,-15,4) (-30,-15,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r103 r104 r102 r3 (by decide +kernel)
  have r106 := s (-31,-13,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r107 := s (-31,-14,4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r108 := e (-30,-13,4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r106 r107 r2 r3 (by decide +kernel)
  have r109 := e (-30,-14,4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r107 r101 r2 r3 (by decide +kernel)
  have r110 := e (-29,-13,4) (-62,-28,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r108 r109 r107 r107 (by decide +kernel)
  have r111 := e (35,17,-4) (-92,-43,12) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r97 r100 r105 r110 (by decide +kernel)
  have r112 := s (33,14,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r113 := e (34,15,-4) (33,15,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r99 r112 r98 r3 (by decide +kernel)
  have r114 := e (-29,-14,4) (-62,-30,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r109 r103 r101 r101 (by decide +kernel)
  have r115 := e (35,16,-4) (-60,-29,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r100 r113 r114 r25 (by decide +kernel)
  have r116 := s (127,60,-16) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r117 := s (127,59,-16) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r118 := e (128,60,-16) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r116 r117 r2 r3 (by decide +kernel)
  have r119 := s (95,46,-12) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r120 := s (95,45,-12) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r121 := e (96,46,-12) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r119 r120 r2 r3 (by decide +kernel)
  have r122 := e (36,17,-4) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r111 r115 r118 r121 (by decide +kernel)
  have r123 := s (33,13,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r124 := e (34,14,-4) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r112 r123 r2 r3 (by decide +kernel)
  have r125 := e (35,15,-4) (35,15,-4) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r113 r124 r37 r112 (by decide +kernel)
  have r126 := s (96,45,-12) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r127 := e (36,16,-4) (97,46,-12) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r115 r125 r126 r3 (by decide +kernel)
  have r128 := s (-63,-29,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r129 := s (-63,-30,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r130 := e (-62,-29,8) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r128 r129 r2 r3 (by decide +kernel)
  have r131 := s (-62,-30,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r132 := e (-61,-29,8) (-62,-29,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r130 r131 r129 r3 (by decide +kernel)
  have r133 := s (-62,-31,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)
  have r134 := e (-61,-30,8) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r131 r133 r2 r3 (by decide +kernel)
  have r135 := e (-60,-29,8) (-60,-29,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r132 r134 r37 r131 (by decide +kernel)
  have r136 := e (37,17,-4) (-58,-28,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r122 r127 r99 r135 (by decide +kernel)
  have r137 := e (-1,0,1) (-38,-23,6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega) r73 r91 r26 r136 (by decide +kernel)
  exact stop (0,0,1) r137 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5 _b6; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem chart62 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 0 ≤ D) (_b2 : 2*D < K) (_b3 : 2*T ≤ 13*K+5*D) (_b4 : 46*K+16*D ≤ 7*T) (_b5 : 7*K+D < T)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-7,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r1 := s (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r4 := e (-6,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r6 := e (-5,0,1) (-6,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r4 r5 r1 r3 (by decide +kernel)
  have r7 := s (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r8 := e (-5,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r5 r7 r2 r3 (by decide +kernel)
  have r9 := s (1,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r10 := e (2,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r2 r9 r2 r3 (by decide +kernel)
  have r11 := e (-4,0,1) (-4,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r6 r8 r10 r5 (by decide +kernel)
  have r12 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r13 := e (-5,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r7 r12 r2 r3 (by decide +kernel)
  have r14 := e (-4,-1,1) (-12,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r8 r13 r7 r7 (by decide +kernel)
  have r15 := s (7,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r16 := s (7,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r17 := e (8,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r15 r16 r2 r3 (by decide +kernel)
  have r18 := s (7,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r19 := e (8,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r16 r18 r2 r3 (by decide +kernel)
  have r20 := e (9,4,-1) (14,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r17 r19 r16 r16 (by decide +kernel)
  have r21 := e (-3,0,1) (15,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r11 r14 r2 r20 (by decide +kernel)
  have r22 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r23 := e (-4,-2,1) (-5,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r13 r22 r12 r3 (by decide +kernel)
  have r24 := s (8,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r25 := e (9,3,-1) (8,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r19 r24 r18 r3 (by decide +kernel)
  have r26 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r27 := e (-3,-1,1) (10,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r14 r23 r25 r26 (by decide +kernel)
  have r28 := s (-19,-6,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r29 := s (-19,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r30 := e (-18,-6,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r28 r29 r2 r3 (by decide +kernel)
  have r31 := s (-19,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r32 := e (-18,-7,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r29 r31 r2 r3 (by decide +kernel)
  have r33 := e (-17,-6,3) (-38,-14,6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r30 r32 r29 r29 (by decide +kernel)
  have r34 := s (-12,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r35 := e (-2,0,1) (-50,-18,8) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r21 r27 r33 r34 (by decide +kernel)
  have r36 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r37 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r22 r36 r2 r3 (by decide +kernel)
  have r38 := e (-3,-2,1) (-3,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r23 r37 r10 r22 (by decide +kernel)
  have r39 := s (-12,-5,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r40 := e (-2,-1,1) (-11,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r27 r38 r39 r3 (by decide +kernel)
  have r41 := s (46,18,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r42 := s (46,17,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r43 := e (47,18,-7) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r41 r42 r2 r3 (by decide +kernel)
  have r44 := s (47,17,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r45 := e (48,18,-7) (47,18,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r43 r44 r42 r3 (by decide +kernel)
  have r46 := s (47,16,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)
  have r47 := e (48,17,-7) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r44 r46 r2 r3 (by decide +kernel)
  have r48 := e (49,18,-7) (49,18,-7) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r45 r47 r10 r44 (by decide +kernel)
  have r49 := e (10,4,-1) (-3,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r20 r25 r23 r26 (by decide +kernel)
  have r50 := e (-1,0,1) (46,17,-6) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega) r35 r40 r48 r49 (by decide +kernel)
  exact stop (0,0,1) r50 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4 _b5; dsimp only; omega)

private theorem run0 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 45*D+69 ≤ 4*K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart0 K D ((28*K+15*D+5) / 5) ka da db ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run16 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 5 ≤ D ∧ 33*D+52 ≤ 4*K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart16 K D ((28*K+14*D+5) / 5) ka da db ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run41 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 19 ≤ D ∧ 14*K+171 ≤ 125*D ∧ 97*D+161 ≤ 14*K ∧ 9 ≤ D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart41 K D (max ((124*K+41*D+18) / 19) ((58*K+25*D+8) / 9)) ka da db ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run43 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 25*D+34 ≤ 4*K ∧ 5*D+25 ≤ K ∧ 19 ≤ D ∧ 7*K+86 ≤ 53*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart43 K D (max ((32*K+15*D+5) / 5) ((124*K+41*D+18) / 19)) ka da db ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run45 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 6*D+5 ≤ K ∧ 5*D+25 ≤ K ∧ 39*D+76 ≤ 7*K ∧ 14*K+171 ≤ 97*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart45 K D (max ((32*K+15*D+5) / 5) ((124*K+42*D+18) / 19)) ka da db ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run85 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 33*K ≤ 205*D ∧ 69 ≤ D ∧ 16*D+138 ≤ 3*K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart85 K D ((516*K+140*D+68) / 69) ka da db ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run138 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 23*K ≤ 143*D ∧ 46 ≤ D ∧ 3*K+137 ≤ 19*D ∧ 16*K+1 ≤ 101*D ∧ 22*D+140 ≤ 5*K ∧ 3*D+70 ≤ K ∧ K ≤ 7*D ∧ 104*D+95 ≤ 23*K ∧ 22*D+24 ≤ 5*K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart138 K D (max (max ((345*K+87*D+45) / 46) ((515*K+143*D+69) / 69)) ((22*K+8*D+2) / 3)) ka da db ?_ ?_ ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run50 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 4*D+3 ≤ K ∧ K+3 ≤ 5*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart50 K D ((6*K+2*D+1)) ka da db ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run51 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 2 ≤ D ∧ 5*K+3 ≤ 22*D ∧ 3*K+3 ≤ 14*D ∧ 17*D+8 ≤ 5*K ∧ 3 ≤ D ∧ 3*D+3 ≤ K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart51 K D (max ((13*K+1) / 2) ((17*K+10*D+3) / 3)) ka da db ?_ ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run53 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 3*D+3 ≤ K ∧ K+3 ≤ 4*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart53 K D ((6*K+2*D+1)) ka da db ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run56 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : 5*K+9 ≤ 16*D ∧ 5*D+16 ≤ 2*K ∧ K+5 ≤ 4*D ∧ 11*D+10 ≤ 4*K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart56 K D (max ((55*K+27*D+7) / 7) ((38*K+23*D+4) / 5)) ka da db ?_ ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

private theorem run62 (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (band : K+7 ≤ 3*D ∧ K+2 ≤ 3*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  apply chart62 K D (max ((46*K+16*D+6) / 7) ((7*K+D+1))) ka da db ?_ ?_ ?_ F init step
  all_goals clear * - ka da db band; omega

set_option maxHeartbeats 4500000 in
private theorem broad (K D : ℤ) (ka : 0 < K) (da : 0 ≤ D) (db : 2*D < K)
    (big : 532 ≤ K)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  by_cases p0 : 45*D+69 ≤ 4*K
  · exact run0 K D ka da db p0 F init step
  by_cases p16 : 5 ≤ D ∧ 33*D+52 ≤ 4*K
  · exact run16 K D ka da db p16 F init step
  by_cases p41 : 19 ≤ D ∧ 14*K+171 ≤ 125*D ∧ 97*D+161 ≤ 14*K ∧ 9 ≤ D
  · exact run41 K D ka da db p41 F init step
  by_cases p43 : 25*D+34 ≤ 4*K ∧ 5*D+25 ≤ K ∧ 19 ≤ D ∧ 7*K+86 ≤ 53*D
  · exact run43 K D ka da db p43 F init step
  by_cases p45 : 6*D+5 ≤ K ∧ 5*D+25 ≤ K ∧ 39*D+76 ≤ 7*K ∧ 14*K+171 ≤ 97*D
  · exact run45 K D ka da db p45 F init step
  by_cases p85 : 33*K ≤ 205*D ∧ 69 ≤ D ∧ 16*D+138 ≤ 3*K
  · exact run85 K D ka da db p85 F init step
  by_cases p138 : 23*K ≤ 143*D ∧ 46 ≤ D ∧ 3*K+137 ≤ 19*D ∧ 16*K+1 ≤ 101*D ∧ 22*D+140 ≤ 5*K ∧ 3*D+70 ≤ K ∧ K ≤ 7*D ∧ 104*D+95 ≤ 23*K ∧ 22*D+24 ≤ 5*K
  · exact run138 K D ka da db p138 F init step
  by_cases p50 : 4*D+3 ≤ K ∧ K+3 ≤ 5*D
  · exact run50 K D ka da db p50 F init step
  by_cases p51 : 2 ≤ D ∧ 5*K+3 ≤ 22*D ∧ 3*K+3 ≤ 14*D ∧ 17*D+8 ≤ 5*K ∧ 3 ≤ D ∧ 3*D+3 ≤ K
  · exact run51 K D ka da db p51 F init step
  by_cases p53 : 3*D+3 ≤ K ∧ K+3 ≤ 4*D
  · exact run53 K D ka da db p53 F init step
  by_cases p56 : 5*K+9 ≤ 16*D ∧ 5*D+16 ≤ 2*K ∧ K+5 ≤ 4*D ∧ 11*D+10 ≤ 4*K
  · exact run56 K D ka da db p56 F init step
  by_cases p62 : K+7 ≤ 3*D ∧ K+2 ≤ 3*D
  · exact run62 K D ka da db p62 F init step
  omega


-- A positive state stores the terms in base 8192, most recent first.
-- Zero is absorbing after the seed. Under immortality no digit can overflow:
-- the condition at index i + k gives the required upper bound on f i.
set_option maxHeartbeats 1400000 in
private theorem digitTest (k d : ℕ) (hk : 1 ≤ k) (hu : k < 532) (hd : 2*d < k)
    (test : (let n := k+d
     let row := fun (a L : ℕ) =>
        let i := a+1
        let get := fun j => L / 8192^(j-1) % 8192
        if i ≤ n then i + 8192*L
        else if L = 0 ∨ i ≤ get k then 0
        else get (get k) + get (get n) + 8192*L
     Nat.beq (Nat.rec (motive := fun _ => ℕ) 1 row (156+8*k)) 0) = true) :
    ¬ Immortal (k+d) k := by
  let n := k+d
  let row := fun (a L : ℕ) =>
        let i := a+1
        let get := fun j => L / 8192^(j-1) % 8192
        if i ≤ n then i + 8192*L
        else if L = 0 ∨ i ≤ get k then 0
        else get (get k) + get (get n) + 8192*L
  let L (a : ℕ) := Nat.rec (motive := fun _ => ℕ) 1 row a
  change Nat.beq (L (156+8*k)) 0 = true at test
  rintro ⟨f,init,step⟩
  have inv : ∀ a, a ≤ 156+8*k → L a ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ a →
      L a / 8192^(j-1) % 8192 = f (a+1-j) ∧ 0 < f (a+1-j) := by
    intro a
    induction a with
    | zero =>
      intro _
      exact ⟨by change 1 ≠ 0; omega, by omega⟩
    | succ a ih =>
      intro bound
      obtain ⟨live,old⟩ := ih (by omega)
      have recL : L (a+1) = row a (L a) := by rfl
      have push : L (a+1) = f (a+1) + 8192*L a ∧ 0 < f (a+1) ∧ f (a+1) < 8192 := by
        rw [recL]
        by_cases h : a+1 ≤ n
        · have seed := init (a+1) (by omega) h
          rw [seed]
          exact ⟨by simp only [row,if_pos h],Nat.succ_pos _,by omega⟩
        have h' : k+d < a+1 := by omega
        obtain ⟨p,q,r⟩ := step (a+1) h'
        change f (a+1-n) < a+1 at q
        have high := (step (a+1+k) (by omega)).1
        rw [Nat.add_sub_cancel] at high
        obtain ⟨eqk,kp⟩ := old k hk (by omega)
        obtain ⟨eqn,np⟩ := old n (by omega) (by omega)
        obtain ⟨eq1,p1⟩ := old (f (a+1-k)) kp (by omega)
        obtain ⟨eq2,p2⟩ := old (f (a+1-n)) np (by omega)
        have pass : ¬(L a = 0 ∨ a+1 ≤ f (a+1-k)) := by omega
        simp only [row, if_neg h, eqk, eqn, if_neg pass, eq1, eq2]
        dsimp [n] at *
        omega
      obtain ⟨eq,pos,lt⟩ := push
      refine ⟨by omega,?_⟩
      intro j hj le
      rw [eq]
      by_cases one : j = 1
      · subst j
        simpa only [Nat.sub_self, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt lt, Nat.add_sub_cancel] using And.intro (Eq.refl (f (a+1))) pos
      have ep : 8192^(j-1) = 8192 * 8192^(j-1-1) := by
        have e : j-1 = (j-1-1)+1 := by omega
        conv => lhs; rw [e,pow_succ']
      rw [ep,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt lt, zero_add]
      rw [show a+1+1-j = a+1-(j-1) by omega]
      exact old (j-1) (by omega) (by omega)
  exact (inv _ le_rfl).1 (Nat.eq_of_beq_eq_true test)

-- Each row first tries inexpensive affine tests. Only uncovered pairs reach digitTest.
-- The blocks keep the kernel's intermediate expressions bounded.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
private theorem smallBand (k d : ℕ) (hk : 1 ≤ k) (hu : k < 532) (hd : 2*d < k) :
    let C := fun K D : ℕ =>
      (let T := ((28*K+15*D+5) / 5); Nat.ble (28*K+15*D+1) (5*T) && Nat.ble (41*T) (232*K+96*D)) ||
      (let T := ((28*K+14*D+5) / 5); Nat.ble (28*K+14*D+1) (5*T) && Nat.ble (5*T) (28*K+15*D) && Nat.ble (31*T) (176*K+67*D)) ||
      (let T := (max ((124*K+41*D+18) / 19) ((58*K+25*D+8) / 9)); Nat.ble (19*T+1) (124*K+42*D) && Nat.ble (124*K+41*D) (19*T) && Nat.ble (9*T+1) (58*K+26*D) && Nat.ble (58*K+25*D) (9*T)) ||
      (let T := (max ((32*K+15*D+5) / 5) ((124*K+41*D+18) / 19)); Nat.ble (32*K+15*D+1) (5*T) && Nat.ble (19*T+1) (124*K+42*D) && Nat.ble (124*K+41*D) (19*T) && Nat.ble (9*T+1) (58*K+25*D)) ||
      (let T := (max ((32*K+15*D+5) / 5) ((124*K+42*D+18) / 19)); Nat.ble (5*T) (33*K+9*D) && Nat.ble (32*K+15*D+1) (5*T) && Nat.ble (124*K+42*D) (19*T) && Nat.ble (9*T+1) (58*K+25*D)) ||
      (let T := ((516*K+140*D+68) / 69); Nat.ble (T) (7*K+5*D) && Nat.ble (23*T+1) (172*K+47*D) && Nat.ble (46*T+1) (345*K+88*D) && Nat.ble (516*K+140*D) (69*T)) ||
      (let T := (max (max ((345*K+87*D+45) / 46) ((515*K+143*D+69) / 69)) ((22*K+8*D+2) / 3)); Nat.ble (T) (7*K+5*D) && Nat.ble (46*T+1) (345*K+88*D) && Nat.ble (345*K+87*D) (46*T) && Nat.ble (515*K+143*D+1) (69*T) && Nat.ble (69*T+1) (516*K+140*D) && Nat.ble (22*K+8*D) (3*T)) ||
      (let T := ((6*K+2*D+1)); Nat.ble (6*K+2*D+1) (T) && Nat.ble (2*T+1) (13*K) && Nat.ble (3*T) (17*K+11*D)) ||
      (let T := (max ((13*K+1) / 2) ((17*K+10*D+3) / 3)); Nat.ble (2*T+1) (13*K+D) && Nat.ble (13*K) (2*T) && Nat.ble (17*K+10*D+1) (3*T) && Nat.ble (3*T) (17*K+11*D) && Nat.ble (3*T) (18*K+7*D)) ||
      (let T := ((6*K+2*D+1)); Nat.ble (6*K+2*D+1) (T) && Nat.ble (2*T+1) (13*K+D) && Nat.ble (3*T) (17*K+10*D)) ||
      (let T := (max ((55*K+27*D+7) / 7) ((38*K+23*D+4) / 5)); Nat.ble (55*K+27*D+1) (7*T) && Nat.ble (2*T) (15*K+10*D) && Nat.ble (2*T+1) (16*K+7*D) && Nat.ble (38*K+23*D) (5*T)) ||
      (let T := (max ((46*K+16*D+6) / 7) ((7*K+D+1))); Nat.ble (2*T) (13*K+5*D) && Nat.ble (46*K+16*D) (7*T) && Nat.ble (7*K+D+1) (T)) ||
      (let n := K+D
            let row := fun (a L : ℕ) =>
               let i := a+1
               let get := fun j => L / 8192^(j-1) % 8192
               if i ≤ n then i + 8192*L
               else if L = 0 ∨ i ≤ get K then 0
               else get (get K) + get (get n) + 8192*L
            Nat.beq (Nat.rec (motive := fun _ => ℕ) 1 row (156+8*K)) 0)
    C k d = true := by
  intro C
  let segment := fun base len : ℕ =>
    Nat.rec (motive := fun _ => Bool) true (fun a acc =>
       let K := base+a
       acc && Nat.rec (motive := fun _ => Bool) true (fun D b => b && C K D) ((K+1)/2)) len
  have pick (p : ℕ → Bool) (n i : ℕ) (hi : i < n)
      (h : Nat.rec (motive := fun _ => Bool) true (fun j b => b && p j) n = true) :
      p i = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (_ && p n) = true at h
      obtain ⟨pre,last⟩ := Bool.and_eq_true _ _ |>.mp h
      by_cases he : i = n
      · rwa [he]
      exact ih (by omega) pre
  have extract (base len : ℕ) (yes : segment base len = true)
      (lt : base ≤ k) (rt : k < base+len) : C k d = true := by
    let part := fun K : ℕ =>
      Nat.rec (motive := fun _ => Bool) true (fun D b => b && C K D) ((K+1)/2)
    have sub := pick (fun a => part (base+a)) len (k-base) (by omega) yes
    rw [Nat.add_sub_of_le lt] at sub
    exact pick (C k) ((k+1)/2) d (by omega) sub
  by_cases h1 : k < 13
  · exact extract 1 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h13 : k < 25
  · exact extract 13 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h25 : k < 37
  · exact extract 25 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h37 : k < 49
  · exact extract 37 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h49 : k < 61
  · exact extract 49 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h61 : k < 73
  · exact extract 61 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h73 : k < 85
  · exact extract 73 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h85 : k < 97
  · exact extract 85 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h97 : k < 109
  · exact extract 97 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h109 : k < 121
  · exact extract 109 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h121 : k < 133
  · exact extract 121 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h133 : k < 145
  · exact extract 133 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h145 : k < 157
  · exact extract 145 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h157 : k < 169
  · exact extract 157 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h169 : k < 181
  · exact extract 169 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h181 : k < 193
  · exact extract 181 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h193 : k < 205
  · exact extract 193 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h205 : k < 217
  · exact extract 205 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h217 : k < 229
  · exact extract 217 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h229 : k < 241
  · exact extract 229 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h241 : k < 253
  · exact extract 241 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h253 : k < 265
  · exact extract 253 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h265 : k < 277
  · exact extract 265 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h277 : k < 289
  · exact extract 277 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h289 : k < 301
  · exact extract 289 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h301 : k < 313
  · exact extract 301 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h313 : k < 325
  · exact extract 313 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h325 : k < 337
  · exact extract 325 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h337 : k < 349
  · exact extract 337 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h349 : k < 361
  · exact extract 349 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h361 : k < 373
  · exact extract 361 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h373 : k < 385
  · exact extract 373 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h385 : k < 397
  · exact extract 385 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h397 : k < 409
  · exact extract 397 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h409 : k < 421
  · exact extract 409 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h421 : k < 433
  · exact extract 421 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h433 : k < 445
  · exact extract 433 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h445 : k < 457
  · exact extract 445 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h457 : k < 469
  · exact extract 457 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h469 : k < 481
  · exact extract 469 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h481 : k < 493
  · exact extract 481 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h493 : k < 505
  · exact extract 493 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h505 : k < 517
  · exact extract 505 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  by_cases h517 : k < 529
  · exact extract 517 12 (by unfold segment C; decide +kernel) (by omega) (by omega)
  exact extract 529 3 (by unfold segment C; decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 6500000 in
private theorem lowerBand (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (lo : 2*n < 3*k) :
    ¬ Immortal n k := by
  let d := n-k
  have hd : 2*d < k := by omega
  rw [show n = k+d by omega]
  intro h
  obtain ⟨F, init, step⟩ := extendTrajectory (show k ≤ k+d by omega) h
  push_cast at init step
  have ka : 0 < (k : ℤ) := by omega
  have da : 0 ≤ (d : ℤ) := by omega
  have db : 2*(d : ℤ) < k := by omega
  by_cases big : 532 ≤ k
  · exact broad k d ka da db (by omega) F init step
  have cases := smallBand k d hk (by omega) hd
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,or_assoc] at cases
  rcases cases with c0 | c16 | c41 | c43 | c45 | c85 | c138 | c50 | c51 | c53 | c56 | c62 | last
  · apply chart0 k d (↑(((28*k+15*d+5) / 5) : ℕ)) ka da db ?_ ?_ F init step
    all_goals clear * - c0; omega
  · apply chart16 k d (↑(((28*k+14*d+5) / 5) : ℕ)) ka da db ?_ ?_ ?_ F init step
    all_goals clear * - c16; omega
  · apply chart41 k d (↑((max ((124*k+41*d+18) / 19) ((58*k+25*d+8) / 9)) : ℕ)) ka da db ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c41; omega
  · apply chart43 k d (↑((max ((32*k+15*d+5) / 5) ((124*k+41*d+18) / 19)) : ℕ)) ka da db ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c43; omega
  · apply chart45 k d (↑((max ((32*k+15*d+5) / 5) ((124*k+42*d+18) / 19)) : ℕ)) ka da db ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c45; omega
  · apply chart85 k d (↑(((516*k+140*d+68) / 69) : ℕ)) ka da db ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c85; omega
  · apply chart138 k d (↑((max (max ((345*k+87*d+45) / 46) ((515*k+143*d+69) / 69)) ((22*k+8*d+2) / 3)) : ℕ)) ka da db ?_ ?_ ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c138; omega
  · apply chart50 k d (↑(((6*k+2*d+1)) : ℕ)) ka da db ?_ ?_ ?_ F init step
    all_goals clear * - c50; omega
  · apply chart51 k d (↑((max ((13*k+1) / 2) ((17*k+10*d+3) / 3)) : ℕ)) ka da db ?_ ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c51; omega
  · apply chart53 k d (↑(((6*k+2*d+1)) : ℕ)) ka da db ?_ ?_ ?_ F init step
    all_goals clear * - c53; omega
  · apply chart56 k d (↑((max ((55*k+27*d+7) / 7) ((38*k+23*d+4) / 5)) : ℕ)) ka da db ?_ ?_ ?_ ?_ F init step
    all_goals clear * - c56; omega
  · apply chart62 k d (↑((max ((46*k+16*d+6) / 7) ((7*k+d+1))) : ℕ)) ka da db ?_ ?_ ?_ F init step
    all_goals clear * - c62; omega
  · exact digitTest k d hk (by omega) hd last h

set_option maxHeartbeats 6400000 in
private theorem top2 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 5*K < 2*D) (_b2 : D+2 ≤ 3*K) (_b3 : 27*K+8*D < 3*T) (_b4 : 3*T < 30*K+7*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-13,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r1 := s (-13,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r4 := e (-12,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-12,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r6 := e (-11,0,1) (-12,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r4 r5 r1 r3 (by decide +kernel)
  have r7 := s (-11,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r8 := s (2,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r9 := e (-10,0,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r6 r7 r8 r3 (by decide +kernel)
  have r10 := s (-10,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r11 := e (-9,0,1) (-11,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r9 r10 r5 r3 (by decide +kernel)
  have r12 := s (-10,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r13 := e (-9,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r10 r12 r2 r3 (by decide +kernel)
  have r14 := s (3,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r15 := e (-8,0,1) (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r11 r13 r14 r10 (by decide +kernel)
  have r16 := s (-9,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r17 := e (-8,-1,1) (-9,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r13 r16 r12 r3 (by decide +kernel)
  have r18 := s (0,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r19 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r20 := e (-7,0,1) (2,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r15 r17 r18 r19 (by decide +kernel)
  have r21 := s (-8,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r22 := e (-7,-1,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r17 r21 r8 r3 (by decide +kernel)
  have r23 := e (-6,0,1) (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r20 r22 r21 r13 (by decide +kernel)
  have r24 := s (-8,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r25 := e (-7,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r21 r24 r2 r3 (by decide +kernel)
  have r26 := e (-6,-1,1) (-17,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r22 r25 r16 r21 (by decide +kernel)
  have r27 := s (9,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r28 := s (9,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r29 := e (10,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r27 r28 r2 r3 (by decide +kernel)
  have r30 := s (10,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r31 := e (11,4,-1) (10,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r29 r30 r28 r3 (by decide +kernel)
  have r32 := s (11,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r33 := e (12,4,-1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r31 r32 r8 r3 (by decide +kernel)
  have r34 := e (-5,0,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r23 r26 r3 r33 (by decide +kernel)
  have r35 := s (-7,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r36 := e (-6,-2,1) (-7,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r25 r35 r24 r3 (by decide +kernel)
  have r37 := s (11,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r38 := e (12,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r32 r37 r2 r3 (by decide +kernel)
  have r39 := e (-5,-1,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r26 r36 r38 r19 (by decide +kernel)
  have r40 := e (-4,0,1) (-16,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r34 r39 r21 r21 (by decide +kernel)
  have r41 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r42 := e (-5,-2,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r36 r41 r8 r3 (by decide +kernel)
  have r43 := e (-4,-1,1) (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r39 r42 r24 r25 (by decide +kernel)
  have r44 := e (13,4,-1) (21,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r33 r38 r30 r32 (by decide +kernel)
  have r45 := s (-2,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r46 := s (-2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r47 := e (-1,2,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r45 r46 r2 r3 (by decide +kernel)
  have r48 := s (-1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r49 := e (0,2,0) (-1,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r47 r48 r46 r3 (by decide +kernel)
  have r50 := e (1,2,0) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r49 r18 r8 r3 (by decide +kernel)
  have r51 := e (2,2,0) (0,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r50 r3 r48 r3 (by decide +kernel)
  have r52 := e (3,2,0) (4,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r51 r19 r14 r3 (by decide +kernel)
  have r53 := e (-3,0,1) (25,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r40 r43 r44 r52 (by decide +kernel)
  have r54 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r55 := e (-4,-2,1) (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r42 r54 r35 r3 (by decide +kernel)
  have r56 := e (3,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r19 r8 r2 r3 (by decide +kernel)
  have r57 := e (-3,-1,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r43 r55 r56 r56 (by decide +kernel)
  have r58 := s (-27,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r59 := e (-2,0,1) (-34,-9,4) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r53 r57 r58 r36 (by decide +kernel)
  have r60 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r61 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r54 r60 r2 r3 (by decide +kernel)
  have r62 := e (-3,-2,1) (-2,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r55 r61 r14 r54 (by decide +kernel)
  have r63 := e (-2,-1,1) (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r57 r62 r41 r49 (by decide +kernel)
  have r64 := s (28,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r65 := s (28,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r66 := e (29,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r64 r65 r2 r3 (by decide +kernel)
  have r67 := s (29,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r68 := e (30,9,-3) (29,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r66 r67 r65 r3 (by decide +kernel)
  have r69 := s (30,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r70 := e (31,9,-3) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r68 r69 r8 r3 (by decide +kernel)
  have r71 := s (30,7,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r72 := e (31,8,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r69 r71 r2 r3 (by decide +kernel)
  have r73 := e (32,9,-3) (59,16,-6) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r70 r72 r67 r69 (by decide +kernel)
  have r74 := s (31,7,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r75 := e (32,8,-3) (31,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r72 r74 r71 r3 (by decide +kernel)
  have r76 := s (-27,-8,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r77 := e (-26,-7,3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r58 r76 r2 r3 (by decide +kernel)
  have r78 := e (33,9,-3) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r73 r75 r77 r19 (by decide +kernel)
  have r79 := e (4,1,0) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r56 r14 r8 r3 (by decide +kernel)
  have r80 := s (3,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r81 := e (4,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r14 r80 r2 r3 (by decide +kernel)
  have r82 := e (5,1,0) (5,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r79 r81 r8 r14 (by decide +kernel)
  have r83 := s (4,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r84 := e (5,0,0) (4,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r81 r83 r80 r3 (by decide +kernel)
  have r85 := e (6,1,0) (3,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r82 r84 r3 r19 (by decide +kernel)
  have r86 := e (-1,0,1) (7,4,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r59 r63 r78 r85 (by decide +kernel)
  exact stop (0,0,1) r86 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)

set_option maxHeartbeats 6400000 in
private theorem top3 (K D T : ℤ)
    (_b0 : 0 < K) (_b1 : 5*K < 2*D) (_b2 : D+2 ≤ 3*K) (_b3 : 27*K+8*D = 3*T) (_b4 : 3*T < 30*K+7*D)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ K+D → F i = i)
    (step : ∀ i : ℤ, K+D < i → F (i-K) < i ∧ F (i-(K+D)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(K+D)))) : False := by
  obtain ⟨s,e,stop⟩ := machine K D T F init step
  have r0 := s (-13,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r1 := s (-13,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r3 := s (1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r4 := e (-12,0,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-12,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r6 := e (-11,0,1) (-12,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r4 r5 r1 r3 (by decide +kernel)
  have r7 := s (-11,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r8 := s (2,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r9 := e (-10,0,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r6 r7 r8 r3 (by decide +kernel)
  have r10 := s (-10,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r11 := e (-9,0,1) (-11,0,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r9 r10 r5 r3 (by decide +kernel)
  have r12 := s (-10,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r13 := e (-9,-1,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r10 r12 r2 r3 (by decide +kernel)
  have r14 := s (3,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r15 := e (-8,0,1) (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r11 r13 r14 r10 (by decide +kernel)
  have r16 := s (-9,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r17 := e (-8,-1,1) (-9,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r13 r16 r12 r3 (by decide +kernel)
  have r18 := s (0,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r19 := e (2,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r20 := e (-7,0,1) (2,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r15 r17 r18 r19 (by decide +kernel)
  have r21 := s (-8,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r22 := e (-7,-1,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r17 r21 r8 r3 (by decide +kernel)
  have r23 := e (-6,0,1) (-6,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r20 r22 r21 r13 (by decide +kernel)
  have r24 := s (-8,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r25 := e (-7,-2,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r21 r24 r2 r3 (by decide +kernel)
  have r26 := e (-6,-1,1) (-17,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r22 r25 r16 r21 (by decide +kernel)
  have r27 := s (9,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r28 := s (9,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r29 := e (10,4,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r27 r28 r2 r3 (by decide +kernel)
  have r30 := s (10,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r31 := e (11,4,-1) (10,4,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r29 r30 r28 r3 (by decide +kernel)
  have r32 := s (11,3,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r33 := e (12,4,-1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r31 r32 r8 r3 (by decide +kernel)
  have r34 := e (-5,0,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r23 r26 r3 r33 (by decide +kernel)
  have r35 := s (-7,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r36 := e (-6,-2,1) (-7,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r25 r35 r24 r3 (by decide +kernel)
  have r37 := s (11,2,-1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r38 := e (12,3,-1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r32 r37 r2 r3 (by decide +kernel)
  have r39 := e (-5,-1,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r26 r36 r38 r19 (by decide +kernel)
  have r40 := e (-4,0,1) (-16,-4,2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r34 r39 r21 r21 (by decide +kernel)
  have r41 := s (-6,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r42 := e (-5,-2,1) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r36 r41 r8 r3 (by decide +kernel)
  have r43 := e (-4,-1,1) (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r39 r42 r24 r25 (by decide +kernel)
  have r44 := e (13,4,-1) (21,6,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r33 r38 r30 r32 (by decide +kernel)
  have r45 := s (-2,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r46 := s (-2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r47 := e (-1,2,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r45 r46 r2 r3 (by decide +kernel)
  have r48 := s (-1,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r49 := e (0,2,0) (-1,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r47 r48 r46 r3 (by decide +kernel)
  have r50 := e (1,2,0) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r49 r18 r8 r3 (by decide +kernel)
  have r51 := e (2,2,0) (0,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r50 r3 r48 r3 (by decide +kernel)
  have r52 := e (3,2,0) (4,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r51 r19 r14 r3 (by decide +kernel)
  have r53 := e (-3,0,1) (25,7,-2) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r40 r43 r44 r52 (by decide +kernel)
  have r54 := s (-5,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r55 := e (-4,-2,1) (-6,-2,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r42 r54 r35 r3 (by decide +kernel)
  have r56 := e (3,1,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r19 r8 r2 r3 (by decide +kernel)
  have r57 := e (-3,-1,1) (4,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r43 r55 r56 r56 (by decide +kernel)
  have r58 := s (-27,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r59 := e (-2,0,1) (-34,-9,4) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r53 r57 r58 r36 (by decide +kernel)
  have r60 := s (-5,-4,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r61 := e (-4,-3,1) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r54 r60 r2 r3 (by decide +kernel)
  have r62 := e (-3,-2,1) (-2,-3,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r55 r61 r14 r54 (by decide +kernel)
  have r63 := e (-2,-1,1) (-7,-1,1) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r57 r62 r41 r49 (by decide +kernel)
  have r64 := s (28,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r65 := s (28,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r66 := e (29,9,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r64 r65 r2 r3 (by decide +kernel)
  have r67 := s (29,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r68 := e (30,9,-3) (29,9,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r66 r67 r65 r3 (by decide +kernel)
  have r69 := s (30,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r70 := e (31,9,-3) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r68 r69 r8 r3 (by decide +kernel)
  have r71 := s (30,7,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r72 := e (31,8,-3) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r69 r71 r2 r3 (by decide +kernel)
  have r73 := e (32,9,-3) (59,16,-6) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r70 r72 r67 r69 (by decide +kernel)
  have r74 := s (31,7,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r75 := e (32,8,-3) (31,8,-3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r72 r74 r71 r3 (by decide +kernel)
  have r76 := s (-26,-7,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r77 := e (33,9,-3) (-24,-6,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r73 r75 r76 r19 (by decide +kernel)
  have r78 := e (4,1,0) (3,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r56 r14 r8 r3 (by decide +kernel)
  have r79 := s (3,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r80 := e (4,0,0) (2,1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r14 r79 r2 r3 (by decide +kernel)
  have r81 := e (5,1,0) (5,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r78 r80 r8 r14 (by decide +kernel)
  have r82 := s (4,-1,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)
  have r83 := e (5,0,0) (4,0,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r80 r82 r79 r3 (by decide +kernel)
  have r84 := e (6,1,0) (3,2,0) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r81 r83 r3 r19 (by decide +kernel)
  have r85 := e (-1,0,1) (-21,-4,3) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega) r59 r63 r77 r84 (by decide +kernel)
  exact stop (0,0,1) r85 (by decide +kernel) (by clear * - _b0 _b1 _b2 _b3 _b4; dsimp only; omega)

-- Just below 4k, the ceiling in the witness encounters two possible trajectories.
private theorem upperLeft (n k : ℕ) (hk : 1 ≤ k) (lo : 7*k < 2*n) (hi : n+2 ≤ 4*k) :
    ¬ Immortal n k := by
  let d := n-k
  rw [show n = k+d by omega]
  intro h
  obtain ⟨F, init, step⟩ := extendTrajectory (show k ≤ k+d by omega) h
  push_cast at init step
  let T : ℤ := (27*(k:ℤ)+8*d+2)/3
  have ht : 27*(k:ℤ)+8*d ≤ 3*T := by omega
  have hu : 3*T < 30*(k:ℤ)+7*d := by
    by_cases eq : (d : ℤ) = 3*k - 2
    · unfold T
      rw [eq]
      omega
    · omega
  rcases ht.eq_or_lt with he | hl
  · exact top3 k d T (by omega) (by omega) (by omega) he hu F init step
  · exact top2 k d T (by omega) (by omega) (by omega) hl hu F init step

end Lifetime

-- Reduction oeis-a240821.R3.H2.R1 of step oeis-a240821.R3.H2
-- Credit: @LRC07

namespace OMA.R_oeis_a240821_R3_H2_R1
open OMA.S_oeis_a240821

/-- Survival on the line through the classical Hofstadter Q problem. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → Immortal (2*k) k

/-- The remaining high region, starting at the exceptional neighbour 4k-1. -/
def H2 : Prop := ∀ n k : ℕ, 1 ≤ k → 7*k < 2*n → 4*k ≤ n+1 → (Immortal n k ↔ n = 4*k)

theorem main : H1 → H2 → OMA.R_oeis_a240821_R3.H2 := by
  intro line high n k hk hkn cases
  rcases cases with lo | hi | rfl
  · constructor
    · intro h
      exact (Lifetime.lowerBand n k hk hkn lo h).elim
    · intro h
      omega
  · by_cases tail : 4*k ≤ n+1
    · rw [high n k hk hi tail]
      omega
    · constructor
      · intro h
        exact (Lifetime.upperLeft n k hk hi (by omega) h).elim
      · intro h
        omega
  · exact ⟨fun _ => Or.inl rfl, fun _ => line k hk⟩

end OMA.R_oeis_a240821_R3_H2_R1
