import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Input elimination compiler: each (R+1)-register op is simulated by a short block on
-- R+6 registers (spares: cap c, width w, two temps, zero) with input moved to memory front,
-- F memory shifted by w, explicit capping min v c, and guarded writes.

open Filter
open List (replicate)

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1
abbrev M := ℕ → ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)
def p0 : M := fun _ f _ r m => some (f,r,m)
def pA (n o d a b : ℕ) : M := fun c f i r m =>
      match f with
      | 0 => none
      | k+1 =>
        let x := r.getD (a%n) 0; let y := r.getD (b%n) 0; let w v := some (k, r.set (d%n) (min v c), m)
        match o with
        | 0 => w a | 1 => w (x+y) | 2 => w (x-y) | 3 => w (x*y) | 4 => w (x/y)
        | 5 => w (x%y) | 6 => w (if x≤y then 1 else 0) | 7 => w (if m.getD x false then 1 else 0)
        | 8 => some (k, r, m.set (r.getD (d%n) 0) (x≠0)) | _ => w (if i.getD x false then 1 else 0)
def pS (g1 g2 : M) : M := fun c f i r m => (g1 c f i r m).bind fun (k,r1,m1) => g2 c k i r1 m1
def pI (n q : ℕ) (g1 g2 : M) : M := fun c f i r m =>
      match f with
      | 0 => none
      | k+1 =>
        if r.getD (q%n) 0 = 0 then g1 c k i r m else match g2 c k i r m with | some (k'+1,r2,m2) => some (k',r2,m2) | _ => none
def stepW (n q : ℕ) (gb : M) (c : ℕ) (i : List Bool) (st : Option (Bool × ℕ × List ℕ × List Bool)) (_ : ℕ) : Option (Bool × ℕ × List ℕ × List Bool) :=
  match st with
        | some (false,k+1,r,m) => if r.getD (q%n) 0 = 0 then some (true,k,r,m)
          else match gb c k i r m with | some (k'+1,r',m') => some (false,k',r',m') | _ => none
        | _ => st
def pW (n q : ℕ) (gb : M) : M := fun c f i r m =>
      ((List.range (f+1)).foldl (stepW n q gb c i) (some (false,f,r,m))).bind fun (dn,k,r,m) => if dn then some (k,r,m) else none
def InP (n mo : ℕ) (F : M) : Prop := ∀ P : M → Prop, P p0 → (∀ o d a b, o < mo → P (pA n o d a b)) →
      (∀ g1 g2, P g1 → P g2 → P (pS g1 g2)) → (∀ q g1 g2, P g1 → P g2 → P (pI n q g1 g2)) →
      (∀ q gb, P gb → P (pW n q gb)) → P F
def Claim : Prop := ∀ K R : ℕ, ∀ F : M, InP (R+1) 10 F → ∃ K' R' : ℕ, ∃ G : M, InP (R'+1) 9 G ∧
    ∀ᶠ w : ℕ in atTop, ∀ i : List Bool, i.length = w → ∀ rem r' m',
      F (w^K+w) (w^K+w) i (w :: replicate R 0) (replicate (w^K+w) false) = some (rem,r',m') →
      ∃ rem2 r2 m2, G (w^K'+w) (w^K'+w) [] (w :: replicate R' 0) (i ++ replicate (w^K'+w) false) = some (rem2,r2,m2) ∧
        decide (r2.getD 0 0 ≠ 0) = decide (r'.getD 0 0 ≠ 0)

def Inv (n w c c' : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool) : Prop :=
  r.length = n ∧ rG.length = n + 5 ∧ (∀ j < n, rG.getD j 0 = r.getD j 0) ∧ (∀ j, r.getD j 0 ≤ c) ∧
  rG.getD n 0 = c ∧ rG.getD (n+1) 0 = w ∧ rG.getD (n+4) 0 = 0 ∧ m.length = c ∧
  mG = i ++ m ++ replicate (c' - c) false

def Sim (n : ℕ) (F G : M) : Prop := ∀ w i c c' k r m kG rG mG k' r' m',
  i.length = w → w + c + 1 ≤ c' → Inv n w c c' i r m rG mG → 8 * k ≤ kG →
  F c k i r m = some (k', r', m') →
  ∃ kG' rG' mG', G c' kG [] rG mG = some (kG', rG', mG') ∧ Inv n w c c' i r' m' rG' mG' ∧ 8 * k' ≤ kG'

theorem sim_p0 (n : ℕ) : Sim n p0 p0 := by
  intro w i c c' k r m kG rG mG k' r' m' _ _ hI hk hF
  simp only [p0, Option.some.injEq, Prod.mk.injEq] at hF
  obtain ⟨rfl, rfl, rfl⟩ := hF
  exact ⟨kG, rG, mG, rfl, hI, hk⟩

theorem sim_pS (n : ℕ) (F1 F2 G1 G2 : M) (h1 : Sim n F1 G1) (h2 : Sim n F2 G2) :
    Sim n (pS F1 F2) (pS G1 G2) := by
  intro w i c c' k r m kG rG mG k' r' m' hi hc hI hk hF
  simp only [pS, Option.bind_eq_some_iff] at hF
  obtain ⟨⟨k1, r1, m1⟩, hF1, hF2⟩ := hF
  obtain ⟨kG1, rG1, mG1, hG1, hI1, hk1⟩ := h1 w i c c' k r m kG rG mG k1 r1 m1 hi hc hI hk hF1
  obtain ⟨kG2, rG2, mG2, hG2, hI2, hk2⟩ := h2 w i c c' k1 r1 m1 kG1 rG1 mG1 k' r' m' hi hc hI1 hk1 hF2
  refine ⟨kG2, rG2, mG2, ?_, hI2, hk2⟩
  simp only [pS, hG1, Option.bind_some]
  exact hG2

theorem test_eq (n q : ℕ) (w c c' : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n w c c' i r m rG mG) (hn : 0 < n) :
    rG.getD (q % n % (n + 5)) 0 = r.getD (q % n) 0 := by
  have h1 : q % n < n := Nat.mod_lt _ hn
  rw [Nat.mod_eq_of_lt (by omega : q % n < n + 5)]
  exact hI.2.2.1 _ h1

theorem sim_pI (n q : ℕ) (hn : 0 < n) (F1 F2 G1 G2 : M) (h1 : Sim n F1 G1) (h2 : Sim n F2 G2) :
    Sim n (pI n q F1 F2) (pI (n+5) (q % n) G1 G2) := by
  intro w i c c' k r m kG rG mG k' r' m' hi hc hI hk hF
  cases k with
  | zero => simp [pI] at hF
  | succ k0 =>
    obtain ⟨j, rfl⟩ : ∃ j, kG = j + 1 := ⟨kG - 1, by omega⟩
    have ht := test_eq n q w c c' i r m rG mG hI hn
    by_cases h0 : r.getD (q % n) 0 = 0
    · simp only [pI, h0, if_true] at hF
      obtain ⟨kG', rG', mG', hG, hI', hk'⟩ := h1 w i c c' k0 r m j rG mG k' r' m' hi hc hI (by omega) hF
      exact ⟨kG', rG', mG', by simp only [pI, ht, h0, if_true]; exact hG, hI', hk'⟩
    · simp only [pI, h0, if_false] at hF
      rcases hF2 : F2 c k0 i r m with _ | ⟨k2, r2, m2⟩
      · rw [hF2] at hF; simp at hF
      · rw [hF2] at hF
        cases k2 with
        | zero => simp at hF
        | succ k3 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hF
          obtain ⟨rfl, rfl, rfl⟩ := hF
          obtain ⟨kG2, rG2, mG2, hG, hI', hk'⟩ := h2 w i c c' k0 r m j rG mG (k3+1) _ _ hi hc hI (by omega) hF2
          obtain ⟨kG3, rfl⟩ : ∃ t, kG2 = t + 1 := ⟨kG2 - 1, by omega⟩
          refine ⟨kG3, rG2, mG2, ?_, hI', by omega⟩
          simp only [pI, ht, h0, if_false, hG]

def RelSt (n w c c' : ℕ) (i : List Bool) (s sG : Option (Bool × ℕ × List ℕ × List Bool)) : Prop :=
  ∀ dn k r m, s = some (dn, k, r, m) → (dn = false ∧ k = 0) ∨
    ∃ kG rG mG, sG = some (dn, kG, rG, mG) ∧ Inv n w c c' i r m rG mG ∧ 8 * k ≤ kG

theorem step_rel (n q : ℕ) (hn : 0 < n) (FB GB : M) (hB : Sim n FB GB) (w c c' : ℕ) (i : List Bool)
    (hi : i.length = w) (hc : w + c + 1 ≤ c') (s sG : Option (Bool × ℕ × List ℕ × List Bool)) (t : ℕ)
    (h : RelSt n w c c' i s sG) :
    RelSt n w c c' i (stepW n q FB c i s t) (stepW (n+5) (q % n) GB c' [] sG t) := by
  intro dn k r m hs
  rcases s with _ | ⟨dn0, k0, r0, m0⟩
  · simp [stepW] at hs
  rcases h dn0 k0 r0 m0 rfl with ⟨rfl, rfl⟩ | ⟨kG, rG, mG, rfl, hI, hk⟩
  · simp only [stepW, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, -, -⟩ := hs
    exact Or.inl ⟨rfl, rfl⟩
  cases dn0 with
  | true =>
    simp only [stepW, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    exact Or.inr ⟨kG, rG, mG, by simp [stepW], hI, hk⟩
  | false =>
    cases k0 with
    | zero =>
      simp only [stepW, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, -, -⟩ := hs
      exact Or.inl ⟨rfl, rfl⟩
    | succ k1 =>
      obtain ⟨j, rfl⟩ : ∃ j, kG = j + 1 := ⟨kG - 1, by omega⟩
      have ht := test_eq n q w c c' i r0 m0 rG mG hI hn
      by_cases h0 : r0.getD (q % n) 0 = 0
      · simp only [stepW, h0, if_true, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
        exact Or.inr ⟨j, rG, mG, by simp only [stepW]; rw [ht, if_pos h0], hI, by omega⟩
      · simp only [stepW, h0, if_false] at hs
        rcases hFB : FB c k1 i r0 m0 with _ | ⟨k2, r2, m2⟩
        · rw [hFB] at hs; simp at hs
        · rw [hFB] at hs
          cases k2 with
          | zero => simp at hs
          | succ k3 =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
            obtain ⟨kG2, rG2, mG2, hG, hI', hk'⟩ := hB w i c c' k1 r0 m0 j rG mG (k3+1) r2 m2 hi hc hI (by omega) hFB
            obtain ⟨kG3, rfl⟩ : ∃ t, kG2 = t + 1 := ⟨kG2 - 1, by omega⟩
            exact Or.inr ⟨kG3, rG2, mG2, by simp only [stepW]; rw [ht, if_neg h0, hG], hI', by omega⟩

theorem fold_rel (n q : ℕ) (hn : 0 < n) (FB GB : M) (hB : Sim n FB GB) (w c c' : ℕ) (i : List Bool)
    (hi : i.length = w) (hc : w + c + 1 ≤ c') (l : List ℕ) :
    ∀ s sG, RelSt n w c c' i s sG →
    RelSt n w c c' i (l.foldl (stepW n q FB c i) s) (l.foldl (stepW (n+5) (q % n) GB c' []) sG) := by
  induction l with
  | nil => intro s sG h; exact h
  | cons t l ih => intro s sG h; exact ih _ _ (step_rel n q hn FB GB hB w c c' i hi hc s sG t h)

theorem fold_done (n q : ℕ) (GB : M) (c : ℕ) (i : List Bool) (l : List ℕ) (x : ℕ × List ℕ × List Bool) :
    l.foldl (stepW n q GB c i) (some (true, x)) = some (true, x) := by
  induction l with
  | nil => rfl
  | cons t l ih => simpa [stepW] using ih

theorem sim_pW (n q : ℕ) (hn : 0 < n) (FB GB : M) (hB : Sim n FB GB) :
    Sim n (pW n q FB) (pW (n+5) (q % n) GB) := by
  intro w i c c' k r m kG rG mG k' r' m' hi hc hI hk hF
  simp only [pW] at hF
  have hrel := fold_rel n q hn FB GB hB w c c' i hi hc (List.range (k+1)) (some (false, k, r, m))
    (some (false, kG, rG, mG)) (by
      intro dn k1 r1 m1 hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      exact Or.inr ⟨kG, rG, mG, rfl, hI, hk⟩)
  rcases hsF : (List.range (k+1)).foldl (stepW n q FB c i) (some (false, k, r, m)) with _ | ⟨dn, k2, r2, m2⟩
  · rw [hsF] at hF; simp at hF
  rw [hsF] at hF
  cases dn with
  | false => simp at hF
  | true =>
    simp only [Option.bind_some, if_true, Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl, rfl⟩ := hF
    rcases hrel true k2 r2 m2 hsF with ⟨h, -⟩ | ⟨kG2, rG2, mG2, hsG, hI2, hk2⟩
    · exact absurd h (by decide)
    refine ⟨kG2, rG2, mG2, ?_, hI2, hk2⟩
    have hkk : kG + 1 = (k + 1) + (kG - k) := by omega
    simp only [pW]
    rw [hkk, List.range_add, List.foldl_append, hsG, fold_done]
    simp

theorem gs (l : List ℕ) (i j v : ℕ) :
    (l.set i v).getD j 0 = if i = j ∧ i < l.length then v else l.getD j 0 := by
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < l.length
    · simp [h2]
    · rw [List.set_eq_of_length_le (by omega)]; simp [h2]
  · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_set]

def val (o a x y : ℕ) (m i : List Bool) : ℕ := match o with
  | 0 => a | 1 => x+y | 2 => x-y | 3 => x*y | 4 => x/y | 5 => x%y | 6 => if x≤y then 1 else 0
  | 7 => if m.getD x false then 1 else 0 | _ => if i.getD x false then 1 else 0

theorem evA (n o d a b c k : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (ho : o ≠ 8) :
    pA n o d a b c (k+1) i r m =
      some (k, r.set (d % n) (min (val o a (r.getD (a % n) 0) (r.getD (b % n) 0) m i) c), m) := by
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | o <;> first | rfl | exact absurd rfl ho

theorem ev8 (n d a b c k : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) :
    pA n 8 d a b c (k+1) i r m = some (k, r, m.set (r.getD (d % n) 0) (r.getD (a % n) 0 ≠ 0)) := rfl

def cap (n dd : ℕ) : M := pS (pA (n+5) 6 (n+2) dd n) (pI (n+5) (n+2) (pA (n+5) 1 dd n (n+4)) p0)

theorem cap_ok (n w c c' : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n w c c' i r m rG mG) (hc : w + c + 1 ≤ c') (dd : ℕ) (hdd : dd < n) (v j : ℕ) :
    ∃ rG', cap n dd c' (j+3) [] (rG.set dd (min v c')) mG = some (j, rG', mG) ∧
      Inv n w c c' i (r.set dd (min v c)) m rG' mG := by
  obtain ⟨hrl, hgl, hag, hle, hC, hW, hZ, hml, hmG⟩ := hI
  have m1 : dd % (n+5) = dd := Nat.mod_eq_of_lt (by omega)
  have m2 : n % (n+5) = n := Nat.mod_eq_of_lt (by omega)
  have m3 : (n+2) % (n+5) = n+2 := Nat.mod_eq_of_lt (by omega)
  have m4 : (n+4) % (n+5) = n+4 := Nat.mod_eq_of_lt (by omega)
  by_cases hv : min v c' ≤ c
  · have hu : min v c = min v c' := by omega
    refine ⟨(rG.set dd (min v c')).set (n+2) (min 1 c'), ?_, ?_⟩
    · simp only [cap, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, pI, m1, m2, m3, val]
      simp only [gs, List.length_set, hgl, hC]
      have h1 : (min 1 c') = 1 := by omega
      simp [-List.getD_eq_getElem?_getD, hv, h1, p0, hdd, show dd < n + 5 by omega, show dd ≠ n by omega]
    · refine ⟨by simp [-List.getD_eq_getElem?_getD, hrl], by simp [-List.getD_eq_getElem?_getD, hgl], ?_, ?_, ?_, ?_, ?_, hml, hmG⟩
      · intro j hj; rw [gs, gs, gs]; simp only [List.length_set, hgl, hrl, hu]
        by_cases h : dd = j
        · simp [-List.getD_eq_getElem?_getD, h, show j < n + 5 by omega, hj, show n + 2 ≠ j by omega]
        · simp [-List.getD_eq_getElem?_getD, h, show n + 2 ≠ j by omega, hag j hj]
      · intro j; rw [gs]; split_ifs
        · omega
        · exact hle j
      · rw [gs, gs]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n by omega, show dd ≠ n by omega, hC]
      · rw [gs, gs]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n + 1 by omega, show dd ≠ n + 1 by omega, hW]
      · rw [gs, gs]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n + 4 by omega, show dd ≠ n + 4 by omega, hZ]
  · have hu : min v c = c := by omega
    refine ⟨((rG.set dd (min v c')).set (n+2) (min 0 c')).set dd (min (c + 0) c'), ?_, ?_⟩
    · simp only [cap, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, pI, m1, m2, m3, m4, val]
      simp only [gs, List.length_set, hgl, hC]
      simp [-List.getD_eq_getElem?_getD, hv, p0, hdd, show dd < n + 5 by omega, show dd ≠ n by omega, evA _ _ _ _ _ _ _ _ _ _ (by decide : (1:ℕ) ≠ 8), val, m1, m2, m4, gs, hC, hZ, show dd ≠ n + 4 by omega, show n + 2 ≠ n by omega, show n + 2 ≠ n + 4 by omega]
    · refine ⟨by simp [-List.getD_eq_getElem?_getD, hrl], by simp [-List.getD_eq_getElem?_getD, hgl], ?_, ?_, ?_, ?_, ?_, hml, hmG⟩
      · intro j hj; simp only [gs, List.length_set, hgl, hrl, hu]
        by_cases h : dd = j
        · simp [-List.getD_eq_getElem?_getD, h, show j < n + 5 by omega, hj]; omega
        · simp [-List.getD_eq_getElem?_getD, h, show n + 2 ≠ j by omega, hag j hj]
      · intro j; rw [gs]; split_ifs
        · omega
        · exact hle j
      · simp only [gs, List.length_set, hgl]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n by omega, show dd ≠ n by omega, hC]
      · simp only [gs, List.length_set, hgl]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n + 1 by omega, show dd ≠ n + 1 by omega, hW]
      · simp only [gs, List.length_set, hgl]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n + 4 by omega, show dd ≠ n + 4 by omega, hZ]

theorem inv_spare (n w c c' : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n w c c' i r m rG mG) (t s : ℕ) (ht : t = n + 2 ∨ t = n + 3) :
    Inv n w c c' i r m (rG.set t s) mG := by
  obtain ⟨hrl, hgl, hag, hle, hC, hW, hZ, hml, hmG⟩ := hI
  refine ⟨hrl, by simp [hgl], ?_, hle, ?_, ?_, ?_, hml, hmG⟩
  · intro j hj; rw [gs]; rw [if_neg (by omega)]; exact hag j hj
  · rw [gs, if_neg (by omega)]; exact hC
  · rw [gs, if_neg (by omega)]; exact hW
  · rw [gs, if_neg (by omega)]; exact hZ

theorem sim_of_pre (n o d a b : ℕ) (hn : 0 < n) (ho : o ≠ 8) (pre : M) (s : ℕ) (hs : s ≤ 5)
    (hpre : ∀ w i c c' r m rG mG J, i.length = w → w + c + 1 ≤ c' → Inv n w c c' i r m rG mG →
      ∃ rG1 J', J ≤ J' ∧ Inv n w c c' i r m rG1 mG ∧
        pre c' (J + s) [] rG mG = some (J', rG1.set (d % n) (min (val o a (r.getD (a % n) 0) (r.getD (b % n) 0) m i) c'), mG)) :
    Sim n (pA n o d a b) (pS pre (cap n (d % n))) := by
  intro w i c c' k r m kG rG mG k' r' m' hi hc hI hk hF
  cases k with
  | zero => simp [pA] at hF
  | succ k0 =>
    rw [evA _ _ _ _ _ _ _ _ _ _ ho] at hF
    simp only [Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl, rfl⟩ := hF
    obtain ⟨J, rfl⟩ : ∃ J, kG = J + s := ⟨kG - s, by omega⟩
    obtain ⟨rG1, J', hJ, hI1, hp⟩ := hpre w i c c' r m rG mG J hi hc hI
    obtain ⟨J'', rfl⟩ : ∃ t, J' = t + 3 := ⟨J' - 3, by omega⟩
    obtain ⟨rG', hcap, hI'⟩ := cap_ok n w c c' i r m rG1 mG hI1 hc (d % n) (Nat.mod_lt _ hn)
      (val o a (r.getD (a % n) 0) (r.getD (b % n) 0) m i) J''
    refine ⟨J'', rG', mG, ?_, hI', by omega⟩
    simp only [pS, hp, Option.bind_some]
    exact hcap

theorem sim_arith (n o d a b : ℕ) (hn : 0 < n) (ho : o ≤ 6) :
    Sim n (pA n o d a b) (pS (pA (n+5) o (d % n) (if o = 0 then a else a % n) (b % n)) (cap n (d % n))) := by
  apply sim_of_pre n o d a b hn (by omega) _ 1 (by omega)
  intro w i c c' r m rG mG J hi hc hI
  refine ⟨rG, J, le_rfl, hI, ?_⟩
  rw [evA _ _ _ _ _ _ _ _ _ _ (by omega)]
  have hd : d % n % (n + 5) = d % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt d hn; omega)
  have hb : b % n % (n + 5) = b % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt b hn; omega)
  have ha : a % n % (n + 5) = a % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt a hn; omega)
  have hxa := hI.2.2.1 (a % n) (Nat.mod_lt _ hn)
  have hxb := hI.2.2.1 (b % n) (Nat.mod_lt _ hn)
  rw [hd]
  rcases o with _ | _ | _ | _ | _ | _ | _ | o
  all_goals first | omega | simp only [val, if_true, if_false, ha, hb, hxa, hxb, show ¬ (1:ℕ) = 0 by decide, show ¬ (2:ℕ) = 0 by decide, show ¬ (3:ℕ) = 0 by decide, show ¬ (4:ℕ) = 0 by decide, show ¬ (5:ℕ) = 0 by decide, show ¬ (6:ℕ) = 0 by decide]

theorem mem_read (i m : List Bool) (z : ℕ) (x : ℕ) :
    (i ++ m ++ replicate z false).getD (i.length + x) false = m.getD x false := by
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  by_cases h : x < m.length
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    rw [List.getElem?_eq_none (by omega)]
    split_ifs <;> rfl

theorem sim_op7 (n d a b : ℕ) (hn : 0 < n) :
    Sim n (pA n 7 d a b) (pS (pS (pA (n+5) 1 (n+3) (n+1) (a % n)) (pA (n+5) 7 (d % n) (n+3) 0)) (cap n (d % n))) := by
  apply sim_of_pre n 7 d a b hn (by decide) _ 2 (by omega)
  intro w i c c' r m rG mG J hi hc hI
  have hd : d % n % (n + 5) = d % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt d hn; omega)
  have ha : a % n % (n + 5) = a % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt a hn; omega)
  have h3 : (n + 3) % (n + 5) = n + 3 := Nat.mod_eq_of_lt (by omega)
  have h1 : (n + 1) % (n + 5) = n + 1 := Nat.mod_eq_of_lt (by omega)
  have hxa := hI.2.2.1 (a % n) (Nat.mod_lt _ hn)
  have hle := hI.2.2.2.1 (a % n)
  have hW := hI.2.2.2.2.2.1
  have hgl := hI.2.1
  have hmG := hI.2.2.2.2.2.2.2.2
  have hcap : min (w + r.getD (a % n) 0) c' = w + r.getD (a % n) 0 := by omega
  refine ⟨rG.set (n+3) (w + r.getD (a % n) 0), J, le_rfl, inv_spare n w c c' i r m rG mG hI _ _ (Or.inr rfl), ?_⟩
  show (pS (pA (n+5) 1 (n+3) (n+1) (a % n)) (pA (n+5) 7 (d % n) (n+3) 0)) c' (J + 1 + 1) [] rG mG = _
  simp only [pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (1:ℕ) ≠ 8), evA _ _ _ _ _ _ _ _ _ _ (by decide : (7:ℕ) ≠ 8),
    Option.bind_some, val, h3, h1, ha, hd, hW, hxa, hcap]
  simp only [gs, hgl, show n + 3 < n + 5 by omega, and_self, if_true, hmG]
  rw [← hi, mem_read]

theorem sim_op9 (n d a b : ℕ) (hn : 0 < n) :
    Sim n (pA n 9 d a b) (pS (pS (pA (n+5) 6 (n+3) (n+1) (a % n)) (pI (n+5) (n+3) (pA (n+5) 7 (d % n) (a % n) 0) (pA (n+5) 0 (d % n) 0 0))) (cap n (d % n))) := by
  apply sim_of_pre n 9 d a b hn (by decide) _ 4 (by omega)
  intro w i c c' r m rG mG J hi hc hI
  have hd : d % n % (n + 5) = d % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt d hn; omega)
  have ha : a % n % (n + 5) = a % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt a hn; omega)
  have h3 : (n + 3) % (n + 5) = n + 3 := Nat.mod_eq_of_lt (by omega)
  have h1 : (n + 1) % (n + 5) = n + 1 := Nat.mod_eq_of_lt (by omega)
  have hxa := hI.2.2.1 (a % n) (Nat.mod_lt _ hn)
  have hW := hI.2.2.2.2.2.1
  have hgl := hI.2.1
  have hmG := hI.2.2.2.2.2.2.2.2
  have hda : ¬ (n + 3 = a % n) := by have := Nat.mod_lt a hn; omega
  by_cases hx : w ≤ r.getD (a % n) 0
  · refine ⟨rG.set (n+3) (min 1 c'), J, le_rfl, inv_spare n w c c' i r m rG mG hI _ _ (Or.inr rfl), ?_⟩
    show (pS (pA (n+5) 6 (n+3) (n+1) (a % n)) (pI (n+5) (n+3) (pA (n+5) 7 (d % n) (a % n) 0) (pA (n+5) 0 (d % n) 0 0))) c' (J + 1 + 1 + 1 + 1) [] rG mG = _
    simp only [pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, val, h3, h1, ha, hW, hxa, if_pos hx, pI]
    simp only [gs, hgl, show n + 3 < n + 5 by omega, and_self, if_true, show min 1 c' = 1 by omega, one_ne_zero, if_false]
    simp only [evA _ _ _ _ _ _ _ _ _ _ (by decide : (0:ℕ) ≠ 8), val, hd]
    have : i.getD (r.getD (a % n) 0) false = false := by
      exact List.getD_eq_default _ _ (by omega)
    rw [this]; rfl
  · refine ⟨rG.set (n+3) (min 0 c'), J + 1, by omega, inv_spare n w c c' i r m rG mG hI _ _ (Or.inr rfl), ?_⟩
    show (pS (pA (n+5) 6 (n+3) (n+1) (a % n)) (pI (n+5) (n+3) (pA (n+5) 7 (d % n) (a % n) 0) (pA (n+5) 0 (d % n) 0 0))) c' (J + 1 + 1 + 1 + 1) [] rG mG = _
    simp only [pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, val, h3, h1, ha, hW, hxa, if_neg hx, pI]
    simp only [gs, hgl, show n + 3 < n + 5 by omega, and_self, if_true, show min 0 c' = 0 by omega]
    simp only [evA _ _ _ _ _ _ _ _ _ _ (by decide : (7:ℕ) ≠ 8), val, hd, ha]
    simp only [gs, hda, false_and, if_false, hxa, hmG]
    have : (i ++ m ++ replicate (c' - c) false).getD (r.getD (a % n) 0) false = i.getD (r.getD (a % n) 0) false := by
      rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
    rw [this]

theorem mem_write (i m : List Bool) (z : ℕ) (y : ℕ) (b : Bool) (hy : y < m.length) :
    (i ++ m ++ replicate z false).set (i.length + y) b = i ++ m.set y b ++ replicate z false := by
  rw [List.append_assoc, List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.set_append_left _ _ hy, List.append_assoc]

def blk8 (n d a : ℕ) : M := pS (pA (n+5) 6 (n+3) n (d % n))
  (pI (n+5) (n+3) (pS (pA (n+5) 1 (n+2) (n+1) (d % n)) (pA (n+5) 8 (n+2) (a % n) 0)) p0)

theorem sim_op8 (n d a b : ℕ) (hn : 0 < n) : Sim n (pA n 8 d a b) (blk8 n d a) := by
  intro w i c c' k r m kG rG mG k' r' m' hi hc hI hk hF
  cases k with
  | zero => simp [pA] at hF
  | succ k0 =>
    rw [ev8] at hF
    simp only [Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl, rfl⟩ := hF
    obtain ⟨J, rfl⟩ : ∃ J, kG = J + 1 + 1 + 1 + 1 := ⟨kG - 4, by omega⟩
    have hd : d % n % (n + 5) = d % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt d hn; omega)
    have ha : a % n % (n + 5) = a % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt a hn; omega)
    have h3 : (n + 3) % (n + 5) = n + 3 := Nat.mod_eq_of_lt (by omega)
    have h2 : (n + 2) % (n + 5) = n + 2 := Nat.mod_eq_of_lt (by omega)
    have h1 : (n + 1) % (n + 5) = n + 1 := Nat.mod_eq_of_lt (by omega)
    have h0 : n % (n + 5) = n := Nat.mod_eq_of_lt (by omega)
    have hxd := hI.2.2.1 (d % n) (Nat.mod_lt _ hn)
    have hxa := hI.2.2.1 (a % n) (Nat.mod_lt _ hn)
    have hle := hI.2.2.2.1 (d % n)
    obtain ⟨hrl, hgl, hag, hle', hC, hW, hZ, hml, hmG⟩ := hI
    have hdn : ¬ (n + 3 = d % n) := by have := Nat.mod_lt d hn; omega
    have hdn2 : ¬ (n + 2 = d % n) := by have := Nat.mod_lt d hn; omega
    have han2 : ¬ (n + 2 = a % n) := by have := Nat.mod_lt a hn; omega
    have han3 : ¬ (n + 3 = a % n) := by have := Nat.mod_lt a hn; omega
    by_cases hy : c ≤ r.getD (d % n) 0
    · have hyc : r.getD (d % n) 0 = c := by omega
      refine ⟨J + 1, rG.set (n+3) (min 1 c'), mG, ?_, ?_, by omega⟩
      · simp only [blk8, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, val, h3, h0, hd, hC, hxd, if_pos hy, pI]
        simp only [gs, hgl, show n + 3 < n + 5 by omega, and_self, if_true, show min 1 c' = 1 by omega, one_ne_zero, if_false, p0]
      · have hm : m.set (r.getD (d % n) 0) (decide (r.getD (a % n) 0 ≠ 0)) = m :=
          List.set_eq_of_length_le (by omega)
        rw [hm]
        exact inv_spare n w c c' i r m rG mG ⟨hrl, hgl, hag, hle', hC, hW, hZ, hml, hmG⟩ _ _ (Or.inr rfl)
    · refine ⟨J, (rG.set (n+3) (min 0 c')).set (n+2) (min (w + r.getD (d % n) 0) c'),
        mG.set (w + r.getD (d % n) 0) (decide (r.getD (a % n) 0 ≠ 0)), ?_, ?_, by omega⟩
      · simp only [blk8, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, val, h3, h0, hd, hC, hxd, if_neg hy, pI]
        simp only [gs, hgl, show n + 3 < n + 5 by omega, and_self, if_true, show min 0 c' = 0 by omega]
        simp only [evA _ _ _ _ _ _ _ _ _ _ (by decide : (1:ℕ) ≠ 8), val, h1, h2, hd, ev8, ha, Option.bind_some]
        simp only [gs, List.length_set, hgl, show n + 2 < n + 5 by omega, and_self, if_true, show ¬ (n + 3 = n + 1) by omega, false_and, if_false, hW, hdn, hdn2, han2, han3, hxd, hxa]
        rw [show min (w + r.getD (d % n) 0) c' = w + r.getD (d % n) 0 by omega]
      · have hI0 : Inv n w c c' i r m ((rG.set (n+3) (min 0 c')).set (n+2) (min (w + r.getD (d % n) 0) c')) mG :=
          inv_spare n w c c' i r m _ mG (inv_spare n w c c' i r m rG mG ⟨hrl, hgl, hag, hle', hC, hW, hZ, hml, hmG⟩ _ _ (Or.inr rfl)) _ _ (Or.inl rfl)
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -⟩ := hI0
        refine ⟨a1, a2, a3, a4, a5, a6, a7, by simp [hml], ?_⟩
        rw [hmG, ← hi, mem_write _ _ _ _ _ (by omega)]

def blk (n o d a b : ℕ) : M :=
  if o ≤ 6 then pS (pA (n+5) o (d % n) (if o = 0 then a else a % n) (b % n)) (cap n (d % n))
  else if o = 7 then pS (pS (pA (n+5) 1 (n+3) (n+1) (a % n)) (pA (n+5) 7 (d % n) (n+3) 0)) (cap n (d % n))
  else if o = 8 then blk8 n d a
  else pS (pS (pA (n+5) 6 (n+3) (n+1) (a % n)) (pI (n+5) (n+3) (pA (n+5) 7 (d % n) (a % n) 0) (pA (n+5) 0 (d % n) 0 0))) (cap n (d % n))

theorem sim_blk (n o d a b : ℕ) (hn : 0 < n) (ho : o < 10) : Sim n (pA n o d a b) (blk n o d a b) := by
  unfold blk
  by_cases h6 : o ≤ 6
  · rw [if_pos h6]; exact sim_arith n o d a b hn h6
  rw [if_neg h6]
  by_cases h7 : o = 7
  · subst h7; rw [if_pos rfl]; exact sim_op7 n d a b hn
  rw [if_neg h7]
  by_cases h8 : o = 8
  · subst h8; rw [if_pos rfl]; exact sim_op8 n d a b hn
  rw [if_neg h8]
  obtain rfl : o = 9 := by omega
  exact sim_op9 n d a b hn

theorem inP_pS (n mo : ℕ) (g1 g2 : M) (h1 : InP n mo g1) (h2 : InP n mo g2) : InP n mo (pS g1 g2) :=
  fun P a0 aA aS aI aW => aS _ _ (h1 P a0 aA aS aI aW) (h2 P a0 aA aS aI aW)
theorem inP_pI (n mo q : ℕ) (g1 g2 : M) (h1 : InP n mo g1) (h2 : InP n mo g2) : InP n mo (pI n q g1 g2) :=
  fun P a0 aA aS aI aW => aI _ _ _ (h1 P a0 aA aS aI aW) (h2 P a0 aA aS aI aW)
theorem inP_pW (n mo q : ℕ) (g : M) (h : InP n mo g) : InP n mo (pW n q g) :=
  fun P a0 aA aS aI aW => aW _ _ (h P a0 aA aS aI aW)
theorem inP_p0 (n mo : ℕ) : InP n mo p0 := fun P a0 _ _ _ _ => a0
theorem inP_pA (n mo o d a b : ℕ) (h : o < mo) : InP n mo (pA n o d a b) := fun P _ aA _ _ _ => aA o d a b h

theorem inP_blk (n o d a b : ℕ) : InP (n+5) 9 (blk n o d a b) := by
  intro P a0 aA aS aI aW
  unfold blk cap blk8
  split_ifs <;> repeat (first | exact a0 | apply aS | apply aI | (apply aA; omega))

theorem compile (n : ℕ) (hn : 0 < n) (F : M) (hF : InP n 10 F) : ∃ G, InP (n+5) 9 G ∧ Sim n F G := by
  apply hF (fun F => ∃ G, InP (n+5) 9 G ∧ Sim n F G)
  · exact ⟨p0, inP_p0 _ _, sim_p0 n⟩
  · intro o d a b ho; exact ⟨blk n o d a b, inP_blk n o d a b, sim_blk n o d a b hn ho⟩
  · rintro g1 g2 ⟨G1, h1, s1⟩ ⟨G2, h2, s2⟩; exact ⟨pS G1 G2, inP_pS _ _ _ _ h1 h2, sim_pS n _ _ _ _ s1 s2⟩
  · rintro q g1 g2 ⟨G1, h1, s1⟩ ⟨G2, h2, s2⟩; exact ⟨pI (n+5) (q % n) G1 G2, inP_pI _ _ _ _ _ h1 h2, sim_pI n q hn _ _ _ _ s1 s2⟩
  · rintro q gb ⟨GB, h1, s1⟩; exact ⟨pW (n+5) (q % n) GB, inP_pW _ _ _ _ h1, sim_pW n q hn _ _ s1⟩

def rep (n : ℕ) : ℕ → M
  | 0 => p0
  | j+1 => pS (rep n j) (pA (n+5) 3 n n 0)

def setup (n K : ℕ) : M := pS (pA (n+5) 0 n 1 0) (pS (rep n K) (pS (pA (n+5) 1 n n 0) (pA (n+5) 1 (n+1) 0 (n+4))))

theorem rep_ok (n w c' : ℕ) (hn : 0 < n) (rG : List ℕ) (mG : List Bool) (h0 : rG.getD 0 0 = w) (hl : rG.length = n + 5) (hw : 1 ≤ w) :
    ∀ j f, w ^ j ≤ c' → rep n j c' (f + j) [] (rG.set n 1) mG = some (f, rG.set n (w ^ j), mG) := by
  intro j
  induction j with
  | zero => intro f _; simp [rep, p0]
  | succ j ih =>
    intro f hj
    have hj' : w ^ j ≤ c' := le_trans (Nat.pow_le_pow_right hw (by omega)) hj
    rw [show f + (j + 1) = (f + 1) + j by omega]
    simp only [rep, pS, ih (f+1) hj', Option.bind_some, evA _ _ _ _ _ _ _ _ _ _ (by decide : (3:ℕ) ≠ 8), val,
      Nat.mod_eq_of_lt (by omega : n < n + 5), Nat.mod_eq_of_lt (by omega : 0 < n + 5), List.set_set]
    rw [gs, gs, if_pos ⟨rfl, by omega⟩, if_neg (by omega), h0, ← pow_succ, min_eq_left hj]

theorem setup_ok (n K w c' : ℕ) (hn : 0 < n) (rG : List ℕ) (mG : List Bool) (h0 : rG.getD 0 0 = w) (hl : rG.length = n + 5)
    (h4 : rG.getD (n+4) 0 = 0) (hw : 1 ≤ w) (hc : w ^ K + w ≤ c') (f : ℕ) :
    setup n K c' (f + (K + 3)) [] rG mG = some (f, (rG.set n (w ^ K + w)).set (n+1) w, mG) := by
  have hK : ∀ t ≤ K, w ^ t ≤ c' := fun t ht => by
    have := Nat.pow_le_pow_right hw ht; omega
  rw [show f + (K + 3) = (f + 1 + 1 + K) + 1 by omega]
  simp only [setup, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (0:ℕ) ≠ 8), Option.bind_some, val,
    Nat.mod_eq_of_lt (by omega : n < n + 5), show min 1 c' = 1 by have := hK 0 (by omega); simp at this; omega]
  rw [rep_ok n w c' hn rG mG h0 hl hw K (f + 1 + 1) (hK K le_rfl)]
  simp only [Option.bind_some, evA _ _ _ _ _ _ _ _ _ _ (by decide : (1:ℕ) ≠ 8), val,
    Nat.mod_eq_of_lt (by omega : n < n + 5), Nat.mod_eq_of_lt (by omega : 0 < n + 5),
    Nat.mod_eq_of_lt (by omega : n + 1 < n + 5), Nat.mod_eq_of_lt (by omega : n + 4 < n + 5), List.set_set]
  rw [gs, gs, if_pos ⟨rfl, by omega⟩, if_neg (by omega), h0, min_eq_left hc]
  try simp only [List.set_set]
  rw [gs, gs, if_neg (by omega), if_neg (by omega), h4, Nat.add_zero, min_eq_left (by omega), h0]
  rfl

theorem inP_rep (n j : ℕ) : InP (n+5) 9 (rep n j) := by
  induction j with
  | zero => exact inP_p0 _ _
  | succ j ih => exact inP_pS _ _ _ _ ih (inP_pA _ _ _ _ _ _ (by decide))

theorem inP_setup (n K : ℕ) : InP (n+5) 9 (setup n K) :=
  inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide)) (inP_pS _ _ _ _ (inP_rep n K)
    (inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide)) (inP_pA _ _ _ _ _ _ (by decide))))

theorem fuel_ineq (K w : ℕ) (hw : K + 12 ≤ w) : 8 * (w ^ K + w) + K + 3 ≤ w ^ (K + 2) + w := by
  have hX : 1 ≤ w ^ K := Nat.one_le_pow _ _ (by omega)
  have hpow : w ^ (K + 2) = w ^ K * (w * w) := by ring
  have hww : 7 * w + K + 11 ≤ w * w := by nlinarith
  rw [hpow]
  nlinarith [Nat.mul_le_mul_left (w ^ K) hww, Nat.mul_le_mul_right w hX, Nat.mul_le_mul_right K hX]

theorem claim : Claim := by
  intro K R F hF
  obtain ⟨G0, hG0, hsim⟩ := compile (R+1) (by omega) F hF
  refine ⟨K + 2, R + 5, pS (setup (R+1) K) G0, ?_, ?_⟩
  · rw [show R + 5 + 1 = R + 1 + 5 by omega]
    exact inP_pS _ _ _ _ (inP_setup _ _) hG0
  · filter_upwards [eventually_ge_atTop (K + 12)] with w hw
    intro i hi rem r' m' hF'
    have hfu := fuel_ineq K w hw
    have hX : 1 ≤ w ^ K := Nat.one_le_pow _ _ (by omega)
    set c := w ^ K + w with hcdef
    set c' := w ^ (K + 2) + w with hc'def
    let rG0 : List ℕ := w :: replicate (R + 5) 0
    have h0 : rG0.getD 0 0 = w := rfl
    have hl : rG0.length = R + 1 + 5 := by simp [rG0]
    have h4 : rG0.getD (R + 1 + 4) 0 = 0 := by
      simp [rG0, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    have hs := setup_ok (R+1) K w c' (by omega) rG0 (i ++ replicate c' false) h0 hl h4 (by omega) (by omega) (c' - (K+3))
    rw [show c' - (K + 3) + (K + 3) = c' by omega] at hs
    set rG1 := (rG0.set (R+1) (w ^ K + w)).set (R + 1 + 1) w
    have hInv : Inv (R+1) w c c' i (w :: replicate R 0) (replicate c false) rG1 (i ++ replicate c' false) := by
      refine ⟨by simp, by simp [rG1, hl], ?_, ?_, ?_, ?_, ?_, by simp, ?_⟩
      · intro j hj
        rw [gs, gs, if_neg (by omega), if_neg (by omega)]
        rcases j with _ | j
        · rfl
        · simp [rG0, List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs <;> simp
      · intro j
        rcases j with _ | j
        · show w ≤ c; omega
        · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs <;> simp
      · rw [gs, gs, if_neg (by omega), if_pos ⟨rfl, by omega⟩]
      · rw [gs, if_pos ⟨rfl, by simp [hl]⟩]
      · rw [gs, gs, if_neg (by omega), if_neg (by omega)]; exact h4
      · rw [List.append_assoc, ← List.replicate_add, Nat.add_sub_cancel' (by omega)]
    obtain ⟨kG', rG', mG', hG, hI', -⟩ := hsim w i c c' c (w :: replicate R 0) (replicate c false)
      (c' - (K+3)) rG1 (i ++ replicate c' false) rem r' m' hi (by omega) hInv (by omega) hF'
    refine ⟨kG', rG', mG', ?_, ?_⟩
    · show (pS (setup (R+1) K) G0) c' c' [] rG0 (i ++ replicate c' false) = _
      simp only [pS, hs, Option.bind_some]
      exact hG
    · rw [hI'.2.2.1 0 (by omega)]

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro K R M' InP' F hF
  exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1.claim K R F hF
