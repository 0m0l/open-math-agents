import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! A conservative sieve for the original finite set T. The recurrence and soundness argument
adapt the imported SharpCheck and FastSharp modules of open-math-agents.
A genuine next prime and every genuine attaching parent survive all filters. -/

open Finset
open scoped BigOperators
open private TernaryCheck.Cand TernaryCheck.State TernaryCheck.keep TernaryCheck.fermat TernaryCheck.emitW
  TernaryCheck.emitV TernaryCheck.subsets TernaryCheck.jump TernaryCheck.successors
  TernaryCheck.update TernarySupport.tops TernarySupport.spent TernarySupport.weight
  TernaryData.tops TernaryData.Steps TernaryPaths.Support TernaryPaths.mass
  TernaryPaths.bigChild TernaryPaths.bottoms BalanceProfile.Data BalanceProfile.sharpCfg
  SharpCheck.Inv SharpCheck.Cfg SharpCheck.Cfg.B SharpCheck.Cfg.tnum SharpCheck.Cfg.tden
  SharpCheck.Cfg.lnum SharpCheck.Cfg.lden SharpCheck.forcesNext SharpCheck.attachCut
  SharpCheck.parentsOf SharpCheck.attachSum SharpCheck.bestAt SharpCheck.sortCands
  SharpCheck.findEnd SharpCheck.Frontier SharpCheck.body SharpCheck.cdiv SharpCheck.cfgOf
  SharpCheck.tablesOf SharpCheck.leafOf
  FastSharp.K FastSharp.fermatF FastSharp.sel FastSharp.memState FastSharp.sortCands
  FastSharp.body FastSharp.jump FastSharp.minF FastSharp.maxF FastSharp.findEnd FastSharp.lenL
  FastSharp.Match FastSharp.kOf FastSharp.pmLit FastSharp.leafF
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

noncomputable section
namespace PrimeScan
open TernaryCheck (Cand)
open FastSharp (sel fermatF)

-- The product is purely a speed choice. Correctness holds for every natural number here.
private def wheel : ℕ :=
  410196362932184699866447403545043282363845214118336184843631736675652864688745486292414022755483696176919324028701232273805

private def keep (r : ℕ) : Bool :=
  (fun g => sel (Nat.beq g 1) (fermatF 3 r)
    (sel (Nat.beq g r) (sel (fermatF 2 r) (sel (fermatF 7 r) (fermatF 3 r) false) false) false))
    (Nat.gcd r wheel)

private def test (r : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (keep (Nat.succ n)) true false) r

private theorem keep_prime {r : ℕ} (hr : r.Prime) : keep r = true := by
  have ok : fermatF 3 r = true := by
    rw [FastSharp.fermatF_eq]
    exact TernaryCheck.fermat_ok Nat.prime_three hr
  have ok2 : fermatF 2 r = true := by
    rw [FastSharp.fermatF_eq]
    exact TernaryCheck.fermat_ok Nat.prime_two hr
  have ok7 : fermatF 7 r = true := by
    rw [FastSharp.fermatF_eq]
    exact TernaryCheck.fermat_ok (by decide : Nat.Prime 7) hr
  have hg : Nat.gcd r wheel = 1 ∨ Nat.gcd r wheel = r :=
    (Nat.dvd_prime hr).mp (Nat.gcd_dvd_left r wheel)
  dsimp only [keep]
  rcases hg with h | h
  · rw [h, ok]
    rfl
  · rw [h, ok, ok2, ok7, TernaryCheck.beq_false hr.ne_one]
    rw [Nat.beq_refl]

private theorem test_prime {r : ℕ} (hr : r.Prime) : test r = true := by
  cases r with
  | zero => exact False.elim (hr.ne_zero rfl)
  | succ n =>
    change sel (keep (n + 1)) true false = true
    rw [keep_prime hr]

-- Look ahead only along consecutive doublings that fail the conservative sieve.
private def seek (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun z => z)
    (fun _ ih z => sel (test (Nat.sub z 1)) z (ih (Nat.mul 2 z))) k

-- Passing through the recursor lets equal numerical starts share a cache entry.
private def jumpLit (x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun n _ => Nat.add (seek 7 (Nat.succ n)) 0) x

private def addOne (D : Nat) (g : List Nat) (e z : Nat) (v : List Cand) : List Cand :=
  sel (Nat.ble z (Nat.add D 1)) v
    (sel (test (Nat.sub z 1)) ((Nat.sub z 1, g, e) :: v) v)

private def land (D N : Nat) (g : List Nat) (e : Nat) (next : Nat → List Cand → List Cand)
    (z : Nat) (v : List Cand) : List Cand :=
  sel (Nat.blt (Nat.add N 1) z) v (next (Nat.mul 2 z) (addOne D g e z v))

private def emitW (D N : Nat) (g : List Nat) (e : Nat) (f : Nat) : Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → List Cand → List Cand)
    (fun _ acc => acc) (fun _ ih x acc => land D N g e ih (jumpLit x) acc) f

private def jump (D w : Nat) : Nat := Nat.mul w (Nat.pow 2 (Nat.log2 (Nat.div (Nat.add D 1) w)))

private def emitV (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)))
    f

private def subsets (D N b : Nat) (ts : List Nat) : Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

private def successors (ts : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b ts 1 [] (emitV D N [] b 0 1 [])


private def Complete (D : ℕ) (xs ys : List Cand) : Prop :=
  (∀ z ∈ xs, z.1.Prime → z ∈ ys) ∧ (∀ z ∈ ys, D < z.1)

private theorem cons {D r : ℕ} {g : List ℕ} {e : ℕ} {xs ys : List Cand}
    (h : Complete D xs ys) (hr : D < r) (old : Bool) :
    Complete D (cond old ((r,g,e) :: xs) xs) (sel (test r) ((r,g,e) :: ys) ys) := by
  rw [FastSharp.sel_cond]
  constructor
  · intro z hz hp
    have alt : z = (r,g,e) ∨ z ∈ xs := by
      cases old
      · exact Or.inr hz
      · exact List.mem_cons.mp hz
    rcases alt with rfl | hm
    · rw [test_prime (show r.Prime from hp), cond_true]
      exact List.mem_cons_self
    · have := h.1 z hm hp
      cases test r <;> simp [this]
  · intro z hz
    cases htest : test r <;> rw [htest] at hz
    · exact h.2 z hz
    · rcases List.mem_cons.mp hz with rfl | hm
      · exact hr
      · exact h.2 z hm

private theorem seek_step (k x : ℕ) :
    seek (k + 1) x = cond (test (x - 1)) x (seek k (2 * x)) :=
  FastSharp.sel_cond _ _ _

private theorem le_seek (k x : ℕ) : x ≤ seek k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [seek_step]
    cases test (x-1)
    · exact le_trans (by omega : x ≤ 2*x) (ih _)
    · exact le_rfl

private theorem jump_ok (x : ℕ) : jumpLit x = seek 7 x := by
  cases x <;> rfl

private def carry (D : ℕ) (g : List ℕ) (e m x : ℕ) (u : List Cand) : List Cand :=
  match m with
  | 0 => u
  | _ + 1 => cond (Nat.ble x (D+1)) u
      (cond (TernaryCheck.keep (x-1)) ((x-1,g,e)::u) u)

private theorem advance {D N : ℕ} {g : List ℕ} {e m x : ℕ} {u : List Cand} (h : x ≤ N+1) :
    TernaryCheck.emitW D N g e m x u =
      TernaryCheck.emitW D N g e (m-1) (2*x) (carry D g e m x u) := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [TernaryCheck.emitW, TernaryCheck.blt_false (by omega : ¬N+1 < x), cond_false]
    unfold carry
    cases Nat.ble x (D+1) <;> rfl

private theorem preserve {D : ℕ} {g : List ℕ} {e m x : ℕ} {u v : List Cand}
    (h : Complete D u v) : Complete D (carry D g e m x u) (addOne D g e x v) := by
  unfold addOne
  change Complete D _ (sel (Nat.ble x (D+1)) v (sel (test (x-1)) ((x-1,g,e)::v) v))
  by_cases hd : x ≤ D+1
  · rw [TernaryCheck.ble_iff.mpr hd]
    cases m with
    | zero => exact h
    | succ m => unfold carry; rw [TernaryCheck.ble_iff.mpr hd]; exact h
  · rw [TernaryCheck.ble_false hd]
    cases m with
    | zero => exact cons (g := g) (e := e) (r := x-1) h (by omega) false
    | succ m =>
      unfold carry
      rw [TernaryCheck.ble_false hd]
      exact cons h (by omega : D < x-1) _

private theorem out_of_range {D N : ℕ} {g : List ℕ} {e m x : ℕ}
    {u v : List Cand} {z : ℕ} {next : ℕ → List Cand → List Cand}
    (hx : N + 1 < x) (hz : x ≤ z) (h : Complete D u v) :
    Complete D (TernaryCheck.emitW D N g e m x u) (land D N g e next z v) := by
  have : land D N g e next z v = v := by
    unfold land
    rw [TernaryCheck.blt_iff.mpr (lt_of_lt_of_le hx hz)]
  rw [this]
  cases m with
  | zero => exact h
  | succ m =>
    rw [TernaryCheck.emitW, TernaryCheck.blt_iff.mpr hx]
    exact h

private theorem many {D N : ℕ} {g : List ℕ} {e f : ℕ}
    (ih : ∀ m ≤ f, ∀ y (u v : List Cand), Complete D u v →
      Complete D (TernaryCheck.emitW D N g e m y u) (emitW D N g e f y v)) :
    ∀ k m, m ≤ f+1 → ∀ x (u v : List Cand), Complete D u v →
      Complete D (TernaryCheck.emitW D N g e m x u)
        (land D N g e (emitW D N g e f) (seek k x) v) := by
  have step : ∀ m, m ≤ f+1 → ∀ x (u v : List Cand), Complete D u v →
      Complete D (TernaryCheck.emitW D N g e m x u)
        (land D N g e (emitW D N g e f) x v) := by
    intro m hm x u v h
    by_cases hx : N+1 < x
    · exact out_of_range hx le_rfl h
    rw [advance (by omega : x ≤ N+1)]
    unfold land
    rw [TernaryCheck.blt_false hx]
    exact ih _ (by omega) _ _ _ (preserve h)
  intro k
  induction k with
  | zero => exact step
  | succ k loop =>
    intro m hm x u v h
    by_cases hx : N+1 < x
    · exact out_of_range hx (le_seek _ _) h
    rw [seek_step]
    cases ht : test (x-1)
    · rw [advance (by omega : x ≤ N+1)]
      have hv : addOne D g e x v = v := by
        change sel (Nat.ble x (D+1)) v (sel (test (x-1)) ((x-1,g,e)::v) v) = v
        rw [ht]
        cases Nat.ble x (D+1) <;> rfl
      have hc := preserve (g := g) (m := m) (x := x) (e := e) h
      rw [hv] at hc
      exact loop (m-1) (by omega) (2*x) _ _ hc
    · exact step m hm x u v h

private theorem w {D N : ℕ} {g : List ℕ} {e : ℕ} : ∀ f x (u v : List Cand),
    Complete D u v → Complete D (TernaryCheck.emitW D N g e f x u) (emitW D N g e f x v) := by
  have strong : ∀ f m, m ≤ f → ∀ x (u v : List Cand), Complete D u v →
      Complete D (TernaryCheck.emitW D N g e m x u) (emitW D N g e f x v) := by
    intro f
    induction f with
    | zero =>
      intro m hm x u v h
      have hm0 : m = 0 := by omega
      subst m
      exact h
    | succ f ih =>
      intro m hm x u v h
      change Complete D _ (land D N g e (emitW D N g e f) (jumpLit x) v)
      rw [jump_ok]
      exact many ih 7 m hm x u v h
  exact fun f => strong f f le_rfl

private theorem vstep {D N : ℕ} {g : List ℕ} : ∀ f e m (u v : List Cand),
    Complete D u v → Complete D (TernaryCheck.emitV D N g f e m u) (emitV D N g f e m v) := by
  intro f
  induction f with
  | zero => intro e m u v h; exact h
  | succ f ih =>
    intro e m u v h
    rw [TernaryCheck.emitV]
    change Complete D _ (sel (Nat.blt (N+1) (2*m)) v
      (emitV D N g f (e+1) (3*m) (emitW D N g e (N+2) (TernaryCheck.jump D (2*m)) v)))
    cases Nat.blt (N+1) (2*m)
    · exact ih _ _ _ _ (w _ _ _ _ h)
    · exact h

private theorem sub {D N b : ℕ} : ∀ (ts : List ℕ) m g (u v : List Cand),
    Complete D u v → Complete D (TernaryCheck.subsets D N b ts m g u) (subsets D N b ts m g v) := by
  intro ts
  induction ts with
  | nil => intro m g u v h; exact h
  | cons t ts ih =>
    intro m g u v h
    rw [TernaryCheck.subsets]
    change Complete D _ (subsets D N b ts m g
      (sel (Nat.blt (N+1) (2*(m*t))) v
        (subsets D N b ts (m*t) (t::g) (emitV D N (t::g) b 0 (m*t) v))))
    apply ih
    cases Nat.blt (N+1) (2*(m*t))
    · exact ih _ _ _ _ (vstep _ _ _ _ _ h)
    · exact h

private theorem cover (ts : List ℕ) (D N b : ℕ) :
    Complete D (TernaryCheck.successors ts D N b) (successors ts D N b) :=
  sub _ _ _ _ _ (vstep _ _ _ _ _ (by simp [Complete]))
end PrimeScan


namespace SharpCheck
private structure SieveOK (C : SharpCheck.Cfg) (X : Finset ℕ) : Prop where
  forces : ∀ (num den : ℕ) (ts : List ℕ) (n sp : ℕ), SharpCheck.Inv X num den ts n sp → n < (SharpCheck.Cfg.B C) →
    SharpCheck.forcesNext C num den ts.length sp n = true → False
  attach : ∀ (num den : ℕ) (ts : List ℕ) (n sp D E : ℕ), SharpCheck.Inv X num den ts n sp → D ≤ n →
    n < (SharpCheck.Cfg.B C) → E < (SharpCheck.Cfg.B C) →
    SharpCheck.attachCut C num den sp (ts.map (fun t => SharpCheck.parentsOf t (SharpCheck.sortCands (PrimeScan.successors ts D E ((SharpCheck.Cfg.v C) - 1 - sp)))))
      E n = true → False

end SharpCheck

namespace BalanceProfile
open TernaryPaths
open TernarySupport (tops spent weight)
open SharpCheck (Cfg parentsOf bestAt sortCands attachSum)

private theorem sieve_sum {s v B D n E P sp : ℕ} {X : Finset ℕ} (c : BalanceProfile.Data s v B X)
    (hv : 2 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    {pm : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * TernaryPaths.mass X q ≤ pm q) :
    (P:ℚ) * ∑ q ∈ (TernaryPaths.bottoms X n).filter (fun q => TernaryPaths.bigChild q ≠ 0), TernaryPaths.mass X q ≤
      attachSum P pm E n (ts.map (fun t => parentsOf t
        (sortCands (PrimeScan.successors ts D E (v - 1 - sp))))) := by
  classical
  let cands := PrimeScan.successors ts D E (v - 1 - sp)
  let M (t : ℕ) := bestAt P pm n (parentsOf t (sortCands cands)) (SharpCheck.cdiv (2*P) (E+2))
  let support : TernaryPaths.Support X := (TernaryPaths.Support.mk (BalanceProfile.Data.prime c) (BalanceProfile.Data.closed c) (BalanceProfile.Data.unique c))
  have hbound (q : ℕ) (hq : q ∈ TernaryPaths.bottoms X n) (h0 : TernaryPaths.bigChild q ≠ 0) :
      (P:ℚ) * TernaryPaths.mass X q ≤ M (TernaryPaths.bigChild q) := by
    have qx := (mem_bottoms hq).1
    by_cases hsmall : q ≤ E
    · obtain ⟨g, hm, hmax⟩ := attach_cover_of_spent_le c hv hn hD hE hsp hd hts hq h0 hsmall
      apply bestAt_covers support qx (mem_bottoms hq).2.1 (hw q qx) _
        (pairwise_parentsOf _ (SharpCheck.sorted_sortCands cands))
      exact mem_parentsOf (SharpCheck.mem_sortCands.mpr
        ((PrimeScan.cover ts D E (v - 1 - sp)).1 _ hm ((BalanceProfile.Data.prime c) q qx).1)) hmax
    · exact (mass_le_free support qx (by omega : E < q)).trans (by
        exact_mod_cast bestAt_ge_start P pm n (parentsOf (TernaryPaths.bigChild q) (sortCands cands))
          (SharpCheck.cdiv (2*P) (E+2)))
  rw [Finset.mul_sum, attachSum_eq _ _ _ _ _ hd, hts, Nat.cast_sum]
  exact attach_sum_le support n (f := fun q => (P:ℚ) * TernaryPaths.mass X q) (M := fun t => (M t : ℚ))
    (fun _ => by positivity) hbound


private theorem sieve_attach {C : Cfg} {X : Finset ℕ} (c : BalanceProfile.Data (SharpCheck.Cfg.s C) (SharpCheck.Cfg.v C) (SharpCheck.Cfg.B C) X)
    {num den D n E sp : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (hv : 2 ≤ (SharpCheck.Cfg.v C)) (hn : n ≤ (SharpCheck.Cfg.B C)) (hD : D ≤ n) (hE : E ≤ (SharpCheck.Cfg.B C))
    (hsp : sp ≤ TernarySupport.spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hpm : ∀ q ∈ X, ((SharpCheck.Cfg.P C):ℚ) * TernaryPaths.mass X q ≤ (SharpCheck.Cfg.pm C) q)
    (hleaf : ((SharpCheck.Cfg.P C):ℚ) * ∑ q ∈ (TernaryPaths.bottoms X n).filter (fun q => ¬ TernaryPaths.bigChild q ≠ 0), TernaryPaths.mass X q ≤
      (SharpCheck.Cfg.leaf C) sp n)
    (hcut : SharpCheck.attachCut C num den sp
      (ts.map (fun t => SharpCheck.parentsOf t (SharpCheck.sortCands
        (PrimeScan.successors ts D E ((SharpCheck.Cfg.v C) - 1 - sp)))))
      E n = true) : False := by
  apply refute_massCut c hd hw _ hcut
  have ha := sieve_sum c hv hn hD hE hsp hnd hts hpm
  rw [← Finset.sum_filter_add_sum_filter_not (TernaryPaths.bottoms X n) (fun q => TernaryPaths.bigChild q ≠ 0), mul_add]
  push_cast
  linarith only [ha, hleaf]

private theorem sieveBounds {C : Cfg} {X : Finset ℕ} (c : BalanceProfile.Data (SharpCheck.Cfg.s C) (SharpCheck.Cfg.v C) (SharpCheck.Cfg.B C) X) (hv : 2 ≤ (SharpCheck.Cfg.v C))
    (hpm : ∀ q ∈ X, ((SharpCheck.Cfg.P C):ℚ) * TernaryPaths.mass X q ≤ (SharpCheck.Cfg.pm C) q)
    (hL : ∀ n < (SharpCheck.Cfg.B C), ((SharpCheck.Cfg.P C):ℚ) *
      ∑ q ∈ (TernaryPaths.bottoms X n).filter (fun q => ¬ TernaryPaths.bigChild q ≠ 0), TernaryPaths.mass X q ≤
      (SharpCheck.Cfg.leaf C) (spent (X.filter (· ≤ n))) n) : SharpCheck.SieveOK C X := by
  constructor
  · intro num den ts n sp hi hn hcut
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    apply refute_forcesNext c hd hw _ (hL n hn) hcut
    rw [← ht, List.toFinset_card_of_nodup hnd]
  · intro num den ts n sp D E hi hD hn hE hcut
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    exact sieve_attach c hd hw hv hn.le hD hE.le le_rfl hnd ht hpm (hL n hn) hcut

private theorem sieveLeaf {s v bits : ℕ} {tabs : List (List (ℕ × ℕ) × ℕ)} {X : Finset ℕ}
    (c : BalanceProfile.Data s v (2^bits) X) (hv : 2 ≤ v)
    (hL : ∀ n < 2^bits, ((2^(bits+40) : ℕ):ℚ) *
      ∑ q ∈ (TernaryPaths.bottoms X n).filter (fun q => ¬ TernaryPaths.bigChild q ≠ 0), TernaryPaths.mass X q ≤
      SharpCheck.leafOf tabs (spent (X.filter (· ≤ n))) n) :
    SharpCheck.SieveOK (SharpCheck.cfgOf s v bits tabs) X := by
  refine sieveBounds c hv (fun q hq => ?_) hL
  apply SharpCheck.pm_le (X := X) (TernaryPaths.Support.mk (BalanceProfile.Data.prime c) (BalanceProfile.Data.closed c) (BalanceProfile.Data.unique c))
  · intro y hy
    exact TernaryCheck.keep_of_prime ((BalanceProfile.Data.prime c) y hy).1 ((BalanceProfile.Data.prime c) y hy).2 ((BalanceProfile.Data.excl c) y hy)
  · have := ((BalanceProfile.Data.prime c) q hq).2
    omega

private theorem sieveCuts {s v bits : ℕ} {X : Finset ℕ} (c : BalanceProfile.Data s v (2^bits) X) (hv : 2 ≤ v) :
    SharpCheck.SieveOK (BalanceProfile.sharpCfg s v bits) X :=
  sieveLeaf c hv (fun _ hn => SharpLeafSound.leaf_sound c hv hn.le le_rfl)


end BalanceProfile


namespace SharpCheck
open TernaryCheck (Cand update ble_iff blt_iff ble_false blt_false)
open TernarySupport (weight tops spent)
private def sieveRun (C : SharpCheck.Cfg) (fr : SharpCheck.Frontier) : Nat → Nat → Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _ => 0
  | f+1, num, den, tops, H, sp =>
    cond (fr.contains (num, den, tops, H, sp)) 1 <|
    cond (Nat.ble ((SharpCheck.Cfg.tnum C) * den) (num * (SharpCheck.Cfg.tden C))) 1 <|
    cond (Nat.ble ((SharpCheck.Cfg.lnum C) * den) (num * (SharpCheck.Cfg.lden C))) 0 <|
    let D := Nat.max H (num * (SharpCheck.Cfg.tden C) / ((SharpCheck.Cfg.tnum C) * den - num * (SharpCheck.Cfg.tden C)))
    match SharpCheck.findEnd C num den tops.length sp 128 (Nat.max D (2 * tops.length + 1)) with
    | none => 0
    | some E =>
      SharpCheck.body C (sieveRun C fr f) num den sp tops E
        (SharpCheck.sortCands (PrimeScan.successors tops D (Nat.min ((SharpCheck.Cfg.B C) - 1) (8 * E)) ((SharpCheck.Cfg.v C) - 1 - sp)))

set_option maxHeartbeats 0 in
private theorem sieve_sound {C : SharpCheck.Cfg} {X : Finset ℕ} (c : BalanceProfile.Data (SharpCheck.Cfg.s C) (SharpCheck.Cfg.v C) (SharpCheck.Cfg.B C) X) (hv : 2 ≤ (SharpCheck.Cfg.v C))
    (cut : SieveOK C X) (fr : SharpCheck.Frontier)
    (hfr : ∀ st ∈ fr, SharpCheck.Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False) :
    ∀ f num den (ts : List ℕ) H sp, sieveRun C fr f num den ts H sp ≠ 0 → SharpCheck.Inv X num den ts H sp →
      False := by
  have steps : TernaryData.Steps (SharpCheck.Cfg.s C) (SharpCheck.Cfg.v C) (SharpCheck.Cfg.bits C) X := BalanceProfile.steps (bits := (SharpCheck.Cfg.bits C)) hv c
  intro f
  induction f with
  | zero => intro num den ts H sp h; exact absurd rfl h
  | succ f ih =>
    intro num den ts H sp hrun hI
    classical
    obtain ⟨hden, hw, hnd, hts, hsp⟩ := hI
    set K := X.filter (· ≤ H) with hKdef
    have hKX : K ⊆ X := Finset.filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    have h2s : (0 : ℚ) < 2 ^ (SharpCheck.Cfg.s C) := by positivity
    have hupper : weight X < (3 : ℚ) ^ (SharpCheck.Cfg.v C) / 2 ^ (SharpCheck.Cfg.s C) := (BalanceProfile.Data.window c).2
    rw [sieveRun] at hrun
    by_cases h0 : fr.contains (num, den, ts, H, sp) = true
    · exact hfr _ (List.contains_iff_mem.mp h0) ⟨hden, hw, hnd, hts, hsp⟩
    rw [Bool.not_eq_true] at h0
    rw [h0, cond_false] at hrun
    -- the prefix already reaches the target
    by_cases h1 : (SharpCheck.Cfg.tnum C) * den ≤ num * (SharpCheck.Cfg.tden C)
    · have h1q : ((3 ^ (SharpCheck.Cfg.v C) * den : ℕ) : ℚ) ≤ ((num * 2 ^ (SharpCheck.Cfg.s C) : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      have hK : (3 : ℚ) ^ (SharpCheck.Cfg.v C) / 2 ^ (SharpCheck.Cfg.s C) ≤ weight K := by
        rw [← hw, div_le_div_iff₀ h2s hdq]; linarith
      linarith [weight_mono' hKX]
    rw [ble_false h1, cond_false] at hrun
    -- the window
    by_cases h2 : (SharpCheck.Cfg.lnum C) * den ≤ num * (SharpCheck.Cfg.lden C)
    · rw [ble_iff.mpr h2, cond_true] at hrun; exact hrun rfl
    rw [ble_false h2, cond_false] at hrun
    dsimp only at hrun
    generalize hD : Nat.max H (num * (SharpCheck.Cfg.tden C) / ((SharpCheck.Cfg.tnum C) * den - num * (SharpCheck.Cfg.tden C))) = D at hrun
    cases hEq : SharpCheck.findEnd C num den ts.length sp 128 (Nat.max D (2 * ts.length + 1)) with
    | none => rw [hEq] at hrun; exact hrun rfl
    | some E =>
      rw [hEq] at hrun
      dsimp only at hrun
      obtain ⟨hfE, hEB, hE0⟩ := findEnd_spec _ _ _ hEq
      have hDE : D ≤ E := le_trans (Nat.le_max_left _ _) hE0
      have hHD : H ≤ D := by rw [← hD]; exact Nat.le_max_left _ _
      set PE := Nat.min ((SharpCheck.Cfg.B C) - 1) (8 * E) with hPE
      have hPEB : PE < (SharpCheck.Cfg.B C) := by
        have := B_pos C; rw [hPE]; exact lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
      have hEPE : E ≤ PE := by rw [hPE]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
      set cs := SharpCheck.sortCands (PrimeScan.successors ts D PE ((SharpCheck.Cfg.v C) - 1 - sp)) with hcs
      rw [SharpCheck.body] at hrun
      -- both cuts are contradictory once every unseen prime exceeds `n ≥ D`
      have hcut : ∀ n, D ≤ n → n < (SharpCheck.Cfg.B C) → (∀ p ∈ X, H < p → n < p) →
          (SharpCheck.attachCut C num den sp (ts.map (fun t => SharpCheck.parentsOf t cs)) PE n ||
            SharpCheck.forcesNext C num den ts.length sp n) = true → False := by
        intro n hDn hnB hmiss hc
        have hI' := inv_shift ⟨hden, hw, hnd, hts, hsp⟩ (hHD.trans hDn) hmiss
        rcases Bool.or_eq_true_iff.mp hc with ha | hf
        · exact cut.attach num den ts n sp D PE hI' hDn hnB hPEB ha
        · exact cut.forces num den ts n sp hI' hnB hf
      by_cases hex : ∃ p ∈ X, H < p ∧ p ≤ E
      · -- the least unseen prime `p`
        have hne : (X.filter (fun x => H < x)).Nonempty :=
          let ⟨p, hp, hHp, _⟩ := hex; ⟨p, Finset.mem_filter.mpr ⟨hp, hHp⟩⟩
        obtain ⟨p, hpdef⟩ : ∃ p, p = (X.filter (fun x => H < x)).min' hne := ⟨_, rfl⟩
        have hpmem : p ∈ X.filter (fun x => H < x) := hpdef ▸ Finset.min'_mem _ hne
        have hpmin : ∀ x ∈ X, H < x → p ≤ x := fun x hx hHx =>
          hpdef ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hHx⟩)
        obtain ⟨hpX, hHp⟩ := Finset.mem_filter.mp hpmem
        have hpE : p ≤ E := let ⟨r, hr, hHr, hrE⟩ := hex; (hpmin r hr hHr).trans hrE
        have hpK : p ∉ K := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hlt : ∀ t ∈ K, t < p := fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
        have hmin' : ∀ t ∈ X \ K, p ≤ t := fun t ht => by
          obtain ⟨htX, htK⟩ := Finset.mem_sdiff.mp ht
          exact hpmin t htX (by
            by_contra h
            exact htK (Finset.mem_filter.mpr ⟨htX, by omega⟩))
        -- `p` exceeds the start `D`
        have hpD : D < p := by
          rw [← hD]
          refine Nat.max_lt.mpr ⟨hHp, ?_⟩
          by_contra hle
          push Not at hle
          have hmul : p * ((SharpCheck.Cfg.tnum C) * den - num * (SharpCheck.Cfg.tden C)) ≤ num * (SharpCheck.Cfg.tden C) :=
            (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hle2 : num * (SharpCheck.Cfg.tden C) ≤ (SharpCheck.Cfg.tnum C) * den := by omega
          have hmq : (p : ℚ) * (3 ^ (SharpCheck.Cfg.v C) * den - num * 2 ^ (SharpCheck.Cfg.s C)) ≤ num * 2 ^ (SharpCheck.Cfg.s C) := by
            have : ((p * ((SharpCheck.Cfg.tnum C) * den - num * (SharpCheck.Cfg.tden C)) : ℕ) : ℚ) ≤ ((num * (SharpCheck.Cfg.tden C) : ℕ) : ℚ) := by
              exact_mod_cast hmul
            simp only [SharpCheck.Cfg.tnum, SharpCheck.Cfg.tden] at this hle2
            push_cast [Nat.cast_sub hle2] at this
            linarith
          have hins := weight_mono' (Finset.insert_subset hpX hKX)
          rw [weight_insert' hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hge : (3 : ℚ) ^ (SharpCheck.Cfg.v C) / 2 ^ (SharpCheck.Cfg.s C) ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
            rw [show (1 + 1 / (p : ℚ)) * (num / den) = (num * (p + 1)) / (den * p) by field_simp,
              div_le_div_iff₀ h2s (by positivity)]
            nlinarith
          linarith
        -- its shift and its candidate
        obtain ⟨j, hj, U, hU, hshift⟩ := c.least_shift hKX (Finset.mem_sdiff.mpr ⟨hpX, hpK⟩) hmin'
        set w := (p + 1).factorization 3 with hwdef
        have hpB : p < (SharpCheck.Cfg.B C) := lt_of_le_of_lt hpE hEB
        have hcap : sp + w + 2 ≤ (SharpCheck.Cfg.v C) := by
          have hsub : insert p K ⊆ X.filter (· ≤ (SharpCheck.Cfg.B C)) := by
            refine Finset.insert_subset (Finset.mem_filter.mpr ⟨hpX, hpB.le⟩) ?_
            intro t ht
            obtain ⟨htX, htH⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr ⟨htX, by omega⟩
          have hle := (Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub).trans
            (BalanceProfile.Data.cap c)
          rw [Finset.sum_insert hpK] at hle
          rw [hsp]
          unfold spent
          omega
        have hpo := (BalanceProfile.Data.prime c) p hpX
        have hkeep := TernaryCheck.keep_of_prime hpo.1 hpo.2 ((BalanceProfile.Data.excl c) p hpX)
        have hUts : U ⊆ ts.toFinset := by rw [hts]; exact hU
        have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
          have h := List.mem_toFinset.mpr ht
          rw [hts] at h
          exact ((BalanceProfile.Data.prime c) t (hKX (Finset.mem_filter.mp h).1)).1.one_lt.le
        obtain ⟨g, hg, hgU⟩ := TernaryCheck.successors_mem hnd hpos hUts hj hshift hpD
          (hpE.trans hEPE) (show w < (SharpCheck.Cfg.v C) - 1 - sp by omega) hkeep
        have hgc : (p, g, w) ∈ cs := mem_sortCands.mpr
          ((PrimeScan.cover ts D PE ((SharpCheck.Cfg.v C) - 1 - sp)).1 _ hg hpo.1)
        rcases loop_spec cs 1 (sorted_sortCands _) hrun (p, g, w) hgc with
          ⟨y, hy, hyp, hyc⟩ | hchild
        · -- an earlier candidate stopped the loop
          have hyD : D < y.1 := (PrimeScan.cover ts D PE ((SharpCheck.Cfg.v C) - 1 - sp)).2 _ (mem_sortCands.mp hy)
          rcases hyc with hyE | hyc
          · simp only at hyp; omega
          · exact hcut (y.1 - 1) (by omega) (by simp only at hyp; omega)
              (fun q hq hHq => by have := hpmin q hq hHq; simp only at hyp; omega) hyc
        · -- the child of `p`
          have hK' : X.filter (· ≤ p) = insert p K := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, hKdef]
            constructor
            · rintro ⟨hxX, hxp⟩
              by_cases hxH : x ≤ H
              · exact Or.inr ⟨hxX, hxH⟩
              · left; have := hpmin x hxX (by omega); omega
            · rintro (rfl | ⟨hxX, hxH⟩)
              · exact ⟨hpX, le_rfl⟩
              · exact ⟨hxX, by omega⟩
          refine ih _ _ _ _ _ hchild ⟨Nat.mul_pos hden (by omega), ?_, ?_, ?_, ?_⟩
          · simp only
            rw [hK', weight_insert' hpK, ← hw]
            have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
            push_cast
            field_simp
          · simp only [update]
            refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
            intro hm
            have h := List.mem_toFinset.mpr (List.mem_of_mem_filter hm)
            rw [hts] at h
            exact hpK (Finset.mem_filter.mp h).1
          · simp only
            rw [hK']
            have ht := TernarySound.tops_insert steps hKX hpX hpK hlt hU hshift
            change tops (insert p K) = _ at ht
            rw [ht]
            ext t
            have hm : t ∈ ts ↔ t ∈ TernaryData.tops K := by
              rw [← List.mem_toFinset, hts]; exact Iff.rfl
            simp only [update, List.toFinset_cons, List.toFinset_filter, Finset.mem_insert,
              Finset.mem_filter, List.mem_toFinset, Bool.not_eq_true', List.contains_eq_mem,
              decide_eq_false_iff_not, hgU, hm]
          · simp only
            rw [hK']
            unfold spent at hsp ⊢
            rw [Finset.sum_insert hpK]
            omega
      · -- every unseen prime exceeds `E`: the end cut
        push Not at hex
        exact hcut E hDE hEB (fun q hq hHq => hex q hq hHq) (by rw [hfE, Bool.or_true])

end SharpCheck


namespace FastSharp
open TernaryCheck (Cand State)
private def sieveNode (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  FastSharp.sel (FastSharp.memState fr (num, den, tops, H, sp)) 1
    (FastSharp.sel (Nat.ble (Nat.mul (FastSharp.K.tnum k) den) (Nat.mul num (FastSharp.K.tden k))) 1
      (FastSharp.sel (Nat.ble (Nat.mul (FastSharp.K.lnum k) den) (Nat.mul num (FastSharp.K.lden k))) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => FastSharp.body k pm leaf rec num den sp tops E
              (FastSharp.sortCands (PrimeScan.successors tops D (FastSharp.minF (Nat.sub (FastSharp.K.B k) 1) (Nat.mul 8 E))
                (Nat.sub (Nat.sub (FastSharp.K.v k) 1) sp))))
            (FastSharp.findEnd k leaf num den t sp 128 (FastSharp.maxF D (Nat.add (Nat.mul 2 t) 1))))
          (FastSharp.maxF H (Nat.div (Nat.mul num (FastSharp.K.tden k)) (Nat.sub (Nat.mul (FastSharp.K.tnum k) den) (Nat.mul num (FastSharp.K.tden k)))))
          (FastSharp.lenL tops))))

private def sieveRun (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => sieveNode k pm leaf fr ih) f
private def sieveRunOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  sieveRun (FastSharp.kOf s v bits) (FastSharp.pmLit (Nat.pow 2 (Nat.add bits 40))) (FastSharp.leafF tabs) fr 96 num den tops H sp

private theorem sieveRun_eq {k : FastSharp.K} {C : SharpCheck.Cfg} (hk : FastSharp.Match k C) {pm : ℕ → ℕ}
    (hpm : ∀ r, pm r = (SharpCheck.Cfg.pm C) r) {leaf : ℕ → ℕ → ℕ} (hleaf : ∀ sp n, leaf sp n = (SharpCheck.Cfg.leaf C) sp n)
    (fr : List State) : ∀ f num den tops H sp,
      sieveRun k pm leaf fr f num den tops H sp = SharpCheck.sieveRun C fr f num den tops H sp := by
  intro f
  induction f with
  | zero => intro num den tops H sp; rw [SharpCheck.sieveRun]; rfl
  | succ f ih =>
    intro num den tops H sp
    rw [SharpCheck.sieveRun]
    obtain ⟨hP, hB, htn, htd, hln, hld, hv⟩ := hk
    show Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ)
        (Bool.rec (motive := fun _ => ℕ)
          (Option.rec (motive := fun _ => ℕ) 0
            (fun E => FastSharp.body k pm leaf (sieveRun k pm leaf fr f) num den sp tops E
              (FastSharp.sortCands (PrimeScan.successors tops
                (FastSharp.maxF H (num * (FastSharp.K.tden k) / ((FastSharp.K.tnum k) * den - num * (FastSharp.K.tden k))))
                (FastSharp.minF ((FastSharp.K.B k) - 1) (8 * E)) ((FastSharp.K.v k) - 1 - sp))))
            (FastSharp.findEnd k leaf num den (FastSharp.lenL tops) sp 128
              (FastSharp.maxF (FastSharp.maxF H (num * (FastSharp.K.tden k) / ((FastSharp.K.tnum k) * den - num * (FastSharp.K.tden k))))
                (2 * FastSharp.lenL tops + 1))))
          0 (Nat.ble ((FastSharp.K.lnum k) * den) (num * (FastSharp.K.lden k))))
        1 (Nat.ble ((FastSharp.K.tnum k) * den) (num * (FastSharp.K.tden k))))
      1 (FastSharp.memState fr (num, den, tops, H, sp)) = _
    rw [memState_eq, htn, htd, hln, hld, hB, hv, lenL_eq, maxF_eq, maxF_eq, findEnd_eq
      ⟨hP, hB, htn, htd, hln, hld, hv⟩ hleaf]
    simp only [sel_eq, minF_eq, natMax_eq, natMin_eq, sortCands_eq]
    cases fr.contains (num, den, tops, H, sp) <;> try rfl
    cases Nat.ble ((SharpCheck.Cfg.tnum C) * den) (num * (SharpCheck.Cfg.tden C)) <;> try rfl
    cases Nat.ble ((SharpCheck.Cfg.lnum C) * den) (num * (SharpCheck.Cfg.lden C)) <;> try rfl
    cases SharpCheck.findEnd C num den tops.length sp 128
      (max (max H (num * (SharpCheck.Cfg.tden C) / ((SharpCheck.Cfg.tnum C) * den - num * (SharpCheck.Cfg.tden C)))) (2 * tops.length + 1)) with
    | none => rfl
    | some E =>
      exact body_eq ⟨hP, hB, htn, htd, hln, hld, hv⟩ hpm hleaf ih num den sp tops E _

/- ## The configuration of `largest_ternary.py` -/
private theorem sieveRunOf_eq (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) (fr : List State)
    (num den : ℕ) (tops : List ℕ) (H sp : ℕ) :
    sieveRunOf s v bits tabs fr num den tops H sp =
      SharpCheck.sieveRun (SharpCheck.cfgOf s v bits tabs) fr 96 num den tops H sp :=
  sieveRun_eq (kOf_match s v bits tabs) (fun r => pmLit_eq _ r) (fun sp n => leafF_eq tabs sp n) fr
    96 num den tops H sp

end FastSharp
end

namespace WindowCover

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ

private abbrev Allowed (T : Finset ℕ) : Prop :=
  ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)

private abbrev Balance (p : ℕ) (T : Finset ℕ) : Prop :=
  (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r)

private def Covers (st : State) : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, Allowed T → Balance p T →
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

private def table : List (List (ℕ × ℕ) × ℕ) := [
  ([(5,174767276562336014689105381549535006850),
      (11,92348576734803156910437720073584357484),
      (23,57611418444957355431884895564924685896),
      (31,43931857243891850843581024386533386654),
      (47,26917738897844927670412294014944976080),
      (53,20379906385243563673315050399936466461),
      (71,15338686134562993844228019178725085551),
      (107,10569670444130353546521134866308769034),
      (127,7812753119539416921239164667208795098),
      (191,4622605929655618826270027722535968113),
      (383,2809481507627397931116208184601096862),
      (431,1567227689344458035081415660363787174),
      (647,1086408179758062540314976810163613150),
      (863,1000869896695977676271629966932609496),
      (971,613793781256759118838067633175046190),
      (1151,613793781256759118838067633175046190),
      (2591,300672639714968100108648924294288130),
      (6143,207230526990446887341872325539916105),
      (6911,146922960515020148663829227434604175),
      (8191,97391012581811984360551270476723085),
      (15551,30929612792566190715360917462705855),
      (23327,27442440581402059567310806347772855),
      (27647,27442440581402059567310806347772855),
      (62207,12359138719510146715542586764248301),
      (73727,12359138719510146715542586764248301),
      (131071,8205301232682284612718189700872224),
      (165887,5089923117561388035599891903340166),
      (294911,3865566697832805224427885978795676),
      (442367,2504391653321070898198537114711937),
      (497663,2378390313659866940700632709191895),
      (524287,1968134759405263276224149048611541),
      (786431,929675387698297750518049782767520),
      (995327,410453624661066414098759504240543),
      (10616831,62089056899133458111970322819518),
      (18874367,26231759920825813609387034126216),
      (63700991,6608313441690931879720900856758),
      (95551487,4819767560098343707782363907122),
      (169869311,2802726815539912816472857795986),
      (2147483647,306577124506976665696137597112),
      (4076863487,116429534472742255471632116304),
      (6115295231,66773365127382343473703130146),
      (7247757311,64773493371530627036809766143),
      (10871635967,45978010228769494576014961083),
      (32614907903,22529490011391929434839286276),
      (51539607551,8543505809323576328058434724),
      (824633720831,620693335790328864420210648),
      (3710851743743,165058848993495661970334246),
      (7421703487487,76081908669858954711959694),
      (16698832846847,39927564158322192825438202),
      (26388279066623,21587711724464707271377102),
      (66795331387391,6117239126583749551309006),
      (79164837199871,5591891068234922802742711),
      (4274901208793087,99475046724262103882707),
      (108086391056891903,3978302292898167339077),
      (2305843009213693951,207787804231934988767),
      (17509995351216488447,30699061124323293252),
      (55340232221128654847,13208814891472755424),
      (70039981404865953791,5831918701839882976),
      (83010348331692982271,4933778616152326875),
      (1120639702477855260671,366216754074089905),
      (31875973759370105192447,14646863163113110),
      (226673591177742970257407,1838709222864519),
      (195845982777569926302400511,37269371916319)],35184372088832),
  ([(5,170723797819602640972025154192808533973),
      (11,89696684832101398823261725293546442880),
      (23,55484653651701490035238799870429623470),
      (31,39888378501158477126500797029806913777),
      (47,22874260155111553953332066658218503203),
      (53,18253141591987698276668954705441404035),
      (71,13211921341307128447581923484230023125),
      (107,10497670594358670603405507585830405930),
      (127,7740753269767733978123537386730431994),
      (191,4550606079883935883154400442057605009),
      (383,2495841136399753429623932028040905687),
      (431,1480253511842482058212396726274241180),
      (647,928870046924294733156002686454246392),
      (863,928870046924294733156002686454246392),
      (971,533793948177111404265148921315366201),
      (1151,533793948177111404265148921315366201),
      (2591,300153410029114617345791476614855015),
      (6143,202211306693863220634288447708492242),
      (6911,135230677218763944226245045061553001),
      (8191,96871782895958501597693822797289970),
      (15551,30410383106712707952503469783272740),
      (27647,26923210895548576804453358668339740),
      (62207,11596319798317993026902226911345604),
      (73727,11596319798317993026902226911345604),
      (131071,7339918422926480007958708932824438),
      (165887,4224540307805583430840411135292380),
      (294911,3346337011979322461570438299362561),
      (442367,2480962125039769283249114932220913),
      (497663,1859160627806384177843185029758780),
      (524287,1596340663362028705287937684699492),
      (786431,557881291655063179581838418855471),
      (995327,410445701844814987660602103334405),
      (10616831,38659528617831843162548140328494),
      (18874367,23683938714441174758524008827023),
      (63700991,6600390625439505441563499950620),
      (169869311,2802231639524198659964851635192),
      (2147483647,298654308255550227538736690974),
      (4076863487,108506718221315817314231210166),
      (7247757311,64758019121039555385327015985),
      (10871635967,45482834213055338068008800289),
      (32614907903,14606673759965491277438380138),
      (51539607551,8528031558832504676575684566),
      (824633720831,620689557897138170657528586),
      (3710851743743,125517320076172356414049854),
      (7421703487487,70497762774599899751866555),
      (16698832846847,24453313667250541342688044),
      (26388279066623,21066136640166025203256896),
      (66795331387391,6113461233393055788626944),
      (79164837199871,5591886150900211617966042),
      (4274901208793087,95697153533568341200645),
      (108086391056891903,3967281591011977426814),
      (2305843009213693951,200409102204404657015),
      (17509995351216488447,23320359096792961500),
      (55340232221128654847,12299661608649560341),
      (70039981404865953791,5830112863942423672),
      (83010348331692982271,4931972778254867571),
      (1120639702477855260671,364410916176630601),
      (31875973759370105192447,14642465116602006),
      (226673591177742970257407,1834311176353415),
      (195845982777569926302400511,32871325405215)],30786325577728),
  ([(5,168597033026346775575379058498313471547),
      (11,85653206089368025106181497936819970003),
      (23,52832761748999731948062805090391708866),
      (31,37761613707902611729854701335311851351),
      (47,20747495361855688556685970963723440777),
      (53,14209662849254324559588727348714931158),
      (71,12886998942337482345316544027003872236),
      (107,9168442598573754730501696127503550248),
      (127,7102395627347570676198124412820891212),
      (191,3912248437463772581228987468148064227),
      (383,2423841286628070486508304747562542583),
      (431,1166613140614837556720120569714050005),
      (647,700767958758735095707073373125058871),
      (863,615229675696650231663726529894055217),
      (1151,528774727880527737557565043483942338),
      (2591,228153560257431674230164196136491911),
      (6143,201692077008009737871431000029059127),
      (6911,130211456922180277518661167230129138),
      (8191,88365390388210703742059833850933107),
      (27647,21903990598964910096869480836915877),
      (73727,11077090112464510264044779231912489),
      (131071,6820688737072997245101261253391323),
      (165887,3705310621952100667982963455859265),
      (294911,2942499623576198405780761003862706),
      (442367,2480954202223517856810957531314775),
      (524287,1581324579064464079551412139778967),
      (786431,542865207357498553845312873934946),
      (10616831,38651605801580416724390739422356),
      (18874367,23636016680031505144373200662625),
      (169869311,2794308823272772221807450729054),
      (2147483647,254410433139559809101826335999),
      (7247757311,64262843105325398877320855191),
      (10871635967,37560017961628899910607894151),
      (51539607551,8433470472613608914357216875),
      (824633720831,605215307406066519174778428),
      (3710851743743,125513542182981662651367792),
      (7421703487487,70493984881409205989184493),
      (26388279066623,21066129261463997672925144),
      (79164837199871,5591886149094373720506738),
      (108086391056891903,3967279785174079967510),
      (2305843009213693951,189388400318214744752),
      (55340232221128654847,12299657210603049237),
      (83010348331692982271,4920959581119228589),
      (31875973759370105192447,14638067070090902),
      (226673591177742970257407,1827828130014824),
      (195845982777569926302400511,28473278894111)],26388279066624),
  ([(5,159932435720489546181635719188809899502),
      (11,83526441296112159709535402242324907577),
      (23,48789283006266358230982577733665235989),
      (31,35109721805200853642678706555273936747),
      (47,18095603459153930469509976183685526173),
      (53,12082898055998459162942631654219868732),
      (71,11557770946552566472412732568677016554),
      (107,7041677805317889333855600433008487822),
      (127,6788755256119926174705848256260700037),
      (191,3598608066236128079736711311587873052),
      (383,1785483644207907184582891773653001801),
      (431,1094613290843154613604493289235686901),
      (863,543229825924967288548099249415692113),
      (1151,528255498194674254794707595804509223),
      (6143,148153727177783959657245484276811922),
      (6911,129692227236326794755803719550696023),
      (8191,87846160702357220979202386171499992),
      (27647,21384760913111427334012033157482762),
      (73727,10211707302708705659285298463864703),
      (131071,6057869815880843556460901400488626),
      (294911,2942491700759946979342603602956568),
      (442367,1961724516370035093953509851881660),
      (524287,1581316656248212653113254738872829),
      (786431,542857284541247127407155473028808),
      (18874367,23635521504015790987865194501831),
      (2147483647,246487616888133370944425429861),
      (7247757311,56340026853898960719919949053),
      (51539607551,8433466694720418220594534813),
      (824633720831,510654221187170756956310737),
      (3710851743743,110039291691910011168617634),
      (7421703487487,55019734390337554506434335),
      (26388279066623,21062351368273303910243082),
      (79164837199871,5591878770392346190174986),
      (108086391056891903,3962362450462895190841),
      (2305843009213693951,189386594480317285448),
      (55340232221128654847,12297851372705589933),
      (83010348331692982271,4920955183072717485),
      (31875973759370105192447,12832229172631598),
      (226673591177742970257407,1823430083503720)],21990232555520),
  ([(5,142209395776690667876251620653692127383),
      (11,74861843990254930315792062932821335532),
      (23,46662518213010492834336482039170173563),
      (31,31066243062467479925598479198547463870),
      (47,14052124716420556752429748826959053296),
      (71,9431006153296701075766636874181954128),
      (127,6716755406348243231590220975782336933),
      (191,3526608216464445136621084031109509948),
      (383,1471843272980262683090615617092810626),
      (1151,456255648422991311679080315326146119),
      (6143,143134506881200292949661606445388059),
      (8191,76153877406101016541618203798448818),
      (73727,9692477616855222896427850784431588),
      (131071,5538640130027360793603453721055511),
      (294911,2423262014906464216485155923523453),
      (524287,1557887127966911038163832556381805),
      (786431,519427756259945512457733290537784),
      (18874367,23627598687764364549707793595693),
      (2147483647,198565582478463756793617265463),
      (51539607551,8417992444229346569111784655),
      (824633720831,510650443293980063193628675),
      (26388279066623,15478205473014248950149943),
      (79164837199871,5588100877201652427492924),
      (108086391056891903,3962360644624997731537),
      (2305843009213693951,184469259769132508779),
      (55340232221128654847,7380516661520813264),
      (83010348331692982271,4919149345175258181),
      (226673591177742970257407,1819032036992616)],17592186044416),
  ([(5,105345472693589001001052700450537393369),
      (11,57138804046456052010407964397703563413),
      (23,37997920907153263440593142729666601518),
      (31,28939478269211614528952383504052401444),
      (47,11925359923164691355783653132463990870),
      (127,5387527410563327358686409517455481251),
      (191,2197380220679529263717272572782654266),
      (383,1399843423208579739974988336614447522),
      (6143,142615277195346810186804158765954944),
      (8191,71134657109517349834034325967024955),
      (131071,4673257320271556188843972953007725),
      (524287,1557879205150659611725675155475667),
      (786431,519419833443694086019575889631646),
      (2147483647,198070406462749600285611104669),
      (51539607551,7922816428515190061105623861),
      (824633720831,495176192802908411710878517),
      (26388279066623,15474427579823555187467881),
      (108086391056891903,3954981942597467399785),
      (2305843009213693951,184467453931235049475),
      (55340232221128654847,7378710823623353960),
      (226673591177742970257407,1814633990481512)],13194139533312),
  ([(31,20274880963354385135209044194548829399),
      (127,3260762617307461962040313822960418825),
      (8191,70615427423663867071176878287591840),
      (131071,4154027634418073425986525273574610),
      (524287,1038649519297176848868227476042552),
      (2147483647,190147590211323162128210198531),
      (2305843009213693951,177088751903704717723)],8796093022208)
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def tableCertificate : { _u : Unit // SharpCheck.tablesOf 8 88 = table } :=
  ⟨(), by decide +kernel⟩

theorem table_eq : SharpCheck.tablesOf 8 88 = table := tableCertificate.2

theorem of_check_at {bits : ℕ} {table : List (List (ℕ × ℕ) × ℕ)}
    {st : State} {frontier : List State}
    (belowBound : (2:ℕ)^bits ≤ 2^128) (tableEq : SharpCheck.tablesOf 8 bits = table)
    (covered : ∀ s ∈ frontier, Covers s)
    (checked : FastSharp.sieveRunOf 12 8 bits table frontier
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : Covers st := by
  intro p prime high residue far T allowed balance inv
  have above : (2:ℕ)^bits < p := lt_of_le_of_lt belowBound far
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [Balance, show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high residue (by omega : 12 ≤ p) above allowed normalized
  let cfg := SharpCheck.cfgOf 12 8 bits table
  have cuts : SharpCheck.SieveOK cfg T := by
    have canonical := BalanceProfile.sieveCuts (bits := bits) profile (by decide)
    unfold BalanceProfile.sharpCfg at canonical
    rwa [tableEq] at canonical
  refine SharpCheck.sieve_sound (C := cfg) profile (by change (2:ℕ) ≤ 8; decide) cuts frontier
    (fun s mem inv' ↦ covered s mem p prime high residue far T allowed balance inv')
    96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ?_ inv
  rw [← FastSharp.sieveRunOf_eq 12 8 bits table]
  exact checked

private def Closed (xs : List State) : Prop := ∀ st ∈ xs, Covers st

private theorem empty : Closed [] := by
  intro st h
  exact False.elim (List.not_mem_nil h)

private theorem add {s : State} {xs : List State} (hs : Covers s) (h : Closed xs) :
    Closed (s :: xs) := by
  intro st hst
  rcases List.mem_cons.mp hst with rfl | rest
  · exact hs
  · exact h st rest

private theorem node {s : State} {xs : List State} (h : Closed xs)
    (ok : FastSharp.sieveRunOf 12 8 88 table xs
      s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ≠ 0) : Covers s :=
  of_check_at (by decide) table_eq h ok

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : Covers (2072797015176713566837772081384084058184868230594560,1294040607506033179521042954988813745676468939699745,[194911, 131071, 16381, 3061, 2063, 73, 31, 23],194911,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : Covers (4977081810421812961871446469530091520,3107408232798092763183823887863643895,[8191, 6121, 2063, 1523, 73, 31, 23],8191,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : Covers (604576699339378370666421194588160,377509257483407510667151749149995,[6091, 3061, 2063, 73, 31, 23],6091,6) :=
  node (add c0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : Covers (4797199791498580015027048408478208208152821760,2994911760255964150373554086064771000944969565,[94207, 8191, 7933, 6091, 2063, 1531, 73],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : Covers (6215986728018496366981641635270492160,3881181309198354576831106277285009245,[7933, 6091, 2063, 1531, 73, 23],7933,6) :=
  node (add c3 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : Covers (133049126511026672022181797653842577326080,83067596616694388612632763172350855869555,[25111, 8191, 6091, 3061, 2207, 31],25111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : Covers (3959443103589791202793307103496765440,2472026321996342114278019551817495155,[6121, 6091, 2207, 73, 43, 31],6121,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : Covers (65180326373638520391734683564637662740480,40692869452323300002759062715668868092855,[12241, 8191, 2207, 1523, 73, 43, 31],12241,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : Covers (133704325755171583407714537957456378593280,83476729418943745312415883004097781772705,[25111, 8191, 6121, 2207, 1523, 31],25111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : Covers (5324320076265195261536896223218237440,3324309243715652316212651149062075655,[8191, 6121, 2207, 1523, 73, 43, 31],8191,6) :=
  node (add c7 (add c8 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : Covers (646756469060730350015241277931520,403859879430867850723414401538555,[6091, 3061, 2207, 73, 43, 31],6091,6) :=
  node (add c6 (add c5 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : Covers (649941415559716218449328152248320,405849010342528667587919808211705,[6121, 2207, 1523, 73, 43, 31],6121,6) :=
  node (add c9 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : Covers (17805806639418212452768200023795628182220896503301406720,11116151448088751684417139037156740227796297014426611255,[131071, 70621, 8191, 7933, 6091, 1531, 73, 43],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : Covers (252128326009150299520945314828178587157272471797760,157405749679114593172245352475279877483982059365155,[131071, 35311, 8191, 7933, 6091, 1531, 73, 43],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : Covers (135847523799272250768800354185452485521094486261760,84810152116705844041909644674693412179630101352905,[70621, 8191, 7933, 6091, 1531, 73, 43],70621,6) :=
  node (add c12 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : Covers (1923586471627428432624399679780415246256046080,1200919728079549199840127507040305464091843805,[35311, 8191, 7933, 6091, 1531, 73, 43],35311,6) :=
  node (add c13 (add c14 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : Covers (159989823844265176604949648286976055546900287324160,99884186464941724553581471094877165006212534594755,[70621, 9343, 8191, 6091, 3967, 1531, 43],70621,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : Covers (6865895705537738736912158976387317760,4287128569971627699590937069268258735,[8191, 6091, 3967, 2207, 1531, 73, 43],8191,6) :=
  node (add c16 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : Covers (838122034367399748158222531297280,523395015257188096641550124437585,[6091, 3967, 2207, 1531, 73, 43],6091,6) :=
  node (add c17 (add c15 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : Covers (757226473597860836156082864783360,472868620745412263309546927397805,[5503, 3967, 2207, 1531, 1523, 73],5503,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : Covers (137577484301936925173706915840,85929242366965702945583668435,[3967, 2207, 1531, 1523, 73, 43],3967,6) :=
  node (add c18 (add c19 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : Covers (62609024029105539210102734682967894917120,39089928212843518402048483751091064253015,[12241, 6091, 2851, 73, 43],12241,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : Covers (84191254899283088839323966270990314373120,52567000819471557910224779248922493399515,[12241, 8191, 2851, 1523, 73, 43],12241,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : Covers (6877246765175877212818490954990223360,4294338764763626983924906400532839915,[8191, 6121, 2851, 1523, 73, 43],8191,5) :=
  node (add c22 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : Covers (835393772536776702103019983994880,521705716473676593752811263609615,[6091, 3061, 2851, 73, 43],6091,5) :=
  node (add c21 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : Covers (781913212574638994647311219425280,488301475885146980953008867811265,[5701, 3061, 1523, 73, 43],5701,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : Covers (754761543670784466246720615874560,471342399894047331377724574559795,[5503, 3061, 2851, 1523, 73],5503,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : Covers (52606922014311750310892019087015652884480,32846820332943110815433471752250780932735,[6143, 6091, 5701, 5503, 1531, 73],6143,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : Covers (137129640928558224245407088640,85651898944947725127698450765,[3061, 2851, 1523, 73, 43],3061,5) :=
  node (add c24 (add c25 (add c26 (add c23 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : Covers (246492992707636990936224890880,153983142729188935438655529095,[5503, 2851, 1531, 1523, 73],5503,5) :=
  node (add c27 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : Covers (8147730949407757911214157817283034654913085291647467520,5086613466406284375478546729379534646761412423962364485,[131071, 126943, 9343, 8191, 6091, 5503, 3061, 23],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : Covers (22484408276730549462939433426653905708544699523307324555118206562298974972149760,14036905682262649518366732691902407700379751706770383656532271915989336070294255,[24948607, 524287, 524221, 131071, 9343, 5503, 3967, 3061, 23],24948607,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : Covers (12510166174147379238014982421242995735587497482083368960,7810095218725847773480215699724242199529817768344283845,[194911, 131071, 9343, 8191, 5503, 3967, 3061, 23],194911,5) :=
  node (add c31 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : Covers (46132007971127631071064216750474076429124496261120,28800268736423811478035796589578215559077608794715,[94207, 9343, 8191, 6091, 5503, 3967, 3061],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : Covers (52406088345816342523726163697681888706560,32721033865616396734766001180232378954715,[8191, 6091, 5503, 3967, 3061, 73, 23],8191,5) :=
  node (add c33 (add c32 (add c30 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : Covers (624409932694548199013074847411817339829616640,389832662092958681718705095549869463103755195,[12241, 7933, 5503, 1523, 73, 23],12241,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : Covers (1125051122623247285197185979654749410715430355091214558367821332480,702363895020703724384458377326115045187501282944528517402403548085,[524221, 131071, 126943, 9343, 6121, 5503, 1523, 23],524221,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : Covers (4292793796261809753325337712383201565176518173180047822684160,2679980326682052478046211458702856618933269165987505143871545,[524287, 131071, 126943, 9343, 8191, 6121, 5503, 1523, 23],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : Covers (62468371416060977983948217477637831546257339842560,38999218452530597424571300919721486086006465558585,[126943, 9343, 8191, 6121, 5503, 1523, 23],126943,5) :=
  node (add c37 (add c36 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : Covers (3088791700924660972155678048255381393445608308688814080,1928339828891461120490716841557262002248942216993572065,[131071, 36551, 12241, 8191, 5503, 3967, 73, 23],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : Covers (23565610511204993989224838624995280406536928624640,14712177589943321714877561333607449414812904586015,[36551, 12241, 8191, 5503, 3967, 73, 23],36551,6) :=
  node (add c39 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : Covers (15783904479517418002960234712659620675006486282240,9853870470832602634727301004296571068480608387465,[24481, 8191, 5503, 3967, 1523, 73, 23],24481,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : Covers (22776479758695831353998005552195044490100038696960,14219504191948995272946830708663247667015826661655,[35327, 12241, 8191, 5503, 3967, 1523, 73],35327,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : Covers (644714667082649211786628327451173134343864320,402510946073796112688505412536112539049900265,[12241, 8191, 5503, 3967, 1523, 73, 23],12241,5) :=
  node (add c40 (add c41 (add c42 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : Covers (481245109279631473395377361235812783992340480,300444613534537626144504040057385856490396105,[9137, 8191, 6121, 5503, 3967, 73, 23],9137,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : Covers (52664161663343343553882398909587741736960,32882194761359048500000442164538235360665,[8191, 6121, 5503, 3967, 1523, 73, 23],8191,5) :=
  node (add c43 (add c44 (add c38 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : Covers (51005549150020274384338739373616838737920,31846471864468481473630021693478430120395,[7933, 6121, 5503, 1523, 73, 23],7933,5) :=
  node (add c35 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : Covers (6428730671794841742417285023143034880,4014429832909174520815583221162035815,[6121, 5503, 3967, 1523, 73, 23],6121,5) :=
  node (add c45 (add c46 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : Covers (6397227581276408999478291467002183680,3994754470225417743226224048374115365,[6091, 5503, 3967, 3061, 73, 23],6091,5) :=
  node (add c34 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : Covers (50419445744903708069969422174408506916311568220160,31477015314844414039062195786413721948276691826755,[94207, 12241, 6143, 6091, 3967, 73, 43],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : Covers (535192825926712254479125150458650081907179520,334126076776082605741210268731768572911531965,[12241, 6143, 6091, 3967, 73, 43, 23],12241,6) :=
  node (add c49 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : Covers (546865325710921148050121695081283400750858240,341414517975495770183554754489550924982205135,[12241, 6277, 6091, 3967, 23],12241,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : Covers (5987333462041650880418370181418494821078621376956143826370560,3737864953366737286163520619984343187640406997222341857769735,[1048447, 131071, 94207, 7933, 6121, 6091, 73, 43],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : Covers (8492102014011800692321189787930712702845091012799365120,5301598832964256723104821352288226599738488027174087705,[194911, 94207, 8191, 7933, 6121, 73, 43],194911,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : Covers (5710663248956219936914725557603710266106303199544606720,3565144402498874321890873472845401997087508474174032505,[131071, 94207, 8191, 7933, 6121, 6091, 73, 43],131071,5) :=
  node (add c52 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : Covers (3722664058548551870945022253526400877824971847909527047125168291840,2324046122958957011300641466243003184457444979075240191189513216505,[783487, 524287, 149503, 131071, 8191, 7933, 6091, 43, 23],783487,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : Covers (4824684524826933833067613386248151962716141426150347666205515448320,3012034515331272893214477406232482507777834415870994184534305073145,[1015423, 524287, 149503, 131071, 8191, 6121, 6091, 43, 23],1015423,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : Covers (4751398947461290882495995156947395337037672367553207001415680,2966285494154921538328831832874065791081977083315026530356615,[524287, 149503, 131071, 8191, 7933, 6121, 6091, 43, 23],524287,5) :=
  node (add c55 (add c56 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : Covers (13393021744875069489374875331537607430570693427305833374208541386807254376775680,8361199067618032713473310449669729009532228129153832944417869938771734851503745,[8123383, 524287, 262111, 194911, 131071, 6121, 73, 43, 23],8123383,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : Covers (178154239742732483219076117608816567495863292627236406932128575261887360265625293291520,111220821297687061098927318922439429782962776191365218111290750995356042474693144377205,[24948607, 4194271, 1048573, 262111, 7933, 6121, 73, 43, 23],24948607,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : Covers (7887575931772061306107769006657933501719665898769807981889815997230127450685440,4924175419065973022527462454169167810125195418605715673442205567674821469667315,[4632871, 1048573, 262111, 194911, 131071, 6121, 43, 23],4632871,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : Covers (1648699820773592567995662316534292535053211005081851771898083531051499520,1029275496134804023579007717556802259542881103741364028314049693184691015,[1015423, 524287, 262111, 194911, 131071, 6121, 73, 43, 23],1015423,5) :=
  node (add c58 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : Covers (1702524035149700079369291663283149955733649860986836671051955676140011520,1062877731554790328184717954410810879501111819993631524262645251222151765,[1048573, 262111, 194911, 131071, 7933, 6121, 73, 43, 23],1048573,5) :=
  node (add c60 (add c59 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : Covers (1623656542265686617605711817461762313135410434539514303284227604480,1013642094117233924757473208265720059071816478198114508253259669305,[524287, 262111, 194911, 131071, 7933, 6121, 73, 43, 23],524287,5) :=
  node (add c61 (add c62 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : Covers (1623452148246007480725291176554565359719221360807749304001358725120,1013514491528934505853258544862382693232307316445942366740033678315,[524221, 194911, 131071, 7933, 6121, 73, 43, 23],524221,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : Covers (2703618116546318565903764648478649411651169603254722622406917102805975040,1687858508704899335879836535602921730120062815575936571689207172815041895,[1015423, 524287, 429823, 194911, 131071, 8191, 6121, 43],1015423,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : Covers (4853327649961307672501312188833327856770527295722801636138570219520,3029920161281400841652805153253713930060166406804774090853957516185,[783487, 524287, 194911, 131071, 8191, 7933, 73, 43, 23],783487,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : Covers (3488329248409689889610318135723954397053816493800763675974597345280,2177754028264102068522880173834303797189629909405490121159227849405,[563131, 524287, 194911, 131071, 8191, 7933, 73, 43],563131,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : Covers (5078412878011281002819148632219173087704609947110225131601920,3170443016717595336735042048035663194932937375935130746673895,[429823, 194911, 131071, 8191, 7933, 6121, 43],429823,5) :=
  node (add c65 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : Covers (6194514338396130728870527932569902610851126367886683186135040,3867224550351698039218015299875701741139503791134727303521255,[524287, 194911, 131071, 8191, 7933, 6121, 73, 43, 23],524287,5) :=
  node (add c66 (add c67 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : Covers (8329154429927390210583705346795299210511519869519317969141760,5199883493127296591024921861066757100585945977630520425938165,[524221, 131071, 7933, 6121, 6091, 73, 43, 23],524221,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : Covers (9062574286387044682495107950110235857081742034059919360,5657751373112286854964612574551850019325249497536705145,[149503, 131071, 8191, 7933, 6121, 6091, 43, 23],149503,5) :=
  node (add c57 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : Covers (11815098454277287919751220574512295934393170104764334080,7376159527800037077436624024390651954253116692068899865,[194911, 131071, 8191, 7933, 6121, 73, 43, 23],194911,5) :=
  node (add c68 (add c69 (add c63 (add c64 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : Covers (15888601451155026325838490843183420784536932577265582080,9919258276809392586380404182714460314611482519072147865,[262111, 131071, 7933, 6121, 6091, 73, 43, 23],262111,5) :=
  node (add c70 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : Covers (46454750813799252670680241805880086643041957314560,29001756958712890978444149041172112185484527041255,[100447, 8191, 7933, 6121, 6091, 23],100447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : Covers (43568902961396941657369427166776353958940911861760,27200100727841203026534271294530460567841158411655,[94207, 8191, 7933, 6121, 6091, 73, 43],94207,5) :=
  node (add c53 (add c54 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : Covers (29350552580907093934095759656422963311504607150080,18323479067277232771162912088961400097836715278895,[63463, 8191, 6121, 6091, 73, 43, 23],63463,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : Covers (60617604120204440566774855188558405508091703459840,37843731384067790311663395213151910124380443854215,[131071, 8191, 7933, 6121, 6091, 73, 43, 23],131071,5) :=
  node (add c71 (add c72 (add c73 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : Covers (2217727042650791734014487707746484866898473568310394880,1384532252676301247335045580381813865436752111418050665,[131071, 24481, 7933, 6091, 73, 43, 23],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : Covers (16919914571005185958972837125751379904926098391040,10563223387906563979332160282456179211547574302615,[24481, 7933, 6091, 73, 43, 23],24481,5) :=
  node (add c78 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : Covers (17355317976761793554518662115099610006229237104640,10835059944190258898125480039735187132109437454065,[25111, 12241, 7933, 6091, 23],25111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : Covers (22823431859851125770325911822596747405452147425280,14248981901835646513193330705753458032880010873545,[33023, 12241, 7933, 6091, 73, 23],33023,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : Covers (18566154114675407058322289704525164192710346670080,11591024462617296196103093079025380587386237837145,[26863, 12241, 7933, 6091, 43],26863,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : Covers (462475617372165226492117730625598186554654720,288726960075591017934275279910521092571052665,[8191, 7933, 6121, 6091, 73, 43, 23],8191,5) :=
  node (add c74 (add c75 (add c76 (add c77 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : Covers (691116517073980310390198395790841430639902720,431486597275706220306856757585726858034703415,[12241, 7933, 6091, 73, 43, 23],12241,5) :=
  node (add c79 (add c80 (add c81 (add c82 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : Covers (51311801017304389065598680041134138063063256924160,32034607475131773588416701967074006439599135641005,[94207, 9343, 8191, 6121, 6091, 3967, 43],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : Covers (1617028470165779778856266499838884271619472553284730880,1009514637101261777541460802055012485689598629304539615,[95203, 12241, 8191, 6091, 73, 43, 23],95203,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : Covers (118579724475295752818802750265839246439175172117397988947929783053844480,74028899512342046868281195155358537914821097516875619557433365952431965,[1048447, 524287, 131071, 94207, 24481, 6091, 3967, 73, 43],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : Covers (215721595498525723803690186602161821681824967455051108843520,134674608816240371659978621703708931360702139109985025726685,[131071, 94207, 24481, 8191, 6091, 3967, 73, 43],131071,5) :=
  node (add c87 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : Covers (29704791881588183609544281251754383147364012313471407413986119028572160,18544569045997683445254998012677424092330413486619655413883326370050205,[524287, 194911, 131071, 126943, 24481, 8191, 73, 43, 23],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : Covers (851229096232625797991717190234543966015116901175960838039830783854941344636112236926177207260282880,531418134407582947433986135220368599235406929117133163873947141298733164767573691117852446031628055,[200548351, 16248703, 12474367, 524287, 524221, 131071, 73, 43, 23],200548351,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : Covers (262475757810499814856918175033723254393751900877215486452690847446049642287401533440,163862334468472645282432468427683654017276660454037808836322819782562238785057973655,[12534271, 524287, 524221, 131071, 126943, 6091, 73, 43, 23],12534271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : Covers (252513454693033783968165301903912165162140880362954546884361458729737784939658608640,157642916761608705906407774009493220639685000081894590680612589942840713737482132955,[12058531, 524287, 524221, 126943, 24481, 6091, 73, 43],12058531,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : Covers (261221329328663759208118721315372467221493048199521184262626518817677116322464399360,163079200827593220755629207624666712576466026866504981366697256221964689206611798935,[12474367, 524287, 524221, 131071, 126943, 24481, 73, 43, 23],12474367,5) :=
  node (add c90 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : Covers (299386411252601351321172293397840587042873261938073914235100497868150373234067374080,186905477091512539321700049820301134080359738406431017110245201425577396513352208415,[14296903, 524287, 524221, 131071, 126943, 6091, 43, 23],14296903,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : Covers (39941113277762098215566668447737101951306850663563067525380971733975040,24935091617752878987882244698860193207339327304405608007130511415301015,[524221, 131071, 126943, 24481, 6091, 73, 43, 23],524221,5) :=
  node (add c91 (add c92 (add c93 (add c94 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : Covers (76191219135713682782421700057870714985839683690427085329079992320,47565991476405712453110891587441543179955261815924215182395423715,[262111, 131071, 126943, 24481, 6091, 73, 43, 23],262111,5) :=
  node (add c95 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : Covers (56657394183327071398819506171711698813179039599364104106876600320,35371025880858543975446650427489951290667923268400046947346255715,[194911, 131071, 126943, 24481, 8191, 73, 43, 23],194911,5) :=
  node (add c89 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : Covers (290681918934324574160746932829747264474116727545580077711360,181472702314690007108098826784993926923918728385776313021565,[131071, 126943, 24481, 8191, 6091, 73, 43, 23],131071,5) :=
  node (add c96 (add c97 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : Covers (1342028777731951014893363358301418385722030570394613312922096042025934672762798704824632303429877760,837821962294251117271000679433534121823337899821728906486743492033844704024199626969725934151300215,[519962623, 67108351, 1048573, 1048447, 194911, 149503, 24481, 43, 23],519962623,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : Covers (2581010087624973242102423420152249992726459066401306015645647718759751994717987085211402240,1611311900575305616286578120892228289692541803762938757401305539675002185732491827532237705,[67108351, 1048573, 1048447, 194911, 149503, 24481, 3967, 43, 23],67108351,5) :=
  node (add c99 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : Covers (74498272907189218797857742161781545489281443125281302829716637358443559405507051520,46508927435197040234978810908071722268927523317271566472052667067966218169069851005,[2031103, 1048447, 524287, 194911, 149503, 131071, 24481, 43, 23],2031103,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : Covers (36678709168604472640424981764489433081359419864901700173756064366198658170880,22898359874017733337491407825241616141046280428551169720123827825554005960835,[1048447, 524287, 194911, 149503, 131071, 24481, 3967, 43, 23],1048447,5) :=
  node (add c101 (add c100 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : Covers (17489771446516262359821787721867291012458524639559602820280105765437440,10918778433007114919481422724575939465403630922010243292452435149355165,[262111, 194911, 149503, 131071, 24481, 3967, 43, 23],262111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : Covers (89731629897165194343199945215621875576970759314765652295805829120,56019303338483281700270496403876330558068199957982070239506416515,[262111, 149503, 131071, 24481, 6091, 3967, 43, 23],262111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : Covers (61326271987610017703810581677632137127655666093209640609300604696657920,38285873520460611427232034822712076429859981442293009163780713473509655,[524221, 194911, 131071, 24481, 3967, 73, 43, 23],524221,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : Covers (342340792856356039949334426564300282234200491830841977077760,213723587863474946493167003307287105684493210731262977286365,[149503, 131071, 24481, 8191, 6091, 3967, 43, 23],149503,5) :=
  node (add c104 (add c103 (add c102 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : Covers (446318015686657671089767977783209122236411642924156353249280,278637072393582505340559545839392099530245253920263795147005,[194911, 131071, 24481, 8191, 3967, 73, 43, 23],194911,5) :=
  node (add c105 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : Covers (1645825160968976774625321858231825421766853084221276160,1027493563154628954230749911908117976979668569782675235,[94207, 24481, 8191, 6091, 3967, 73, 43],94207,5) :=
  node (add c88 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : Covers (1754838716128267016151115935118783967026546138373160960,1095551773628212495521735501623390262227613328404050435,[100447, 24481, 8191, 6091, 3967, 23],100447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : Covers (2289843702217706816870013020148626673762578204133949440,1429560529644722490472880164995265015982911451484337955,[131071, 24481, 8191, 6091, 3967, 73, 43, 23],131071,5) :=
  node (add c106 (add c107 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : Covers (2217727042650791734014487707746484866898473568310394880,1384537405792967224695766621029777196511194149627120515,[126943, 24481, 8191, 6091, 73, 43, 23],126943,5) :=
  node (add c98 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : Covers (221272800676373579615973693568886842009394190945643470520320,138140357909587515736845846558630569641705461998726930314235,[131071, 94207, 25111, 12241, 8191, 6091, 3967],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : Covers (58115369770921877990652538149825348443613758778663155883174789120,36281272451870385105487555201368414969158213357003128095045620165,[194911, 131071, 126943, 25111, 12241, 8191, 23],194911,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : Covers (78151862386081284291813321291285409473262239066824808707779461120,48790066253993866484623487547577492373344903372397899082763428165,[262111, 131071, 126943, 25111, 12241, 6091, 23],262111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : Covers (457803202758081342880739051470139182975278538400106786324480,285807586490553910853592204385971774490584068101455992808155,[194911, 131071, 25111, 12241, 8191, 3967, 23],194911,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : Covers (1754838716128267016151115935118783967026546138373160960,1095552615660192523157590727672349750071005735647617885,[97927, 25111, 8191, 6091, 3967, 23],97927,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : Covers (2274796237850121804777870080750336082736478565779374080,1420167427673183284152420065384532297765311723021388965,[126943, 25111, 12241, 8191, 6091, 23],126943,5) :=
  node (add c113 (add c114 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : Covers (1688177495394695889404096172858328567576554801526210560,1053935332068783451235176710016941731135838301368929285,[94207, 25111, 12241, 8191, 6091, 3967],94207,5) :=
  node (add c112 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : Covers (246057444865505903713584119093090827855831603503417671024640,153613844001464519197543286628469803295826136926860837886555,[131071, 97927, 26863, 8191, 6091, 3967, 43],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : Covers (10002600845952837997570814833545527713917592918668273269943050286220763292216852480,6244577787080423694957843468470189513242806078955387794685336524493121149246884665,[783421, 524287, 194911, 131071, 126943, 26863, 8191, 43],783421,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : Covers (62169930452614102036512017555627116939679834972523376061070704640,38812624820779505200458452286820904436959781984356458524838138445,[194911, 131071, 126943, 26863, 12241, 8191, 43],194911,5) :=
  node (add c120 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : Covers (2433502952118734953948419156151522321066930558740725760,1519252821854355563784256310637756007919619641413068845,[126943, 26863, 12241, 8191, 6091, 43],126943,5) :=
  node (add c121 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : Covers (1884477204161520992823177123190692354504061173796700160,1176490832432801119890615202838791512304117057292519485,[94207, 28031, 12241, 8191, 6091, 3967, 43],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : Covers (281824443584066991760456220800869253719370747693076085473280,175944314751957414549034511016795570960139782317971933623715,[126943, 94207, 33023, 12241, 8191, 6091, 73],126943,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : Covers (76425691753541099823323885786071691103930422503447437873764106240,47712813515117507360858410075854771515531507295142140857898590845,[194911, 131071, 126943, 33023, 12241, 8191, 73, 23],194911,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126 : Covers (2307733106141282651376809996868537819651348346353745920,1440740473376071749123217657597228537158807789745182805,[97927, 33023, 8191, 6091, 3967, 73, 23],97927,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c127 : Covers (2220069035039600073736893597183555376539030971870085120,1386010372781149134249501831662994973808242930433123005,[94207, 33023, 12241, 8191, 6091, 3967, 73],94207,6) :=
  node (add c124 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c128 : Covers (2468737741453465161937982787347738132650279626331914240,1541260294429836377109163618990924281022596456661359445,[97927, 35327, 8191, 6091, 3967, 73, 43],97927,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129 : Covers (3200223060320528158617099164254056750992127858069995520,1997939338035544019722533696381640415879700817935431005,[126943, 35327, 12241, 8191, 6091, 73, 43],126943,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c130 : Covers (16984879523610140108149515774955718999406249246720,10603811193988233328166767875539767504066033941205,[23801, 12241, 8191, 6091, 73, 43, 23],23801,6) :=
  node (add c86 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131 : Covers (20003367061836797223411781623542505461362741739520,12488358958811989766053639356298274144215579068355,[28031, 12241, 8191, 6091, 3967, 43, 23],28031,6) :=
  node (add c123 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132 : Covers (17919682992895464179306387704423494475804122808320,11187441825647599979143553133174198638485869429755,[25111, 12241, 8191, 6091, 3967, 23],25111,5) :=
  node (add c116 (add c117 (add c118 (add c115 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c133 : Covers (19169893434260264005769624055894901067139294167040,11967992105546233851289604867048643941923695212915,[26863, 12241, 8191, 6091, 3967, 43],26863,5) :=
  node (add c122 (add c119 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c134 : Covers (23565610511204993989224838624995280406536928624640,14712392633043713675730060735009022406065822395715,[33023, 12241, 8191, 6091, 3967, 73, 23],33023,6) :=
  node (add c126 (add c127 (add c125 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135 : Covers (11690038499108533537169370953084807522404553195520,7298056013138996266908946034587493444985744380105,[16381, 12241, 6091, 3967, 73, 43, 23],16381,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c136 : Covers (25209722872451854034984711087204253458155784110080,15738869713458355480196101371337060065381319316035,[35327, 12241, 8191, 6091, 3967, 73, 43],35327,6) :=
  node (add c128 (add c129 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c137 : Covers (17470121019117025885543922578038228407002092011520,10906764498971721360734870146678250841016788240605,[24481, 8191, 6091, 3967, 73, 43, 23],24481,5) :=
  node (add c108 (add c109 (add c110 (add c111 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138 : Covers (544665007401753450509496858452935398937067520,340044874320716863804353200580360338824069715,[9343, 8191, 6121, 6091, 3967, 43, 23],9343,5) :=
  node (add c85 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c139 : Covers (922386459452626990674473275701974502651985920,575888905745125006526413431743876874795382115,[15823, 8191, 6121, 6091, 3967, 73],15823,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c140 : Covers (954912473379229989966457356076197314360770560,596197697340004596594146396094068576504022905,[16381, 6121, 6091, 3967, 73, 43, 23],16381,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141 : Covers (713590434568949672638833533944866775876239360,445519566152188283188385692850710789633462205,[12241, 8191, 6091, 3967, 73, 43, 23],12241,5) :=
  node (add c130 (add c131 (add c132 (add c133 (add c134 (add c135 (add c136 (add c137 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c142 : Covers (66487427661346856751647565729118090690560,41514451754452064925449053910433443880365,[9343, 6121, 6091, 3967, 43, 23],9343,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c143 : Covers (56454543136250637999526090164257591132160,35249293135830914166069500660544633447815,[7933, 6121, 6091, 73, 43, 23],7933,5) :=
  node (add c83 (add c84 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c144 : Covers (58290347538715052494595126118678874030080,36395683861791380049700652957332798761005,[8191, 6121, 6091, 3967, 73, 43, 23],8191,5) :=
  node (add c138 (add c139 (add c140 (add c141 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c145 : Covers (1708642220182907103502928451357672872921846577246508413417709192127447040,1066697909645658713615213591561119299587539603042130118207062535248762995,[1048573, 262111, 194911, 131071, 7933, 6143, 3061, 73, 43, 23],1048573,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c146 : Covers (3108008021018623823924687252675600638199214477255787853905920,1940321446593026314255140739286604862804108666125720484737745,[262111, 194911, 131071, 7933, 6143, 3061, 73, 43, 23],262111,6) :=
  node (add c145 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c147 : Covers (60835439352260059268582932093842346200868249927680,37979748716276496632012454957423980378054087011345,[131071, 8191, 7933, 6143, 6091, 3061, 73, 43, 23],131071,6) :=
  node (add c146 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c148 : Covers (464137568300323938511527497053850907904573440,289764697883410492267644673172738289767027695,[8191, 7933, 6143, 6091, 3061, 73, 43, 23],8191,6) :=
  node (add c147 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c149 : Covers (57893110390294267455247434506894667939840,36147657737887705966413699664472907066155,[7933, 6277, 6091, 3061, 23],7933,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c150 : Covers (649636293521660076697653211985071014788177910707709891823733032951480320,405564802787832050766043240277602220947406814656819061567894052022876915,[4194271, 524287, 194911, 16381, 9343, 7933, 3061, 43, 23],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c151 : Covers (295422637414530649930341366465258914828831584426656918405120,184431322523798360074459546851025121460196292313309851445395,[194911, 131071, 16381, 9343, 7933, 3061, 43, 23],194911,5) :=
  node (add c150 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c152 : Covers (705875885123409323152948068436064922438205440,440708379020788577121374602222512427363395695,[9343, 8191, 7933, 6091, 3061, 43, 23],9343,5) :=
  node (add c151 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c153 : Covers (7115520939784552306469131606284042240,4443374906823511176864931382899865555,[6121, 6091, 3967, 73, 43, 23],6121,5) :=
  node (add c142 (add c143 (add c144 (add c51 (add c50 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c154 : Covers (7141091253517851906394371870141972480,4459345213627974049907086012931526565,[6143, 6091, 3967, 3061, 73, 43, 23],6143,6) :=
  node (add c148 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c155 : Covers (43940797733884243194825633702014760131932528312320,27432313047303974748317193984945102490272243658315,[94207, 8191, 7933, 6143, 6121, 1523, 73, 43],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c156 : Covers (466423209641264470053770738175258578166743040,291191875840478677256649654324467422699717045,[8191, 7933, 6143, 6121, 1523, 73, 43, 23],8191,6) :=
  node (add c155 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c157 : Covers (1659873570090839347225538000160265166010430950337413120,1036265466829565862065259679666978941485159091146769655,[94207, 24481, 8191, 6143, 3967, 1523, 73, 43],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c158 : Covers (77124053670364708113218614504901125434802487955878334543471575040,48148431898014543035668628799744093960087454122662828464904807245,[262111, 131071, 126943, 24571, 12241, 1523, 73, 43, 23],262111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c159 : Covers (1665975547923866695532469558857039280255220542099947520,1040075110717260847057125754221532599617329522019822605,[94207, 24571, 12241, 8191, 3967, 1523, 73, 43],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c160 : Covers (2244879415290074450128161256788680307327601864983183360,1401490916596232166484154198925175547392684848405769645,[126943, 24571, 12241, 8191, 1523, 73, 43, 23],126943,6) :=
  node (add c158 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c161 : Covers (2317879023198423228566914168844576389920306841182535680,1447065343730530602658236964679593866320368951146519565,[131071, 24571, 12241, 8191, 3967, 1523, 73, 43, 23],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c162 : Covers (17684013543689142063651383734470950240480856637440,11040316650750590158450282401748623771241303958515,[24571, 12241, 8191, 3967, 1523, 73, 43, 23],24571,6) :=
  node (add c159 (add c160 (add c161 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c163 : Covers (18072641547660822704802765275111285301927204618240,11282951097513250151350984550498949636548792629615,[25111, 12241, 8191, 6143, 3967, 1523, 23],25111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c164 : Covers (719681488836445631761817667852472336011755520,449323049560481468334633608796899750569423465,[12241, 8191, 6143, 3967, 1523, 73, 43, 23],12241,6) :=
  node (add c162 (add c163 (add c157 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c165 : Covers (56936426958162166754610685812409494405120,35550222908128272159278434174638923537995,[7933, 6143, 6121, 1523, 73, 43, 23],7933,6) :=
  node (add c156 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c166 : Covers (735377667141146757194122935998994356360970240,459124333728006214673041699889002072981323635,[12241, 8191, 6277, 3967, 1523, 23],12241,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c167 : Covers (60070059397251001241147111256248517918720,37507093679275076764401740044849446367235,[8191, 6277, 6121, 3967, 1523, 23],8191,5) :=
  node (add c166 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c168 : Covers (11364413345686216110590808994662824238207530434560,7094842747431467627435120180968242630281136435055,[16381, 9137, 7933, 6121, 73, 43, 23],16381,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c169 : Covers (11620603885105275042390076520697026666864868065280,7254800896273634895822078127480167548945677762145,[16381, 9343, 7933, 6121, 1523, 43, 23],16381,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c170 : Covers (118141873032019904996133199214559357702382637042795576033280,73756525017656793917373325757161644595982280795760607686805,[126583, 63463, 12241, 8191, 1523, 73],126583,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c171 : Covers (933308103962743356159808500399413493825306808465489920,582673226402098179987623344028516029766890347011530835,[63463, 15823, 12241, 8191, 1523, 73],63463,5) :=
  node (add c170 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c172 : Covers (91025582789165613607352456058303653839456304439258230292480,56827665983335069858354442537295160457800800035613555564215,[94207, 63463, 16381, 12241, 1523, 73, 43],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c173 : Covers (556492592711562630503410734850649177296546350319534080,347420395543001035805835041320879310881066719508725865,[36551, 16381, 12241, 7933, 73, 43, 23],36551,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c174 : Covers (502779913047347458682004708571564850925835704556584960,313886452409414877990098508099351522071228318741940145,[33023, 16381, 12241, 7933, 1523, 73, 23],33023,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c175 : Covers (966219246658092875417718835537360456006457035912642560,603221267881739890436532768661513055906682094065340745,[63463, 16381, 12241, 1523, 73, 43, 23],63463,5) :=
  node (add c172 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c176 : Covers (831647640994046900255432890404931825086927588116398080,519211202203052826906943876843687589871155262822362365,[36551, 24481, 8191, 7933, 73, 43, 23],36551,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c177 : Covers (571359585265991074611907166334226526361975421120020480,356704672882297598874456723247567482948608240670086765,[25111, 24481, 8191, 7933, 1523, 23],25111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c178 : Covers (23337945644391433486312685496864084893471751536640,14570674109811592617722181416100955146791725855565,[25111, 12241, 8191, 7933, 1523, 23],25111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c179 : Covers (15224682444505434189740937153935466658364695511040,9505085922218298700605593316759577327051700897615,[16381, 12241, 7933, 1523, 73, 43, 23],16381,5) :=
  node (add c173 (add c174 (add c175 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c180 : Covers (14706102734821999183155938806243121987667131105280,9181306058681407749202265005255283074655946725045,[15823, 12241, 8191, 7933, 1523, 73],15823,5) :=
  node (add c171 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c181 : Covers (929354318429094993879925354287356040676638720,580250651499804572407398407713788982788089915,[12241, 8191, 7933, 1523, 73, 43, 23],12241,5) :=
  node (add c178 (add c179 (add c180 (add c176 (add c177 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c182 : Covers (709351964662756381540109664308205754295255040,442878999833565404787380387490395430617525045,[9343, 8191, 7933, 6121, 1523, 43, 23],9343,5) :=
  node (add c169 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c183 : Covers (693713426058247839738176595938397279831982080,433114141226510446702589596542838815107816155,[9137, 8191, 7933, 6121, 73, 43, 23],9137,6) :=
  node (add c168 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c184 : Covers (75915235944216222339480914416545992540160,47402226247839602353353354114352502474315,[8191, 7933, 6121, 1523, 73, 43, 23],8191,5) :=
  node (add c181 (add c182 (add c183 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c185 : Covers (17535057748662800305754056429627211283606829793280,10947683104917256425996887197180418257566039468235,[16381, 12241, 9137, 3967, 73, 43, 23],16381,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c186 : Covers (816997511102630175764245287679403098405601280,510095225195926774680738005861558433071010505,[9343, 9137, 8191, 6121, 3967, 43, 23],9343,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c187 : Covers (424018809937755917231523745320888049813374247486095360,264717415037912601948834681602611217344503189396388295,[24481, 15823, 9343, 8191, 3967, 1523],24481,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c188 : Covers (438970939357957370834607052315899142570948996607508480,274052706549709052172398465482675494616716598969995365,[24481, 16381, 9343, 3967, 1523, 43, 23],24481,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c189 : Covers (17319614816508288425435983388648315081013571092480,10813178180544610185402339839165524992627065454695,[15823, 12241, 9343, 8191, 3967, 1523],15823,5) :=
  node (add c187 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c190 : Covers (84507608250481179191113616854919864647680,52768065044078095094222043386341478551705,[8831, 8191, 6121, 3967, 1523, 73, 43],8831,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c191 : Covers (89406600033117769289149188846509422018560,55827429702957948416409982035849669811865,[9343, 8191, 6121, 3967, 1523, 43, 23],9343,5) :=
  node (add c189 (add c188 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c192 : Covers (7332770922515991362444715729522524160,4579061613878046241533602740184281085,[6277, 6121, 3967, 1523, 23],6277,5) :=
  node (add c167 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c193 : Covers (9266996575221706828549916310613524480,5787111005718422946325644501813270965,[7933, 6121, 1523, 73, 43, 23],7933,5) :=
  node (add c184 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c194 : Covers (1168010659846446537503140447518720,729498425024382068111136329486105,[6121, 3967, 1523, 73, 43, 23],6121,5) :=
  node (add c192 (add c193 (add c190 (add c191 (add c186 (add c185 (add c165 (add c164 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c195 : Covers (1172208019290520667497434647101440,732120376560166483320815303387215,[6143, 3967, 3061, 1523, 73, 43, 23],6143,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c196 : Covers (1162286987877254542056375629905920,725923036566494229188846819620955,[6091, 3967, 3061, 73, 43, 23],6091,5) :=
  node (add c153 (add c154 (add c149 (add c152 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c197 : Covers (1050103017281091431299785204695040,655845422791892586311972426264015,[5503, 3967, 3061, 1523, 73, 23],5503,5) :=
  node (add c47 (add c48 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c198 : Covers (1712189078749983902634407417031495801676806837617295360,1068935199178006981121831330084396997982125582932468035,[94207, 24481, 8191, 6091, 4127, 73, 31],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c199 : Covers (12161411019233877631410071394741452987017640017920,7592406646388867555717978392927296558471431070505,[16381, 12241, 6091, 4127, 73, 31, 23],16381,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c200 : Covers (838831950359992157117096263826923999409064765457409004011520,523680310836584770458540284677176412097209471848422845074145,[524287, 131071, 24571, 8191, 6121, 6091, 5503, 73, 31, 23],524287,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c201 : Covers (3099893386502236946896312734917955873212934461734256640,1935265127550232358559806558046252781971639818763343135,[253951, 24571, 8191, 6121, 6091, 5503, 73, 23],253951,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c202 : Covers (12206611432484236969570283891908533396913331896320,7620624165883309609175811704014761831895286172385,[24571, 8191, 6121, 6091, 5503, 73, 31, 23],24571,6) :=
  node (add c201 (add c200 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c203 : Covers (18174561382791099509961016230378479552445724753920,11346889813967909333537075609853746575059243467485,[24481, 6143, 6091, 5503, 73, 31, 23],24481,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c204 : Covers (496769145062845391892002437404709970572738560,310147090711949436700818513858400628053204435,[8191, 6143, 6121, 6091, 5503, 73, 31, 23],8191,6) :=
  node (add c202 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c205 : Covers (23916532846906974953475335453605073295892675154926306882628559593892709662720,14930975635730614675982393331630699616488944626851854248561777136833851204535,[1048573, 253951, 149503, 131071, 12241, 8831, 8191, 6091, 5503],1048573,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206 : Covers (171307974717192448734947375666234974458885825248240106209280,106947466133366057013412524240749513455572386761827021668035,[149503, 131071, 12241, 8831, 8191, 6091, 5503, 31],149503,6) :=
  node (add c205 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c207 : Covers (223338372003942466875976983129930913833277731504073306275840,139430229303228106048315074027201650917634224571643824005795,[194911, 131071, 12241, 8831, 8191, 5503, 73, 31],194911,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c208 : Covers (1145842082601083909025493469514093097568532114513592320,715353311527969719760891247939837417681065843239446845,[131071, 12241, 8831, 8191, 6091, 5503, 73, 31],131071,6) :=
  node (add c206 (add c207 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c209 : Covers (30147899582102138302098186940958540054672632112591267869375856640,18821213842006465754078287912613504455063730342233060585929465245,[391711, 131071, 63487, 9343, 8191, 6091, 5503, 23],391711,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c210 : Covers (76964452409173418996860415154395423307615370763702076702720,48048724294202781525354886415274282455850691816755364505795,[131071, 63487, 12241, 9343, 8191, 6091, 5503, 23],131071,5) :=
  node (add c209 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c211 : Covers (11670643878335581019290927238866863422782082548423275518436112984965120,7285941316327236740536117761086015677008123920185115618914558731799715,[524287, 194911, 131071, 94207, 12241, 9343, 8191, 5503, 31],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c212 : Covers (11360693295322712980656263981335288565882397304251992653752642809364480,7092444154844347835745045477235176174115082697429667454158278031940195,[391711, 253951, 131071, 94207, 9343, 8191, 6091, 5503],391711,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c213 : Covers (22259986645384943045217375257238127561153569313856650387642122240,13896856714599516563516008905591814553876262276549133621307716445,[194911, 131071, 94207, 12241, 9343, 8191, 5503, 31],194911,5) :=
  node (add c211 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c214 : Covers (29002668530253637827424903963461136155855315395627380968039383040,18106318573755518317701176319366002420445386260354361899865661245,[253951, 131071, 94207, 12241, 9343, 8191, 6091, 5503],253951,5) :=
  node (add c212 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c215 : Covers (169830220377997917520274164255051632394054941664555743313920,106025411529625291357478076047270674320606864039712320965795,[194911, 94207, 12241, 9343, 8191, 5503, 31],194911,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c216 : Covers (114205316478128299156631583777489982972590550165493404139520,71298473224187021581727090341703724027254810023801291980995,[131071, 94207, 12241, 9343, 8191, 6091, 5503, 31],131071,5) :=
  node (add c213 (add c214 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c217 : Covers (12719229792338647770469953353814884052406895598312686350576699739891470172160,7940565387873089697570427973738336870434872047837827996369545903684222668405,[1048447, 524287, 194911, 131071, 97927, 9343, 5503, 31, 23],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c218 : Covers (23138968794680459223548394236060794792466104107584855417385123840,14445609004538801347197471568969287036180334114828271870814278645,[194911, 131071, 97927, 9343, 8191, 5503, 31, 23],194911,5) :=
  node (add c217 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c219 : Covers (30147899582102138302098186940958540054672632112591267869375856640,18821292037451109177635665008189991391584015416239999127115231445,[253951, 131071, 97927, 9343, 8191, 6091, 5503, 23],253951,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c220 : Covers (2653427948189767892296470911444581569789661012211228733731587276100028362333576756586306600960,1656522414637743392264679754674817399819985773384114011926977684181256684925828731003773127035,[1048573, 783421, 262111, 253951, 194911, 131071, 9343, 5503, 23],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c221 : Covers (6160876930664032513821383655754084462884590055432707451060588936509930864640,3846222002034571429161027340277871778949492674593469089256752027164100853085,[391711, 262111, 253951, 194911, 131071, 9343, 5503, 23],391711,5) :=
  node (add c220 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c222 : Covers (60005181391907237774064228954294082990935708585178796697122242560,37461342145798739274379334631014116761720792312587483225924993885,[253951, 194911, 131071, 12241, 9343, 8191, 5503, 23],253951,5) :=
  node (add c221 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c223 : Covers (178072428542217456263968310591914259710531707444268609044480,111171187176898274938820618716052965555505284099973415779935,[146891, 131071, 9343, 8191, 6091, 5503, 31, 23],146891,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c224 : Covers (171307974717192448734947375666234974458885825248240106209280,106948088250162856334831136362228867770074457941271714109635,[141311, 131071, 12241, 9343, 8191, 6091, 5503, 31],141311,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c225 : Covers (1212267710577958338534217728616359364094244121152061440,756827764647924481001699346563458384485811139552276285,[131071, 12241, 9343, 8191, 6091, 5503, 31, 23],131071,5) :=
  node (add c223 (add c224 (add c222 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c226 : Covers (905723208324266847045737256835501402336281877870018560,565448287635535706991275048721073229147118946700153045,[97927, 9343, 8191, 6091, 5503, 31, 23],97927,5) :=
  node (add c218 (add c219 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c227 : Covers (587192172311198570227511712298549066983149496183029760,366585471188918841889929018740028552890041975850915645,[63487, 12241, 9343, 8191, 6091, 5503, 23],63487,5) :=
  node (add c210 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c228 : Covers (871317416977907555821468992443008292942737962078044160,543968331852103223304370076841587567251755232078806845,[94207, 12241, 9343, 8191, 6091, 5503, 31],94207,5) :=
  node (add c215 (add c216 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c229 : Covers (9248868641494433124803296879702448761705353707520,5774181662213033249168003193410124165420353392835,[12241, 9343, 8191, 6091, 5503, 31, 23],12241,5) :=
  node (add c225 (add c226 (add c227 (add c228 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c230 : Covers (37398775317442981723942483074413285630759266151795376783360,23348384279145949300880839533964896354099934832714859249815,[94207, 24481, 16381, 6091, 5503, 73, 31],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c231 : Covers (25203522496537661596569934245800257707685592406644710440960,15734699892047712837315930445644478380934989573222459787415,[63487, 24481, 16381, 6091, 5503, 73, 23],63487,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c232 : Covers (396980886097178389562908490514747002704221150558289920,247841288642520718215003551052096939230629728499101545,[24481, 16381, 6091, 5503, 73, 31, 23],24481,5) :=
  node (add c230 (add c231 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c233 : Covers (989818989885962449144188450310621656860590080,618022226502518810785401176646700649194086845,[12241, 8191, 6091, 5503, 73, 31, 23],12241,5) :=
  node (add c232 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c234 : Covers (714105646027840250844753503769270582698311680,445858531349051843643973351112410214282573395,[8831, 8191, 6121, 6091, 5503, 73, 31],8831,6) :=
  node (add c208 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c235 : Covers (60640764778179369127441703784754635079680,37864374400189163313492676578977002570285,[6143, 6121, 6091, 5503, 73, 31, 23],6143,6) :=
  node (add c204 (add c203 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c236 : Covers (9869916142281798360586214808716574720,6163824580854495086031690799117206995,[6121, 6091, 5503, 73, 31, 23],6121,5) :=
  node (add c235 (add c233 (add c234 (add c229 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c237 : Covers (878754794798467502128546534729127208115591273638789120,548612290685843063660933407000143231920461728888542185,[94207, 12241, 9343, 8191, 6143, 5503, 1523, 31],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c238 : Covers (998267871611843940830908377988913240274370560,623298397209813340117340244317957985223982185,[12241, 8191, 6143, 5503, 1523, 73, 31, 23],12241,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c239 : Covers (121281529556358738254883407569509270159360,75735975178860001548904471907584032389815,[9137, 8191, 6121, 5503, 73, 31, 23],9137,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c240 : Covers (1620143818496683906859194814300160,1011956096019454126749579838961945,[6121, 5503, 1523, 73, 31, 23],6121,5) :=
  node (add c238 (add c237 (add c239 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c241 : Covers (1216674336384257893024070096605530087154380852355399680,759569208101444980566764339594448417048828009120586915,[131071, 16381, 6277, 6143, 6121, 6091, 31, 23],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c242 : Covers (655470331882268171416757260240240818957934321320591360,409219434765315000132624743252770379866168972860653245,[63487, 12241, 9343, 8191, 6143, 6091, 43, 23],63487,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c243 : Covers (252759965113748887547647606558744577396171686847447040,157797674838780797931021883843480896396170595942502435,[24481, 9343, 8191, 6143, 6091, 43, 31, 23],24481,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c244 : Covers (41509223950965322106266662501680868799255661228773940920320,25914425891056945708072520252306487555853640532916320944665,[126583, 24571, 9343, 8191, 6121, 6091, 31],126583,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c245 : Covers (31981897732724728083251691140334649392363779767152012165120,19966455013089768249202795134934947746090734348447344575395,[94207, 24571, 16381, 9343, 6121, 6091, 43, 31],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c246 : Covers (10324318483528669534664145354086454431671092510720,6445720143735174132225884720537596356201568397635,[12241, 9343, 8191, 6143, 6091, 43, 31, 23],12241,6) :=
  node (add c242 (add c243 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c247 : Covers (289527090740664556151616367346692015074712705082327040,180753759076983622273141342418152104609603234900894985,[24571, 12241, 10663, 8191, 6091, 73, 23],24571,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c248 : Covers (926273156679960451930367358051058243038149231741411367018708168867840,578272689331526915847620257956929044617301516249011124889738569742305,[194911, 131071, 126583, 16381, 12241, 6143, 73, 31],194911,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c249 : Covers (36256892115507329863855602668477335503768311513756530114560,22635480571720448919467567976860194715647818293082256451905,[126583, 16381, 12241, 6143, 6091, 73, 31],126583,6) :=
  node (add c248 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c250 : Covers (286425552324996285974970001488950700750239457702051840,178819277246711240209724591587023492219712112156310535,[16381, 15823, 12241, 6143, 6091, 73, 31],16381,6) :=
  node (add c249 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c251 : Covers (588349704104687982211294453472500666570956327323435123861490506306294906880,367303826685799442879818515189731642768348725064895887720215986329380078765,[786271, 524287, 131071, 24481, 16381, 6091, 73, 43, 31, 23],786271,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c252 : Covers (1427226206376057575804062457173393608636207919703359932680110080,891013134023822516863068860353716056676392053434622420552674445,[131071, 24571, 24481, 16381, 6091, 73, 43, 31, 23],131071,6) :=
  node (add c251 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c253 : Covers (11128168199076104616227450806109387979804727292449983037440,6947341847407897661195818547917923666834084633674429882095,[25111, 24481, 16381, 6143, 6091, 31, 23],25111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c254 : Covers (11169077239919044303159093260669875069020576710647863050240,6972882502048913583319409237404162510427690598178767886645,[25111, 24571, 16381, 12241, 6091, 31, 23],25111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c255 : Covers (444770517677566275213407664091664346488554344960491520,277682390269161466421863296459884612736557309473090195,[24571, 16381, 12241, 6091, 73, 43, 31, 23],24571,6) :=
  node (add c254 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c256 : Covers (454544898254885410351582828449856546842771313309777920,283785051566843579151007660958209373262288494492644495,[25111, 16381, 12241, 6143, 6091, 31, 23],25111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c257 : Covers (838284179517773843057068303314253930269058421560781781105377280,523343032770080606243261672679390885704373610986614859759703045,[50221, 24571, 24481, 8191, 6091, 31, 23],50221,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c258 : Covers (17484162637345640701682944786286820946785463173120,10916261354417388450627226151457389183792937681235,[15823, 12241, 8191, 6143, 6091, 73, 31],15823,6) :=
  node (add c250 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c259 : Covers (1104914221268051106021419665463019523937402880,689898334981823197284157628228363090677680445,[12241, 8191, 6143, 6091, 73, 43, 31, 23],12241,6) :=
  node (add c258 (add c255 (add c256 (add c253 (add c252 (add c257 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c260 : Covers (843352269525295665305027393733577391902556160,526568102584361909339587020712163741214081235,[9343, 8191, 6143, 6121, 6091, 43, 31, 23],9343,6) :=
  node (add c246 (add c245 (add c244 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c261 : Covers (90256021995429758701308582377309224304640,56359638508440748083012631993167477385645,[8191, 6143, 6121, 6091, 73, 43, 31, 23],8191,6) :=
  node (add c259 (add c260 (add c247 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c262 : Covers (3027444244646719346295930051636714507356969327175963997101655892951040,1890022424739779155684538780677446139610309965998465406989496627734965,[391711, 253951, 131071, 16381, 12553, 6091, 23],391711,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c263 : Covers (4052091046833743139425906214036102482520756919896331519362268617768960,2529707327594947791091850327677895704225489151806912322692756186232405,[524287, 253951, 131071, 16381, 12553, 12241, 6091, 23],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c264 : Covers (5931932735410507999659352425051768994387583001748341534511595520,3703289056713776037922051041515505208660520964865514645815768715,[194911, 131071, 16381, 12553, 12241, 31, 23],194911,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c265 : Covers (7728750318210111883975803783485608067552102889816916502689873920,4825043015743186062389207299967185347387002065294223054725286315,[253951, 131071, 16381, 12553, 12241, 6091, 23],253951,5) :=
  node (add c262 (add c263 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c266 : Covers (30433902147689767688286777751250661808342139025551744040960,18999897680037432663739096518490517254852322161732866004565,[131071, 16381, 12553, 12241, 6091, 31, 23],131071,5) :=
  node (add c264 (add c265 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c267 : Covers (22030245242274264120761109449481213922051260221136662691840,13753657285819857244898427227095095774868834442609933817305,[63487, 24481, 12553, 8191, 6091, 23],63487,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c268 : Covers (346998570474330017023076950754177386625051351769415680,216637379082644592513403172729772957847572486376895015,[24481, 12553, 8191, 6091, 31, 23],24481,5) :=
  node (add c267 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c269 : Covers (1129012285338675918555089951135552827356610560,704947395194677553207334760278273664363307855,[12241, 8191, 6277, 6091, 31, 23],12241,5) :=
  node (add c268 (add c266 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c270 : Covers (11257873099790176255043651266192343040,7030769924409170571510253161195476705,[6277, 6121, 6091, 31, 23],6277,5) :=
  node (add c269 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c271 : Covers (14690107746651978955291110412973506560,9174611510408716927073519777497554515,[8191, 6121, 6091, 73, 43, 31, 23],8191,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c272 : Covers (14294603199932835700358739620951806683492573511680,8924751958051451410278100270691935489027621625995,[12553, 12241, 8191, 6143, 1523, 31, 23],12553,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c273 : Covers (292915067509388745477917245440,182990430190696805946268419365,[6091, 3061, 73, 43, 31, 23],6091,5) :=
  node (add c270 (add c271 (add c261 (add c241 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c274 : Covers (198482173125206293718457384960,123986456312100758190814277905,[4127, 3061, 1523, 73, 31, 23],4127,6) :=
  node (add c199 (add c198 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c275 : Covers (190789065639733181558827253760,119179615262927964076316995505,[3967, 3061, 1523, 73, 43, 23],3967,5) :=
  node (add c194 (add c195 (add c196 (add c197 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c276 : Covers (101842726551855044476627216552271743549440,63598186424419497521376923264699006442835,[7933, 6143, 6091, 5503, 1531, 73, 23],7933,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c277 : Covers (34671745035770394449018880,21661013956885733033925805,[2207, 1531, 1523, 73, 43, 31],2207,6) :=
  node (add c20 (add c10 (add c11 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c278 : Covers (48081921784206950997688320,30042756557329963215608015,[3061, 1523, 73, 43, 31, 23],3061,5) :=
  node (add c273 (add c274 (add c275 (add c240 (add c236 (add c272 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c279 : Covers (32410544272567977419735040,20247699045335417874485245,[2063, 1531, 1523, 73, 31, 23],2063,6) :=
  node (add c4 (add c2 (add c1 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c280 : Covers (10249858405871124480,6410638070389338665,[1523, 383, 73, 43, 31, 23],1523,5) :=
  node (add c277 (add c278 (add c279 (add c28 (add c29 (add c276 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c281 : Covers (3752900912385884160,2344534080897479735,[557, 383, 127, 73, 43, 23],557,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c282 : Covers (13881697998502625280,8683615455819570365,[2063, 383, 127, 73, 31, 23],2063,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c283 : Covers (14850188556537692160,9289742758600965485,[2207, 383, 127, 73, 43, 31],2207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem full : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro p prime high residue far T allowed balance st listed seen
  have whole : Closed [(10249858405871124480,6410638070389338665,[1523, 383, 73, 43, 31, 23],1523,5),
   (3752900912385884160,2344534080897479735,[557, 383, 127, 73, 43, 23],557,6),
   (13881697998502625280,8683615455819570365,[2063, 383, 127, 73, 31, 23],2063,5),
   (14850188556537692160,9289742758600965485,[2207, 383, 127, 73, 43, 31],2207,5)] := (add c280 (add c281 (add c282 (add c283 empty))))
  exact False.elim (whole st listed p prime high residue far T allowed balance seen)

end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := WindowCover.full
