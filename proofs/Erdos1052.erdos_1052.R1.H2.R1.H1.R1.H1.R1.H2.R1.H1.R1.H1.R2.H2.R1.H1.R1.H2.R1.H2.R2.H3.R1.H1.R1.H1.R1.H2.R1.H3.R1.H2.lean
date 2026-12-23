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
    (sel (Nat.beq g r) (sel (fermatF 2 r) (fermatF 3 r) false) false))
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
  have hg : Nat.gcd r wheel = 1 ∨ Nat.gcd r wheel = r :=
    (Nat.dvd_prime hr).mp (Nat.gcd_dvd_left r wheel)
  dsimp only [keep]
  rcases hg with h | h
  · rw [h, ok]
    rfl
  · rw [h, ok, ok2, TernaryCheck.beq_false hr.ne_one]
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

private def HasWindow (T : Finset ℕ) : Prop :=
  T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,991,1531} ∨
  T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,1471,1531}

private def Covers (st : State) : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, Allowed T → Balance p T →
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → HasWindow T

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
  by_contra bad
  refine SharpCheck.sieve_sound (C := cfg) profile (by change (2:ℕ) ≤ 8; decide) cuts frontier
    (fun s mem inv' ↦ bad (covered s mem p prime high residue far T allowed balance inv'))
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
private theorem c0 : Covers (335381510916930916497657692160,209422359462172318494699476755,[7927, 6143, 1031, 383, 127, 73, 23],7927,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : Covers (45254821011718319992995840,28263831625412155964354845,[6143, 1103, 991, 383, 127, 73, 43],6143,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : Covers (2556604534595707943424057153835573844540826876641280,1596075804164180462530289524171109202327670455054455,[2029567, 524287, 149503, 131071, 8191, 1523, 1471, 383, 43],2029567,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : Covers (2519050802024106537247576476234141724217180160,1572633465620776358659462735450486548007341065,[1048447, 149503, 131071, 1523, 1471, 991, 383, 43],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : Covers (2463837010296615675501199118906330803609037749731010528432619520,1538161507955679428466051323161074196180960095073341969195103055,[2029567, 1048573, 524221, 131071, 1523, 1471, 383, 73, 43],2029567,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : Covers (1213971155584151738449364159715925164177321355939298672640,757876684019635433797480607026559949083208435628556223665,[1048573, 524221, 131071, 1523, 1471, 991, 383, 73, 43],1048573,5) :=
  node (add c4 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : Covers (1816218122710880256828542491144385124899270884948684308480,1133857091456132687540278320577809434005469955773897727035,[1568767, 524287, 524221, 131071, 1523, 1471, 991, 73, 43],1568767,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : Covers (2208204880034449207327227090118682849543454720,1378576230982388827356591766526272506626681915,[524221, 131071, 1523, 1471, 991, 383, 73, 43],524221,5) :=
  node (add c5 (add c6 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : Covers (1436005883811178990150510707161888394879959040,896493602641995071567800990391659007034353345,[340903, 262111, 131071, 1523, 1471, 383, 73],340903,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : Covers (4212346830225456404590473292076034293760,2629761552822929312935940693955931766615,[262111, 131071, 1523, 1471, 991, 383, 73, 43],262111,5) :=
  node (add c7 (add c8 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : Covers (2402647343525006998198839118615459921920,1499964676918124004989725503960130123895,[149503, 131071, 8191, 1523, 1471, 991, 383, 43],149503,5) :=
  node (add c3 (add c2 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : Covers (3057821298073564129128916395395446210560,1908990314855811405479489116365543961015,[190271, 131071, 8191, 1523, 1471, 383, 73, 43],190271,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : Covers (16070789701446161963551738539540480,10033007210009993143881564276035465,[131071, 8191, 1523, 1471, 991, 383, 73, 43],131071,5) :=
  node (add c9 (add c10 (add c11 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : Covers (18330744503212028489676201771663360,11443909613248727826824587467556745,[149503, 8191, 1523, 1471, 991, 383, 43],149503,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : Covers (118659083501496512486634946560,74079227307049256984353598255,[7927, 1523, 1471, 383, 73, 43],7927,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : Covers (5298556381862052226970075185991198827194073051819262607360,3307862811061992068970545486250121743518141038534101649865,[4194271, 786431, 524287, 195967, 7927, 1471, 127, 73, 43],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : Covers (33226886976121219778930707665875501399646207729802157685378908160,20743385066551632287609324741039019234344862193909708400203009565,[4703207, 4194271, 1048573, 7927, 1471, 127, 73, 43],4703207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : Covers (7064728367557041869917449465529804635399116460467442155520,4410476737798619598841667981238975710476885706691138280795,[4194271, 1048573, 195967, 7927, 1471, 127, 73, 43],4194271,4) :=
  node (add c16 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : Covers (1684375349895534164192844304215321427746964541276160,1051547870368562164638781800517652700666429447856645,[1048573, 195967, 131071, 7927, 1471, 127, 73, 43],1048573,4) :=
  node (add c17 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : Covers (1263283921944511998022559143992377897092528346234880,788662156322753601035923879560982526765233109289815,[786431, 524287, 195967, 131071, 7927, 1471, 127, 73, 43],786431,5) :=
  node (add c15 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : Covers (1859094671619549312356853033480868810242793962209280,1160624452317790086322280249246262009647383752596965,[1157341, 524287, 195967, 131071, 1471, 127, 43],1157341,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : Covers (1606348574249918617277220591217521536626851840,1002837065582045470023338194401012328818717865,[524287, 195967, 131071, 7927, 1471, 127, 73, 43],524287,4) :=
  node (add c18 (add c19 (add c20 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : Covers (3049858221776497555875976508949103902720,1904018019853719008265825047337831218135,[195071, 131071, 7927, 1531, 1471, 73, 43],195071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : Covers (2337424148973063743610984621031859159040,1459245126247317914465838807675911748055,[149503, 131071, 7927, 1531, 1471, 127, 43],149503,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : Covers (15634525825215805220000699787509760,9760641099157327374473012633030185,[131071, 7927, 1531, 1471, 127, 73, 43],131071,4) :=
  node (add c22 (add c23 (add c21 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : Covers (2457891743836875651367802757756884090880,1534453637320395202585995675804206177195,[282427, 8191, 1531, 991, 127, 73, 43],282427,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : Covers (4562731551378573871940185010901331476480,2848502778239325700369312830856680997295,[524287, 70607, 8191, 1531, 991, 127, 73, 43],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : Covers (2396097921270213533853048559024126033920,1495876565884745587921835848361064578935,[262111, 74167, 1531, 1471, 991, 43],262111,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : Covers (4792780898802487918282059283488130990080,2992124089023412256848341166260391455895,[524287, 74167, 8191, 1531, 1471, 991, 43],524287,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : Covers (3116375311899878199184469486195064176640,1945545242053204272843633446188187440255,[340903, 74167, 8191, 1531, 1471],340903,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : Covers (7242398642571296294560882215905235409781056089553958338560,4521393981151215125966016366212091835016581348463858333665,[4194271, 2029567, 524287, 100447, 8191, 1531, 1471, 127],4194271,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : Covers (2667640922289823855898293409345492242834474590535680,1665395841486556981482592534083808990318238591230015,[3135487, 524287, 131071, 100447, 8191, 1471, 991, 127],3135487,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : Covers (850789708743845888071743029903317200650895360,531144234208771071760971273069800318202001345,[524287, 131071, 100447, 8191, 1531, 1471, 991, 127],524287,4) :=
  node (add c31 (add c30 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : Covers (1701371705156455485643468544418474411750850560,1062159807364064727667432242905532531262330945,[1048447, 131071, 100447, 1531, 1471, 991, 127],1048447,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : Covers (1622752587783519531386838969999918366720,1013079161239494917403962472977205839935,[131071, 100447, 8191, 1531, 1471, 991, 127],131071,4) :=
  node (add c32 (add c33 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : Covers (1110105750107552340257993473949191278931476480,693035698110487749541630690437218026466782505,[524287, 131071, 131063, 8191, 1531, 1471, 991, 73],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : Covers (4029110582040935547591828006014140774845493049820897607680,2515354170551599846244085668014612786492424882359388385985,[4194271, 2029567, 195967, 149503, 8191, 1471, 127, 43],4194271,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : Covers (1617241624155133976799862936392007216095476707397402754718942242180956160,1009636019173336594737071340382268399806526646773850857337045987320910115,[24100861, 16777183, 262111, 149503, 131071, 1531, 991, 127, 43],24100861,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : Covers (2806016959482904655661502047084315239686172642067181731840,1751782749587713605914778468031987239354364838380516608065,[8454143, 524287, 262111, 149503, 131071, 1531, 1471, 991, 127],8454143,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : Covers (3712126602649259284052195416455292035834832557734709166080,2317462662720300166223688617916113478009375327195455774785,[11184127, 524287, 262111, 149503, 131071, 1531, 1471, 991],11184127,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : Covers (497865359192409897855093676027575690635179500503040,310815158321189160691096452442637739834161256724415,[786431, 262111, 149503, 131071, 1531, 1471, 991, 127, 43],786431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : Covers (331910239461606598570062450685050460423453000335360,207209973806654749738060790790028893449562520811455,[524287, 262111, 149503, 131071, 1531, 1471, 991, 127, 43],524287,4) :=
  node (add c38 (add c39 (add c37 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : Covers (481820870077810750756247883733718270917444223631360,300798641458944134632160387497707783005962746123455,[761087, 262111, 149503, 131071, 1531, 1471, 127, 43],761087,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : Covers (331868456937870663291159206434285206726271398051840,207183889127325986649365644787568138353655753856765,[524221, 149503, 131071, 1531, 1471, 991, 127, 43],524221,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : Covers (1177298670400242340365473879638107622443461637250618490880,734982303388422355003454160457155522493010751502448722945,[2727223, 524287, 149503, 131071, 8191, 1531, 1471, 127],2727223,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : Covers (452652505264057412154772181481113785334842441551713402880,282588772099277614647953958804630548248919784973644313195,[1048573, 340903, 149503, 131071, 8191, 1531, 1471, 127],1048573,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : Covers (431683891898957452840497839428703921072659098501120,269498425097039132848122122927665072673929030190215,[524287, 340903, 149503, 131071, 8191, 1531, 1471, 127],524287,4) :=
  node (add c44 (add c45 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : Covers (1470980031559486468757167418379704530051624324028705242601226240,918326244594246664575687870993399247143822743181027812619899165,[2096893, 528383, 524287, 149503, 131071, 1531, 1471, 991, 127],2096893,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : Covers (701504239870726163915375511771078809921543160516795432960,437946163487715712998082339439064962849235866198717727905,[1048447, 528383, 524287, 149503, 131071, 1531, 1471, 991, 127],1048447,5) :=
  node (add c47 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : Covers (3051174288904782481056567441600679434189771907449543657713798731530240,1904833805402792334134301490665429369081237582983072243365839262352995,[3135487, 1048573, 1048447, 699007, 149503, 131071, 1471, 991],3135487,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : Covers (973109860061586101128936689153547847795868428598528732278292480,607508117687234019510940881166284334484958025015913713999081885,[1048573, 1048447, 699007, 149503, 131071, 1531, 1471, 991],1048573,4) :=
  node (add c49 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : Covers (673675521284107425924012756264289050331886045302483845120,420572853678771845188926588060932405182564592610896170145,[761087, 699007, 524287, 149503, 131071, 8191, 1531, 1471],761087,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : Covers (696108712204768924466386541286207858264229374762606919680,434577820789804872483399040550353812823145652378216532385,[786431, 699007, 524287, 149503, 131071, 8191, 1531, 1471, 991],786431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : Covers (6763716153051801694358380378790640471978877646128925711339907206467666575360,4222554726395091116731198536263197744608141115876356246917843591859825229235,[3044347, 2096893, 1048573, 149503, 131071, 1531, 1471, 127, 43],3044347,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : Covers (3225588014011104850487616626682436247124975151881270923251202591293440,2013719692132641539998082179807552290273343044149776000452976662070895,[3044347, 1048573, 1048447, 149503, 131071, 1531, 1471, 127, 43],3044347,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : Covers (1059533277408201969843006327358907801317383936357233444813537280,661461946398568080444864589945742811273926081405889670413056285,[1048573, 1048447, 761087, 149503, 131071, 1531, 1471, 127, 43],1048573,5) :=
  node (add c54 (add c53 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : Covers (2277776625381186447561667612873606951541659236522065087488697114296320,1422005256844170374516701719081495910792405217050763668405599890830505,[2096893, 1048573, 780287, 149503, 131071, 1531, 1471, 991, 43],2096893,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : Covers (9319682164132841452905149674897908048377028925221348279677017673087393464320,5818232413651125706411285861133195900771096384143045692121205583786660490685,[4194271, 2029567, 1048573, 1048447, 786431, 149503, 1531, 1471, 127, 43],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : Covers (2295711874399935947148767357856863699191593561219089222035852209684480,1433202162980054456631398766913943088402577548069427175523729509457065,[2096893, 1048573, 786431, 149503, 131071, 1531, 1471, 991, 127, 43],2096893,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : Covers (1094815414799191540988131664193260936981837690040168564570193920,683488457913710645527167464870140292519731597210457174268658205,[1048573, 1048447, 786431, 149503, 131071, 1531, 1471, 991, 127, 43],1048573,5) :=
  node (add c58 (add c57 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : Covers (988072186428008216277915126053506339514769620336640,616850299421516894402990489766470217515017647776735,[780287, 524287, 149503, 131071, 8191, 1531, 1471, 991, 43],780287,5) :=
  node (add c56 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : Covers (963759386565114313318320757794315730766866824560640,601671876932236508631425133168812909144779083200735,[761087, 524287, 149503, 131071, 8191, 1531, 1471, 127, 43],761087,5) :=
  node (add c55 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : Covers (885148000341757360415632300422932762481981118218240,552594977550229927970030480169720945414341057738335,[699007, 524287, 149503, 131071, 8191, 1531, 1471, 991],699007,4) :=
  node (add c51 (add c52 (add c50 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : Covers (995852282384134265224985323896447334314098514984960,621707394618086617849891403877720556193493988441055,[786431, 524287, 149503, 131071, 8191, 1531, 1471, 991, 127, 43],786431,5) :=
  node (add c59 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : Covers (1327640957846426394280249802740201841693812001341440,828842266855132949012519970247083957752682933021535,[1048447, 524287, 149503, 131071, 1531, 1471, 991, 127, 43],1048447,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : Covers (474801406090173623900502849605155649790935040,296416433593206710189627422579505063875897145,[196583, 149503, 131071, 1531, 1471, 991, 127, 43],196583,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : Covers (633068541453564831867337132806874199721246720,395222414072168010532515188799319634951014465,[262111, 149503, 131071, 1531, 1471, 991, 127, 43],262111,4) :=
  node (add c40 (add c41 (add c42 (add c43 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : Covers (473313606136202054737586692871358515333038080,295487601888057153343527757337297064611731105,[195967, 149503, 131071, 8191, 1471, 991, 127, 43],195967,4) :=
  node (add c36 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : Covers (1266291659525724112478873346832844205619937280,790542837983353425602362322794651477616591905,[524287, 149503, 131071, 8191, 1531, 1471, 991, 127, 43],524287,4) :=
  node (add c60 (add c61 (add c62 (add c63 (add c64 (add c48 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : Covers (823371681020655542069430998666198579926794240,514028433085388599847263279325379177194797945,[340903, 149503, 131071, 8191, 1531, 1471, 127],340903,4) :=
  node (add c46 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : Covers (471149533475879772318799555804017228848824320,294136573953294161567382789712267247500216865,[195071, 149503, 131071, 8191, 1531, 1471, 991, 43],195071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : Covers (1324639095465513056742518796497799706798518262954815651840,826965770020714489464372774026582188372404231919825001345,[4194271, 524287, 195967, 190271, 8191, 1471, 127, 73, 43],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : Covers (5825102081563121759890605387732058854162379194822166152272124019998720,3636583064480381453512559013426502544347816545687351471778124608545635,[4194271, 3135487, 1048573, 262111, 190271, 1471, 127, 73, 43],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : Covers (442936843415645220965244377808832790977743043813724651520,276523483814081772883351893171162682242725750630055594755,[1048573, 262111, 190271, 131071, 1531, 1471, 127, 73, 43],1048573,5) :=
  node (add c72 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : Covers (805698961361921337817462883490940494765096960,502995685356986010528432188571703218408757505,[262111, 190271, 131071, 1531, 1471, 127, 73, 43],262111,5) :=
  node (add c73 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : Covers (602380715343719481478957721706570576235069440,376064169273141827413673102990072772992773985,[195967, 190271, 131071, 8191, 1471, 127, 73, 43],195967,5) :=
  node (add c71 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : Covers (1358055823403593608123510693483112514739954142444089507840,847827781026592576768423256314096284078988736722002737345,[4194271, 524287, 195967, 195071, 8191, 1471, 991, 73, 43],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : Covers (48260825038298265517263935545509076524484574200967325925150662846472236564480,30128995971809442468755024086658655911282597806242530018186536085758110975005,[12484543, 4194271, 2029567, 1048573, 262111, 1531, 1471, 73, 43],12484543,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : Covers (921648809800285275137409613524529388817176437790196215693967360,575381007279139167350732244273590555371260610983668644894369085,[2029567, 1048573, 262111, 195071, 131071, 1531, 1471, 73, 43],2029567,5) :=
  node (add c77 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : Covers (340583772399804610961144402656618065090930798543356559360,212624880759752088073150315902950200300103882751064593985,[786431, 524287, 262111, 195071, 131071, 1531, 1471, 991, 73, 43],786431,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : Covers (433074661763260664572581485311658306237450661396480,270366860868597611326550346950908853160803532351935,[524287, 262111, 195071, 131071, 1531, 1471, 991, 73, 43],524287,5) :=
  node (add c79 (add c78 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : Covers (617576999787304735804864828712286281992765440,385551206249407683858352696277291262990541985,[195967, 195071, 131071, 8191, 1471, 991, 73, 43],195967,5) :=
  node (add c76 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : Covers (1074330857770101923042647981136375544356536320,670702530854898159640980416187508220400703865,[340903, 195071, 131071, 8191, 1531, 1471, 73],340903,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : Covers (1026313881522411228688515783940710714109311218255155691520,640722841384765382189567002411803761623143155828371910345,[3145327, 524287, 195967, 131071, 1471, 991, 127, 73, 43],3145327,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : Covers (1368582092704088981808523141033486049241506444483210772480,854399314493444174269199158234663224226562855734688724185,[4194271, 524287, 196583, 195967, 1471, 991, 127, 73, 43],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : Covers (326297887381669329458967644691018143134614646947840,203706273269763487926554854999751619346142119985735,[524287, 196583, 195967, 131071, 1471, 991, 127, 73, 43],524287,5) :=
  node (add c83 (add c84 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : Covers (342105062237986918455277873270429826060627918904581160960,213574619954948145187077491592681123270517015127664789635,[786431, 524221, 195967, 131071, 1471, 991, 127, 73, 43],786431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : Covers (331080192068208043153496457432613239869220964486757744640,206691835364643076094402747149843912646612332795209003395,[761087, 524221, 195967, 131071, 1471, 127, 73, 43],761087,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : Covers (21399853661228528712251998669629850926727717983803464081774685013934080,13359824303731197338541506123587385698911263064250379447449124646255745,[16777183, 4194271, 699007, 262111, 195967, 1471, 991, 73],16777183,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : Covers (12147440616332800877382900553562254624513532665137986777178410487644160,7583587975474510162585659804851857504059683739785369158658853570091205,[12050431, 3044347, 524287, 262111, 195967, 131071, 127, 73, 43],12050431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : Covers (1388815210362626233315580347150525106993492875758450560540344320,867030717385202208261573193676502725035379325387910380965507615,[4194271, 761087, 524287, 262111, 195967, 1471, 127, 73, 43],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : Covers (694412903131318696176651384599620155579232241347863493340037120,433518574292153459745692705261357656551427796964957118780343615,[2029567, 786431, 524287, 262111, 195967, 131071, 1471, 127, 73, 43],2029567,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : Covers (1435062336439282808188853961132328667569461861530427218963988480,895902615737704044143911626760417290733251780997625434165982495,[4194271, 786431, 524287, 262111, 195967, 1471, 991, 127, 73, 43],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : Covers (274071083372552308897204592310002675826657450526163506967620707642274598843251707378149621760,171101228308482097327798279472930707853163612097949647960308375521634392338866039490470604915,[174542761, 33554167, 12050431, 1048573, 262111, 195967, 127, 73],174542761,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : Covers (316125176294169450199455032923224128484956384960235527226177691065312401190642598370303016960,197355391669932312764326478957703976227744398169473926068802885856729512599245509467362178515,[201325001, 12050431, 2029567, 1048573, 262111, 195967, 127, 73, 43],201325001,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : Covers (1570223137482792376673886897183411568946396359455819239113568671740593854262783508480,980282581346825935266363063163248047011033657809215290001676870011437439899704803515,[33554167, 12050431, 2029567, 1048573, 262111, 195967, 127, 73, 43],33554167,4) :=
  node (add c93 (add c94 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : Covers (46796664351289901650188045109132539628054444963612843540437917332374143631360,29214928248608464494629327652903678014448508222815225602282925694785909598045,[12050431, 4194271, 2029567, 1048573, 262111, 195967, 127, 73, 43],12050431,4) :=
  node (add c95 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : Covers (32830834541489584298432401463375105979709168730420431362156309100618705797120,20496128408060716653870643130648360972325699773921429019340551411156533249885,[8454143, 4194271, 2029567, 1048573, 262111, 195967, 1471, 127, 73],8454143,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : Covers (43432458195512262561467864435923317285656921132952028989519283914360162877440,27114670656039160772168665037349008818082934205798098065503526878171316092765,[11184127, 4194271, 2029567, 1048573, 262111, 195967, 1471, 73],11184127,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : Covers (5535056549866752715792627541408549762892138327263303166828265561128960,3455509214633128830923456531575246868102554493450525101032892622782435,[5978143, 2029567, 1048573, 262111, 195967, 131071, 73, 43],5978143,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : Covers (3883401387708747839927070258488039236108252796548110768181416013332480,2424388658680213553741714935582277348789309546091357695196373116844195,[4194271, 2029567, 1048573, 262111, 195967, 1471, 127, 73, 43],4194271,4) :=
  node (add c96 (add c97 (add c98 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : Covers (5825129858026267512582657265175332595392581539253785380429726922833920,3636600617747653101078140584901394367801929651835175453325067477308665,[6291437, 2029567, 262111, 195967, 131071, 1471, 127, 73, 43],6291437,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : Covers (925882104858423068395914775791374340078147720640938586763427840,578023846976080838301033704208020261158449119308541983862362045,[2029567, 1048573, 262111, 195967, 131071, 1471, 127, 73, 43],2029567,4) :=
  node (add c99 (add c100 (add c101 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : Covers (1072793846431106088257258081724829650263076917082903230829035520,669740202033484298666279931589690347843156902094547878871050905,[2351603, 1048573, 262111, 131071, 1471, 991, 127, 73, 43],2351603,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : Covers (339475101265690663659838594054220219826962924850181570560,211932745321475186898266968807679130317133444629763984065,[780287, 524287, 262111, 195967, 131071, 1471, 991, 73, 43],780287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : Covers (304113111550514552861938740506905613594987620178287656960,189856389391247587065011847006741578221332019795687270465,[699007, 524287, 262111, 195967, 131071, 1471, 991, 73],699007,4) :=
  node (add c88 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : Covers (331121875348719928825689022350130155362716789888316866560,206717858093862368040017727437378921160644919078407280065,[761087, 524287, 262111, 195967, 131071, 1471, 127, 73, 43],761087,5) :=
  node (add c90 (add c89 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : Covers (456196641284462047290810052085652877892313891744912506880,284801559631232099408905300592697979992012640779310061635,[1048573, 262111, 195967, 131071, 1471, 991, 127, 73, 43],1048573,4) :=
  node (add c102 (add c103 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : Covers (435063849842225772611956859588024190846152862597120,271608709771500982200481321369802560233777372466495,[524287, 262111, 195967, 131071, 1471, 991, 127, 73, 43],524287,4) :=
  node (add c104 (add c105 (add c106 (add c107 (add c91 (add c92 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : Covers (435009081825239713611956117338091311213973895905280,271574518241203799426875964442756101006340054153085,[524221, 195967, 131071, 1471, 991, 127, 73, 43],524221,4) :=
  node (add c86 (add c87 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : Covers (466558669291354748993687649027869792029796662155595784587837440,291270414643890767771372611752863838658697737728718052538978695,[1048447, 786431, 524287, 340903, 195967, 131071, 1471, 127, 73],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : Covers (1304429611039920653249723166692749352108509092509427998577602875883520,814349230388216805394588296568594869449693295990883454268610432912705,[2096893, 1048573, 340903, 195967, 131071, 1471, 127, 73],2096893,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : Covers (622077039201752999078505239984829634740005499805630612981678080,388359935575261496602157714565595321005741969662201864505537685,[1048573, 1048447, 340903, 195967, 131071, 1471, 127, 73],1048573,4) :=
  node (add c111 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : Covers (444999341208486018375434593826179068518225665131313889280,277811291027482331268411862261863345175004304202995528185,[786431, 524287, 340903, 195967, 131071, 8191, 1471, 127, 73],786431,5) :=
  node (add c110 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : Covers (1160241086064409690750285147215333954931432441774080,724335832495574726222904979213926840999927587150815,[699007, 524287, 195967, 131071, 8191, 1471, 991, 73],699007,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : Covers (877032631985695514267932079784819367507224522915840,547529195246269723430290686119012121521050201616735,[528383, 524287, 195967, 131071, 8191, 1471, 991, 127, 73],528383,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : Covers (829869093464190738737787113582134691427778560,518085112807841698390526614499733568259360945,[262127, 195967, 131071, 8191, 1471, 991, 73],262127,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : Covers (829818439182712121223367423225448972408586240,518053489351254145535711015855442839959368385,[262111, 195967, 131071, 1471, 991, 127, 73, 43],262111,4) :=
  node (add c108 (add c109 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : Covers (1079265448324164070983132584724272282421166080,673783201316658179075126539665134353272730105,[340903, 195967, 131071, 8191, 1471, 127, 73],340903,4) :=
  node (add c113 (add c112 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : Covers (1659839495491338712504413607877640820893941760,1036235448994895224544110401203316763637456545,[524287, 195967, 131071, 8191, 1471, 991, 127, 73, 43],524287,4) :=
  node (add c114 (add c115 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : Covers (850936524301130803061534414143206758104497003318333734122299127234560,531235710455502422470529405934541576754339568250439678419434842647715,[2727223, 786431, 524287, 524221, 131071, 1531, 1471, 127, 73],2727223,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : Covers (416020051289523494502842522650799315172215824929462069315502080,259719558969206425842887416637199925042325155063615289721538015,[1048573, 524221, 340903, 131071, 1531, 1471, 127, 73],1048573,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : Covers (756737508320498853533078299645986489417091346595840,472429378374834022238541677458086734508179149963765,[524221, 340903, 131071, 1531, 1471, 127, 73],524221,4) :=
  node (add c121 (add c120 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : Covers (614939994303683866485254544245736695832036598840893112320,383905203998550878047120144223991011679337619727513604355,[528383, 524287, 524221, 131071, 1531, 1471, 991, 127, 73],528383,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : Covers (1109970239151728664435208074355203340542935040,692952420576812399061267057479778050947503185,[262127, 262111, 131071, 1531, 1471, 991, 73],262127,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : Covers (2219796506701296709727894948859463336942632960,1385817603174023174447105708832385559845994755,[524221, 131071, 1531, 1471, 991, 127, 73, 43],524221,4) :=
  node (add c123 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126 : Covers (3151417577294786576404641720649729966080,1967429241910156729747114035920799231455,[195071, 131071, 8191, 1531, 1471, 991, 73, 43],195071,5) :=
  node (add c81 (add c82 (add c80 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c127 : Covers (2415259665538261628110644048371971522560,1507843677190839035876079938649349454815,[149503, 131071, 8191, 1531, 1471, 991, 127, 43],149503,4) :=
  node (add c65 (add c66 (add c67 (add c68 (add c69 (add c70 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c128 : Covers (3165892592413594651230647292857438699520,1976466036722053425974915268170518749535,[195967, 131071, 8191, 1471, 991, 127, 73, 43],195967,4) :=
  node (add c116 (add c117 (add c118 (add c119 (add c85 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129 : Covers (3175844165307775202673526123750238453760,1982678833155232404631528615342200918215,[196583, 131071, 1531, 1471, 991, 127, 73, 43],196583,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c130 : Covers (3073872853444029032693897583822718894080,1919017841132138714241036006011587527455,[190271, 131071, 8191, 1531, 1471, 127, 73, 43],190271,5) :=
  node (add c74 (add c75 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131 : Covers (496244703726288771885513292967590092683893108899840,309803975989873513911685719867473294341466979849535,[524287, 262111, 195967, 149503, 1471, 991, 127, 43],524287,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132 : Covers (946511657192781013270403467116527734153543680,590905317106610528034617909403577228391066305,[262111, 195967, 149503, 1471, 991, 127, 43],262111,4) :=
  node (add c131 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c133 : Covers (3611096238221756399059957068415516016640,2254408693670279110890492613448413948255,[195967, 149503, 8191, 1471, 991, 127, 43],195967,4) :=
  node (add c132 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c134 : Covers (18426968883806317353139068972564480,11504022073462772359073173613151265,[149503, 8191, 1531, 1471, 991, 127, 43],149503,4) :=
  node (add c133 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135 : Covers (12380619718807369471640311965941760,7729239581902136379549728566785985,[100447, 8191, 1531, 1471, 991, 127],100447,4) :=
  node (add c34 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c136 : Covers (16155150802241154939738361838960640,10085708495420419897099589564419105,[131071, 8191, 1531, 1471, 991, 127, 73, 43],131071,4) :=
  node (add c126 (add c127 (add c128 (add c129 (add c130 (add c124 (add c125 (add c122 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c137 : Covers (8702719786412379974251146337320960,5433098242449890423316452307336785,[70607, 8191, 1531, 991, 127, 73, 43],70607,5) :=
  node (add c25 (add c26 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138 : Covers (8140681458941831981352533895413760,5082213372882120934026112503613985,[66047, 8191, 1531, 1471, 991, 127, 73],66047,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c139 : Covers (9141504094700790249408834998108160,5707034675708938533376454434804585,[74167, 8191, 1531, 1471, 991, 43],74167,4) :=
  node (add c27 (add c28 (add c29 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c140 : Covers (9087272326260649653602828534415360,5673177363733101126515105857252385,[73727, 8191, 1531, 1471, 991, 127, 73, 43],73727,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141 : Covers (307759287998687410866283901112780768034160640,192133441559040628533655093165833670763003545,[340903, 131071, 48991, 9343, 1471, 127],340903,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c142 : Covers (176105941345598616069355986312487885099499520,109942307865767137422341935034166141070656065,[195071, 131071, 48991, 9343, 1471, 991, 43],195071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c143 : Covers (6887619472926628873939432274657280,4299970994753133562042224288742465,[48991, 9343, 1471, 991, 127, 43],48991,4) :=
  node (add c141 (add c142 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c144 : Covers (6856128071025592687056626248581120,4280310373356862779288300950972705,[48767, 9343, 1531, 1471, 991, 43],48767,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c145 : Covers (123254019182137717740923781120,76948436308721379230337676255,[8191, 1531, 1471, 991, 127, 73, 43],8191,4) :=
  node (add c134 (add c135 (add c136 (add c137 (add c138 (add c139 (add c140 (add c35 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c146 : Covers (119281965829588357696538542080,74468349971826928721631883735,[7927, 1531, 1471, 127, 73, 43],7927,4) :=
  node (add c24 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c147 : Covers (5199955615584736451527865994651693774371951738880,3246315804063250925542669916970788086636373021755,[524287, 131071, 74167, 8191, 6143, 2063, 1471, 991, 383],524287,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c148 : Covers (100032693767477231386859936506844282880,62450894214564836509022056308498370915,[98047, 8191, 6143, 2063, 1471, 991, 127, 73],98047,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c149 : Covers (3199500351550972600445222855048768551649280,1997434105717468325578893269335110703810655,[131071, 18541, 8191, 7927, 2063, 1471, 383],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c150 : Covers (171265683562189004862152224553486037578501748173045760,106920407985410907587765327460922075388691024527264855,[524287, 131071, 98047, 16381, 9343, 2063, 1471, 991, 127],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c151 : Covers (160703640647696064155127644160,100345007179542099250637868155,[7927, 2063, 1471, 383, 127, 73],7927,5) :=
  node (add c149 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c152 : Covers (124541267424248816620724551680,77762000643866168247340535395,[6143, 2063, 1471, 991, 383, 127, 73],6143,6) :=
  node (add c148 (add c147 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c153 : Covers (13467189682695264221378102779466219520,8407525203750701182054840654860375065,[9187, 8191, 7927, 1471, 127, 73, 43],9187,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c154 : Covers (13695844622889045372720613013858549760,8550289319543137165988720609378522285,[9343, 8191, 7927, 2297, 1471, 127, 43],9343,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c155 : Covers (545309414894564407049727522771521263784888893440,340437606728440615479308983756152347151345550385,[262111, 131071, 9343, 9187, 1471, 991, 127, 43],262111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c156 : Covers (21156507650171349714723324861482572828427672431938731948868894720,13207912899910060892570597156456181883467748504331420313160037015,[2029567, 524287, 293983, 131071, 18541, 16381, 1471, 43],2029567,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c157 : Covers (10424143290676316198680371813845396078587991351823999959040,6507749140535917706865847324309166380547056837409861469545,[524287, 293983, 131071, 18541, 16381, 1471, 991, 43],524287,5) :=
  node (add c156 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c158 : Covers (15872530322288666610060165536242728960,9909361420290500964291456571005485585,[9343, 9187, 8191, 1471, 991, 127, 43],9343,5) :=
  node (add c155 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c159 : Covers (138660771579904932458539253760,86582314822569359410635584005,[6143, 2297, 1471, 991, 127, 73, 43],6143,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c160 : Covers (184881028773206576611385671680,115447784585978450745973639685,[8191, 2297, 1471, 991, 127, 73, 43],8191,5) :=
  node (add c158 (add c157 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c161 : Covers (178922948744382536544807813120,111726845124288997566027718445,[7927, 2297, 1471, 127, 73, 43],7927,5) :=
  node (add c153 (add c154 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c162 : Covers (14967089240854756872683520,9345178164128832721629065,[1523, 1471, 991, 383, 73, 43],1523,5) :=
  node (add c14 (add c12 (add c13 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c163 : Covers (15045656638444545622671360,9394266427630494351158305,[1531, 1471, 991, 127, 73, 43],1531,4) :=
  node (add c145 (add c146 (add c143 (add c144 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c164 : Covers (22568484957666818434007040,14094467657914595378583035,[2297, 1471, 991, 127, 73, 43],2297,5) :=
  node (add c159 (add c160 (add c161 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c165 : Covers (160245640251650918472082459925711705729925120,100041029657294691736582679180573197909153765,[262111, 131071, 36551, 1531, 991, 73, 43, 23],262111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c166 : Covers (40473526258060803165707621414488393776677875875840,25267496249692831908010627949100998618106197336435,[524287, 131071, 94207, 48991, 8191, 1523, 991, 73, 43],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c167 : Covers (819432797357051332961193355012693032960,511575746486331031927478943813558841715,[131071, 48991, 8191, 1523, 991, 73, 43, 23],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c168 : Covers (588967323100380645565857723915373117440,367693970056212186714010031661038199155,[94207, 48991, 8191, 1523, 991, 73, 43],94207,5) :=
  node (add c166 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c169 : Covers (4664331321696833381054455826350080,2911965952465720208303068846026565,[36551, 8191, 1531, 991, 73, 43, 23],36551,6) :=
  node (add c165 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c170 : Covers (4214129940022877696868635073576960,2630895232641390890503467552251245,[33023, 8191, 1531, 1523, 991, 73, 23],33023,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c171 : Covers (6251776102882776893319651451207680,3903042980417720410521617625665165,[48991, 8191, 1523, 991, 73, 43, 23],48991,5) :=
  node (add c167 (add c168 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c172 : Covers (4508139005605869164092028218245120,2814451621098095751107288805329005,[35327, 8191, 1531, 1523, 991, 73, 43],35327,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c173 : Covers (127608101381506713204597719040,79668571378778151303741863315,[8191, 1531, 1523, 991, 73, 43, 23],8191,5) :=
  node (add c169 (add c170 (add c171 (add c172 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c174 : Covers (39564051754887178570143955250357207040,24700900614567196416311987127514453555,[35311, 8191, 6091, 991, 383, 73, 43],35311,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c175 : Covers (136769261482930768302582005760,85401568182422260555490071555,[6091, 2207, 991, 383, 73, 43],6091,6) :=
  node (add c174 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c176 : Covers (123568288772496872740875141120,77157253276616269879635833815,[5503, 2207, 1523, 991, 383, 73],5503,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c177 : Covers (42959757617537739626683002044221855944568203342029783040,26819648348921753446950754120116509437640082828170867815,[131071, 98047, 24571, 8191, 7927, 6091, 5503, 73, 23],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c178 : Covers (16606675769104305868772722809671516160,10369370653780779858838965534955900795,[7927, 6143, 6091, 5503, 383, 73, 23],7927,6) :=
  node (add c177 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c179 : Covers (15577160813172206201733120,9726354703794182798649965,[1531, 1523, 991, 73, 43, 23],1531,5) :=
  node (add c173 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c180 : Covers (22450633861282135309025280,14020943717357126999752105,[2207, 1523, 991, 383, 73, 43],2207,6) :=
  node (add c175 (add c176 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c181 : Covers (55963898900587351784816640,34960241629640357897433545,[5503, 1523, 991, 383, 73, 23],5503,5) :=
  node (add c178 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c182 : Covers (23365741219758309302599680,14592708526855152115283455,[2297, 1523, 991, 73, 43, 23],2297,6) :=
  node empty (by decide +kernel)

private theorem c183 : Covers (10221234129378088058880,6386313003147854759455,[1531, 991, 127, 73, 43, 23],1531,4) := Profile267Arm383.reaches991

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c184 : Covers (1477187864833622221713933305118720,922458227724507079815168001270195,[7927, 5503, 2297, 2207, 127, 73],7927,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c185 : Covers (7685941068566290759680,4801205922026897993555,[1151, 991, 383, 127, 73, 43, 23],1151,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c186 : Covers (6885322207257302138880,4300645791146595856955,[1031, 991, 383, 127, 73, 23],1031,5) :=
  node (add c0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c187 : Covers (7365693524042695311360,4600981869674777138915,[1103, 991, 383, 127, 73, 43],1103,5) :=
  node (add c1 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c188 : Covers (10167859538624155484160,6352942327755834617015,[1523, 991, 383, 73, 43, 23],1523,5) :=
  node (add c179 (add c180 (add c181 (add c182 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c189 : Covers (9820924698723593748480,6136032937707703691155,[1471, 991, 383, 127, 73, 43],1471,4) :=
  node (add c162 (add c163 (add c164 (add c151 (add c152 (add c150 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c190 : Covers (6671823844241571840,4171334424002517805,[991, 383, 127, 73, 43, 23],991,4) :=
  node (add c185 (add c186 (add c187 (add c188 (add c189 (add c184 (add c183 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c191 : Covers (50422681236716585222474267530395679457280,31478982700219063689798432515131689762245,[131071, 98047, 94207, 8191, 991, 761, 73, 43],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c192 : Covers (1471324740732986019612280750080,918551161165911442185486284485,[35327, 8191, 991, 761, 383, 73, 43],35327,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c193 : Covers (1521301803937231468648023982080,949752831089740064220263750485,[36527, 8191, 991, 383, 73, 43, 23],36527,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c194 : Covers (1375368779380834757463653744640,858643954912160487878713549765,[33023, 8191, 991, 761, 383, 73, 23],33023,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c195 : Covers (3923532641954629385632748666880,2449513098761769163358567282885,[94207, 8191, 991, 761, 383, 73, 43],94207,5) :=
  node (add c191 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c196 : Covers (41647552670204540863119360,26001391603190518362314555,[8191, 991, 761, 383, 73, 43, 23],8191,5) :=
  node (add c192 (add c193 (add c194 (add c195 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c197 : Covers (493975786073719195528100756683610255552092160655360,308386742174413307515531082284114622462638649795045,[1568767, 1048447, 131071, 9343, 3967, 1471, 761, 43],1568767,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c198 : Covers (314881350253013317155947059529267715527147520,196579059971565763121949328538982922551684635,[1048447, 131071, 9343, 3967, 1471, 761, 383, 43],1048447,5) :=
  node (add c197 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c199 : Covers (300330917940625874774854889826932490240,187495467078036145958688735376211599205,[131071, 9343, 8191, 3967, 1471, 761, 383, 43],131071,5) :=
  node (add c198 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c200 : Covers (112610346169357294019203326533770936320,70303478320403790723926214863499884335,[28031, 16381, 3967, 1471, 761, 383, 43],28031,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c201 : Covers (2291343062901503561209525221457920,1430487804915169228576029292339355,[9343, 8191, 3967, 1471, 761, 383, 43],9343,5) :=
  node (add c199 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c202 : Covers (245220790122164336602046791680,153107974410271778719472256485,[8191, 3967, 1471, 761, 383, 73, 43],8191,5) :=
  node (add c201 (add c200 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c203 : Covers (204905679168864651389213095747890708480,127923386643902233396869407818095400165,[98047, 8191, 6143, 5503, 1471, 761, 73, 31],98047,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c204 : Covers (255108725207735479206968033280,159286405738105280858483740645,[6143, 5503, 1471, 761, 383, 73, 31],6143,6) :=
  node (add c203 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c205 : Covers (31141201807584897364131840,19446128595068503001528635,[4127, 1471, 761, 383, 73, 31],4127,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206 : Covers (29934178481709513745367040,18692220047646414200887835,[3967, 1471, 761, 383, 73, 43],3967,5) :=
  node (add c202 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c207 : Covers (461524217858627879955735166183669020795863040,288128770323574792074435828514512494059086635,[253951, 131071, 94207, 6121, 761, 73, 43],253951,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c208 : Covers (13865416865273945993585667247964160,8656255876260330042996773474075435,[94207, 6121, 761, 73, 43, 31],94207,5) :=
  node (add c207 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c209 : Covers (9344085278771572300025123580149760,5833533780039058386741284167297835,[63487, 6121, 761, 73, 43, 23],63487,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c210 : Covers (248380256940260715611603891365431214080,155063942663215992310365410227427150705,[50221, 8191, 3061, 761, 31, 23],50221,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c211 : Covers (3226329262771725399015956718551040,2014196645328972983367238905852455,[16381, 3061, 761, 73, 43, 31, 23],16381,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c212 : Covers (4945646468485140289347375480176640,3087631521937356729463081384827605,[25111, 8191, 3061, 761, 31, 23],25111,5) :=
  node (add c210 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c213 : Covers (3968018678203193953081033815490560,2477261450060607941877770724388585,[20147, 8191, 3061, 761, 43, 31],20147,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c214 : Covers (196943551628111671286531358720,122959321490078321431367981555,[8191, 3061, 761, 73, 43, 31, 23],8191,5) :=
  node (add c211 (add c212 (add c213 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c215 : Covers (147178762581457477003923947520,91885484903036186727066709205,[6121, 761, 73, 43, 31, 23],6121,5) :=
  node (add c208 (add c209 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c216 : Covers (29030850723037098494850958643558847169622029169055319059333120,18123826961418581552688406474493791091601867771749218274455595,[1048447, 1015423, 524287, 195967, 131071, 761, 73, 43, 23],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c217 : Covers (28589880407629816209633570452893419073827316637242490880,17848548793378307909795628496196945599618944786309959765,[1048447, 524287, 195967, 131071, 7933, 761, 73, 43, 23],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c218 : Covers (27689356766417694053354061091784091504416078974880317440,17286354924396351511033372668808047609084548643612140885,[1015423, 524287, 195967, 131071, 8191, 761, 73, 43, 23],1015423,5) :=
  node (add c216 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c219 : Covers (27268763360347691263308786370800859054361605570560,17023796904734629322984975393316920740503759165995,[524287, 195967, 131071, 8191, 7933, 761, 73, 43, 23],524287,5) :=
  node (add c217 (add c218 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c220 : Covers (19414662888497042689581665427574535103886347994392601684869120,12120489046537192198421816854609000768190620971184719167070305,[1015423, 524287, 524221, 131071, 1531, 761, 73, 43, 23],1015423,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c221 : Covers (13044226628208950557062681459151640772923640058732529257021440,8143449661512881226715078411103432615853752258436286405157795,[682237, 524287, 524221, 131071, 1531, 761, 73, 23],682237,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c222 : Covers (20048482923037960537849612815979867101843686442187921419141120,12516180509004270373111264728776011339613091296551362861755555,[1048573, 524221, 131071, 7933, 1531, 761, 73, 43, 23],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c223 : Covers (36468047551456747631455468248584914053969488117760,22766908279700165413439727926699685346568270958305,[524221, 131071, 7933, 1531, 761, 73, 43, 23],524221,5) :=
  node (add c220 (add c221 (add c222 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c224 : Covers (29901152700110535410461055019590482845690148945920,18667204895465012272497485176362333547717496872715,[429823, 262111, 131071, 7933, 1531, 761, 43],429823,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c225 : Covers (39679224679407588671634634805420693504655360,24771613970052032743041711914617927542810965,[149503, 131071, 8191, 7933, 1531, 761, 43, 23],149503,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c226 : Covers (69566037959980213786249848820890603702190080,43429981400402054502661526201162649620233205,[262111, 131071, 7933, 1531, 761, 73, 43, 23],262111,5) :=
  node (add c223 (add c224 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c227 : Covers (52011038513846762205712864629365652188037120,32470377683853746751273587545212680727356885,[195967, 131071, 8191, 7933, 761, 73, 43, 23],195967,5) :=
  node (add c219 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c228 : Covers (52174528469985160339687386615667952776642560,32572444627029148262746358623648596015788365,[196583, 131071, 7933, 1531, 761, 73, 43, 23],196583,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c229 : Covers (52109238649838981864106652186073202866257920,32531684126994815840956907835831655819434235,[196337, 131071, 8191, 7933, 1531, 73, 23],196337,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c230 : Covers (190760399309210485055499476712302837760,119091552587254560645520874457804414635,[94207, 8191, 7933, 1531, 761, 73, 43],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c231 : Covers (265405772951945022685912315425812643840,165693089570456999144108893564797546155,[131071, 8191, 7933, 1531, 761, 73, 43, 23],131071,5) :=
  node (add c225 (add c226 (add c227 (add c228 (add c229 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c232 : Covers (302728459773312291501118734782567546880,188993858062058218393402903118294111915,[149503, 8191, 7933, 1531, 761, 43, 23],149503,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c233 : Covers (113153630838120390207083198962917703680,70642085234518638959804073671249455115,[48991, 9343, 7933, 761, 43, 23],48991,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c234 : Covers (2024885352721748525130556605726720,1264147596115517537396593400254805,[8191, 7933, 1531, 761, 73, 43, 23],8191,5) :=
  node (add c230 (add c231 (add c232 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c235 : Covers (2104157842227024722554667042004231937181609733358878720,1313618502179273727419826246884713280349759679365771605,[524221, 131071, 48991, 9343, 3967, 761, 43, 23],524221,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c236 : Covers (4013867869389351691754003155159897786017392885760,2505848682481765757991050047374510521993128240505,[262111, 131071, 48991, 9343, 3967, 761, 43, 23],262111,5) :=
  node (add c235 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c237 : Covers (14831272701214115785222809054467549256744960,9259163215499277335764638878165737524923015,[126943, 48991, 9343, 8191, 761, 43, 23],126943,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c238 : Covers (224661604631366621169471528913506140160,140258713705120302547724887187604518585,[94207, 9343, 8191, 3967, 1531, 761, 43],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c239 : Covers (116833191810673334582357646320169123840,72939533613505883237079940431262358105,[48991, 9343, 8191, 3967, 761, 43, 23],48991,5) :=
  node (add c237 (add c236 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c240 : Covers (66159381815894166495514397284698685440,41303757977795827134680571946871143355,[16381, 15823, 3967, 1531, 761, 73],16381,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c241 : Covers (104992062446962481612446760908326174720,65548800264199647044110714918655203235,[25111, 16381, 3967, 1531, 761, 23],25111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c242 : Covers (4180951833663685951435439666626560,2610362003273451755967930983180885,[16381, 3967, 1531, 761, 73, 43, 23],16381,5) :=
  node (add c241 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c243 : Covers (4038541192521924459499108612177920,2521443011891571157724227577490455,[15823, 8191, 3967, 1531, 761, 73],15823,5) :=
  node (add c240 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c244 : Covers (255216202763013426409195438080,159353031150323652766493558585,[8191, 3967, 1531, 761, 73, 43, 23],8191,5) :=
  node (add c242 (add c243 (add c238 (add c239 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c245 : Covers (247178387783416568009101148160,154333731670799357513929117355,[7933, 1531, 761, 73, 43, 23],7933,5) :=
  node (add c234 (add c233 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c246 : Covers (7005137180573693515041035392997802419159040,4373283195202524376394829793770091465204195,[131071, 24571, 8191, 5503, 1531, 761, 73, 31, 23],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c247 : Covers (106559305301471393096768087496610283520,66526467112041025388486846560196041945,[48991, 8191, 6143, 5503, 761, 73, 31, 23],48991,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c248 : Covers (2175034807753743327416069715394560,1357932418445041444111915383645895,[8191, 6143, 5503, 1531, 761, 73, 31, 23],8191,6) :=
  node (add c247 (add c246 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c249 : Covers (354009571574502494696625930240,221053625011401830394256126265,[8191, 5503, 1531, 761, 73, 31, 23],8191,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c250 : Covers (58430135075496560747705296834359459840,36479915244570813640890104882691825385,[15823, 9343, 8191, 6143, 1531, 761, 31],15823,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c251 : Covers (302844125682875181010004213760,189101009122703476147237584355,[6277, 6143, 1531, 761, 31, 23],6277,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c252 : Covers (17335872517885197224509440,10823395680361157477884135,[2207, 1531, 761, 73, 43, 31],2207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c253 : Covers (31154321626344412403466240,19454649145443004854900935,[3967, 1531, 761, 73, 43, 23],3967,5) :=
  node (add c244 (add c245 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c254 : Covers (24040960892103475498844160,15011515259440644784686605,[3061, 761, 73, 43, 31, 23],3061,5) :=
  node (add c214 (add c215 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c255 : Covers (48238949614984896624721920,30126017065907834339212615,[6143, 1531, 761, 73, 43, 31, 23],6143,6) :=
  node (add c251 (add c250 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c256 : Covers (22392168668935046414991360,13981649789175197086292555,[2851, 1531, 761, 73, 43],2851,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c257 : Covers (49291036081197132325847040,30783169318362929537235485,[6277, 1531, 761, 31, 23],6277,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c258 : Covers (247136577544993745481750282240,154329894111007114674303918085,[5503, 3967, 2207, 761, 383, 73],5503,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c259 : Covers (5288926937429500231680,3302514073726094295805,[1031, 761, 383, 73, 31, 23],1031,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c260 : Covers (11777087308345922027520,7357783537680735788035,[2297, 761, 73, 43, 31, 23],2297,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c261 : Covers (7543895786721147617280,4711928421388055004005,[1471, 761, 383, 73, 43, 31],1471,5) :=
  node (add c205 (add c206 (add c204 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c262 : Covers (7851391538897281351680,4904121286978322373305,[1531, 761, 73, 43, 31, 23],1531,5) :=
  node (add c252 (add c253 (add c254 (add c255 (add c256 (add c257 (add c249 (add c248 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c263 : Covers (5083929769312077742080,3174385496665916049605,[991, 761, 383, 73, 43, 23],991,5) :=
  node (add c196 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c264 : Covers (5124929202935562240,3203214426504456155,[761, 383, 73, 43, 31, 23],761,5) :=
  node (add c259 (add c260 (add c261 (add c262 (add c263 (add c258 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c265 : Covers (128521987547606793353151958966857294151680,80236143706322547209320737316980909508055,[18541, 8191, 6121, 3967, 1103, 43],18541,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c266 : Covers (6931398314507970734179266474320855040,4327498177354109660175866313412486355,[8191, 6121, 3967, 1103, 127, 73, 43],8191,5) :=
  node (add c265 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c267 : Covers (846117958313961271262117489541120,528323547473337768303731694959405,[6121, 3967, 1103, 127, 73, 43],6121,5) :=
  node (add c266 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c268 : Covers (849158565155337806376094390026240,530222439491702975116782192801115,[6143, 3967, 3061, 1103, 127, 73, 43],6143,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c269 : Covers (11775256447920612975817547872191309576048476160,7351351143500819336126073619559045429745130835,[131071, 9343, 8191, 6121, 5503, 1103, 127, 31],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c270 : Covers (731776610829909899223857181008975169562505442754560,456846377014848291192202876212064821532589039418845,[253951, 24481, 8191, 5503, 1103, 127, 73],253951,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c271 : Covers (377691153976727689921990803101406539129035067228160,235790807997263961846392505593565483983516418465245,[131071, 24481, 8191, 5503, 1103, 127, 73, 31],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c272 : Covers (3299393221331271607588770013077530177993441280,2059822014105242256288867600636330976793750845,[28031, 12241, 8191, 5503, 1103, 127, 31],28031,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c273 : Covers (2881554824651547927261282372294666588814049280,1798954825989455805223066167142735494377218595,[24481, 8191, 5503, 1103, 127, 73, 31],24481,5) :=
  node (add c270 (add c271 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c274 : Covers (50966240336472846285494098036867185055980576518774183858012160,31818038254389425096074092804080703104831040351465977185522565,[524287, 253951, 131071, 18541, 16381, 6121, 5503, 1103],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c275 : Covers (157505070615986832012740773078707826851840,98336470451408343811294375104183184828295,[16381, 6121, 5503, 1103, 127, 73, 31],16381,5) :=
  node (add c274 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c276 : Covers (117700956811189769106334546699398194135040,73483714962193366497408854505238164060995,[12241, 8191, 5503, 1103, 127, 73, 31],12241,5) :=
  node (add c272 (add c273 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c277 : Covers (9614520242704604566764788980509573120,6003081036042265051663169226798314195,[8191, 6121, 5503, 1103, 127, 73, 31],8191,5) :=
  node (add c275 (add c276 (add c269 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c278 : Covers (546602148188178149410284309768993545265436856156160,341241972801480872796141496311004082688580551727945,[253951, 16381, 12241, 6143, 1103, 127, 73, 43],253951,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c279 : Covers (125079505152651635971576024786270304122592474193167646720,78086802687395243870352989847050049236152622909659507495,[391711, 131071, 18541, 8191, 6143, 1103, 43, 31],391711,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c280 : Covers (319314969040140807459500921049828200623397991874560,199347995556405727361123353306519472866865170775545,[131071, 18541, 12241, 8191, 6143, 1103, 43, 31],131071,6) :=
  node (add c279 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c281 : Covers (204216728603695785829913631909481442668606170071040,127492919365061098178841895906065778902519925103965,[63487, 24481, 8191, 6143, 1103, 127, 73, 43],63487,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c282 : Covers (10523536953704474947171412110537713011660928185240062273781760,6569826923573302732992765830846588060026533192504442480755415,[253951, 131071, 97927, 24571, 8191, 1103, 127, 73, 43],253951,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c283 : Covers (16065996127018154383852573280102016237392323006761398886727680,10030010462436095034981337833376468744453999324792872897161935,[253951, 149503, 131071, 24571, 12241, 8191, 1103, 127, 43],253951,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c284 : Covers (316155081605973591822872842948574723365233796055040,197377383901400689936651797494448924654519439270615,[97927, 24571, 8191, 1103, 127, 73, 43, 31],97927,6) :=
  node (add c282 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c285 : Covers (324290760938208023766685027045364286134619356528640,202456585831731750202363629059655775575403250548015,[100447, 24571, 12241, 8191, 1103, 127, 31],100447,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c286 : Covers (423158635489933120531488330926349829884485786664960,264180982623183492098061696461598078194905566642895,[131071, 24571, 12241, 8191, 1103, 127, 73, 43, 31],131071,6) :=
  node (add c283 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c287 : Covers (3228444179458107914211184165392683638645063680,2015556321559944549885647446510655127334845745,[24571, 12241, 8191, 1103, 127, 73, 43, 31],24571,6) :=
  node (add c284 (add c285 (add c286 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c288 : Covers (3216619339145913965314919857445209215420334080,2008173631846852082770360796794080345622252195,[24481, 8191, 6143, 1103, 127, 73, 43, 31],24481,6) :=
  node (add c281 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c289 : Covers (3299393221331271607588770013077530177993441280,2059852459838499352577367344810103817610407045,[25111, 12241, 8191, 6143, 1103, 127, 31],25111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c290 : Covers (131387114579932765514047866083049146941440,82029885701027412392073885739719796806595,[12241, 8191, 6143, 1103, 127, 73, 43, 31],12241,6) :=
  node (add c287 (add c288 (add c289 (add c280 (add c278 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c291 : Covers (137674221254135831537110261607439909519360,85955634525280355877843679858114340812265,[12553, 8191, 6121, 1103, 127, 31],12553,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c292 : Covers (1746824172003016818089532881633280,1090874256958434499666212834235565,[8191, 6121, 1103, 127, 73, 43, 31],8191,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c293 : Covers (1338691668925163523433360282091520,835968466723000043267588568001055,[6277, 6121, 1103, 127, 31],6277,5) :=
  node (add c291 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c294 : Covers (1310118129002262613567149661224960,818122397814145175369252281859245,[6143, 6121, 1103, 127, 73, 43, 31],6143,6) :=
  node (add c290 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c295 : Covers (213235372558962013926944931840,133179618722797521629375269715,[6121, 1103, 127, 73, 43, 31],6121,5) :=
  node (add c292 (add c293 (add c294 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c296 : Covers (191709815512010278447223930880,119733285710105335978835502245,[5503, 3061, 1103, 127, 73, 31],5503,5) :=
  node (add c277 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c297 : Covers (143782361634007708835417948160,89794524827476780226177379205,[4127, 3061, 1103, 127, 73, 31],4127,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c298 : Covers (1625216020687096805541758279146318277042503680,1014633219691837513053286645047596282542825735,[16381, 7933, 6143, 5503, 1531, 1103, 127, 73],16381,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c299 : Covers (248433882413996337321549496320,155172147798754612162051760015,[5503, 3967, 1531, 1103, 127, 73],5503,5) :=
  node (add c298 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c300 : Covers (34830998457850704659742720,21757820408887031796989915,[3061, 1103, 127, 73, 43, 31],3061,5) :=
  node (add c295 (add c296 (add c297 (add c267 (add c268 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c301 : Covers (11375244434307872194560,7108075925804322704015,[1531, 1103, 127, 73, 43, 31],1531,5) :=
  node (add c300 (add c299 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c302 : Covers (7425094278268846080,4642766770610269565,[1103, 383, 127, 73, 43, 31],1103,5) :=
  node (add c301 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem full : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro p prime high residue far T allowed balance st listed seen
  have whole : Closed [(6671823844241571840,4171334424002517805,[991, 383, 127, 73, 43, 23],991,4),
   (5124929202935562240,3203214426504456155,[761, 383, 73, 43, 31, 23],761,5),
   (7425094278268846080,4642766770610269565,[1103, 383, 127, 73, 43, 31],1103,5)] := (add c190 (add c264 (add c302 empty)))
  exact whole st listed p prime high residue far T allowed balance seen

end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := WindowCover.full
