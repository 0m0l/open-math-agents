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
private theorem c0 : Covers (1509889942903344456177767002787386171525693440,942655338071056875891509687523716273153722285,[35311, 12241, 3967, 2063, 127, 73],35311,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : Covers (1309428326672372658656113908200082482323783680,817500513219136024159519589459290030055445055,[35311, 8191, 7933, 3061, 2063, 127, 73],35311,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : Covers (3492774931920032127770020996825743360,2180851108714010213903346201404954035,[6121, 3967, 2207, 2063, 127, 73],6121,6) :=
  node (add c0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : Covers (1545927851111126962936750152544283237078596224559349760,965142079940895995051356996914826008243809105978063995,[62983, 35311, 12241, 8191, 2063, 73],62983,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : Covers (88275717608392326829750910024548645601280,55121070046055789826455644374540298670755,[12241, 8191, 2207, 2063, 127, 73, 31],12241,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : Covers (6930975255528813753543635415576084480,4328167577238568796082945460968289165,[7873, 6121, 2207, 2063, 73],7873,6) :=
  node (add c3 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : Covers (56902267563237033881639786047204850693826254131428325150351687680,35523924055611072589265470389129130367532478532580339079862798195,[391711, 182431, 131071, 9343, 8191, 2063, 127],391711,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : Covers (145265571550621461383975436155146767762606849244925672816640,90689115331484366252838113785747988612861212813988729139245,[182431, 131071, 12241, 9343, 8191, 2063, 127],182431,5) :=
  node (add c6 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : Covers (796272427812124305954960950683798718221621476741611520,497114609531737293841716121633647727704508624159209395,[131071, 12241, 9343, 8191, 5701, 2063, 127],131071,5) :=
  node (add c7 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : Covers (197488776907576797995517209452504254155413935787868160,123292633517949897263672951106871543598160962002455515,[18541, 16381, 12241, 5701, 2063],18541,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : Covers (496248693525157783229699467893667283840532480,309836812308251556696288629269782527709760445,[9343, 8191, 6121, 5701, 2063, 127],9343,5) :=
  node (add c8 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : Covers (15978283413396115942482360686345490118424018288640,9976109371537559399868232424210882886878889695215,[22807, 12241, 8191, 6143, 2063, 127, 73],22807,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : Covers (1136971006484385458258470376570880,710164076894876971516876489786265,[6121, 2851, 2063, 127, 73],6121,5) :=
  node (add c11 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : Covers (406519137777472563121166752626253498148528616688574415702589440,253788333406404449058257176155052451743958314564565276169196795,[131071, 24481, 16381, 7933, 6143, 2063, 127, 73, 23],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : Covers (3112896509832925166547204963532722271987309589257173073920,1943384430093383674980343477558989089016762391086000290695,[24571, 16381, 12241, 7933, 2063, 127, 73, 23],24571,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : Covers (460119512432541586216131969673787838033818679687434184834416640,287252883809788467736349813997364477613377150988438116443017995,[131071, 24481, 18541, 8191, 7933, 6143, 2063, 23],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : Covers (180896906551878589704044716141189036098671881556474124636020570849280,112933774363206747129552101410645861690059719993298276709709604085495,[391711, 131071, 24571, 18541, 8191, 7933, 2063, 23],391711,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : Covers (461810990094453551854537813856070368277387165970085482793533440,288308917449871836965395665198694603138690820511290917818773545,[131071, 24571, 18541, 12241, 8191, 7933, 2063, 23],131071,6) :=
  node (add c16 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : Covers (295237892009345624840011229065663245101179028161714996515962880,184318132105259061613708528821548126198770847309910333135505285,[63463, 24571, 24481, 8191, 2063, 127, 73, 23],63463,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : Covers (189323335771451254579633137199735075933986462483087360,118201947104806423399067560225035038506903511808389545,[24481, 8191, 7933, 6143, 2063, 127, 73, 23],24481,6) :=
  node (add c18 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : Covers (143388338039140967339905139692732937585490441441116160,89521763868723332226710985422669606999571014764076245,[18541, 12241, 8191, 7933, 6143, 2063, 23],18541,6) :=
  node (add c17 (add c15 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : Covers (7733164601399038255846464226768036759006064148480,4828313676108264507130736498714719108978534855945,[12241, 8191, 7933, 6143, 2063, 127, 73, 23],12241,6) :=
  node (add c19 (add c20 (add c14 (add c13 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : Covers (3652680642861652715449968704423370906270997080684437176320,2280415243978215210480811099571986794062443210240408398295,[24481, 16381, 9343, 6143, 3967, 2063, 127, 23],24481,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : Covers (77110751470896792770023920942790811320320,48155029454674081066704799541877937793095,[7933, 6143, 6121, 2063, 127, 73, 23],7933,6) :=
  node (add c21 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : Covers (12550578038882941531579414215949025280,7839008538934410071089825743427956665,[7933, 6121, 2063, 127, 73, 23],7933,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : Covers (46957009024822896419143680,29341215885131495238994705,[2207, 2063, 1531, 127, 73, 31],2207,6) :=
  node (add c5 (add c4 (add c2 (add c1 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : Covers (60652803323729574541393920,37902948114413182114351565,[2851, 2063, 1531, 127, 73],2851,5) :=
  node (add c12 (add c10 (add c9 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : Covers (1816801026632281369914539367305745187073828297133485419407605760,1134234957115151993073442242609740790758099982294734704839623845,[131071, 70621, 12241, 8191, 7933, 4127, 127, 73],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : Covers (13861091816957713088337244928785287376967073800151713710080,8653592000634404201337002407929601443172784081106688015195,[70621, 12241, 8191, 7933, 4127, 127, 73],70621,6) :=
  node (add c27 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : Covers (196271584165808290452511185307486156961953411120496640,122535676365874232895838382463142711702932330059142295,[35311, 12241, 8191, 7933, 4127, 127, 73],35311,6) :=
  node (add c28 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : Covers (55423352619707069803454693177630895636480,34609769872070944727094851105565525925495,[7933, 6121, 4127, 2207, 127, 73],7933,6) :=
  node (add c29 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : Covers (2365711300592421679659474735371331366247350062438017098518668750356480,1476903647660037537168083564300069281758498498778711523373503231439655,[524287, 262111, 131071, 35311, 7933, 6143, 6121, 5503, 127, 73],524287,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : Covers (2549616400171499265366124782709592292563794959551606084903940674027520,1591715268403619168070017747551356757999904488649854001179694127067135,[524287, 282487, 131071, 8191, 7933, 6143, 6121, 5503, 127, 73],524287,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : Covers (9164784640507718805878946685728615176872288143240527233572750187560960,5721552825398011896119685618353557272648075895805119171642902326793415,[1015423, 524287, 131071, 35311, 8191, 6143, 6121, 5503, 127, 73],1015423,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : Covers (7071429066500409279060258749948928967305593813787377687722022425067520,4414674730149516158738894161415462843440835040546319518499169917672135,[783487, 524287, 131071, 35311, 8191, 7933, 6143, 5503, 127, 73],783487,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : Covers (4863007355063437014324426236552414498450841826537334604080087040,3035961731653882640748326293711949291132346384041286549503791105,[282487, 131071, 8191, 7933, 6143, 6121, 5503, 127, 73],282487,6) :=
  node (add c32 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : Covers (17214916580751879776572549051826677587900519054038878126080,10747261755952955855484770250354704078886272232142670457415,[131071, 35311, 8191, 7933, 6143, 6121, 5503, 127, 73],131071,6) :=
  node (add c35 (add c31 (add c33 (add c34 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : Covers (632132123508374413377418670293064069790973194148622295116021760,394639571078033363298467647870169500261635082113366043298709715,[131071, 35311, 24571, 12241, 7933, 5503, 127, 73],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : Covers (136076147585730589229111317362309585827552769909719040,84955269647270406783967507112090370039282233987696665,[24481, 7933, 6143, 5503, 2207, 127, 73],24481,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : Covers (3719398233379965467278547734619359617466729758720,2322101488049632457781981685081306703378995520215,[8191, 7933, 6143, 6121, 5503, 2207, 127, 73],8191,6) :=
  node (add c36 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : Covers (3540471013728121882272449040480321322056387513140607789951537327073160332852353062078432611495512637440,2210298625060480294430694278772191378888721741754967983764013018880628960403968121384574195499977323435,[2079833983, 1048573, 1048447, 131071, 70621, 9343, 6143, 6121, 5503, 127],2079833983,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : Covers (3655630048691004204656300776814684505559956230824258112373619683267585031672732490140983736640659783680,2282191843724656468532979604901349582630562765043613015213329873330208460942400158187377825384047631915,[2147483647, 16248703, 1048573, 1048447, 131071, 70621, 9343, 6143, 6121, 5503, 127],2147483647,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : Covers (1702285394394306561283907283476872605066726091701657563621932493181705955263568316651966300160,1062728392326917900172945812844808863231619646900907467172591639916785108325623565592338047445,[16248703, 1048573, 1048447, 131071, 70621, 9343, 6143, 6121, 5503, 127],16248703,6) :=
  node (add c40 (add c41 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : Covers (157121291892911763385762727138059537395943798993609322696877038469022770918317547847680,98090086317844206623314607187641863260608225536709247980347575356439114980547339190585,[1572607, 1048447, 524287, 131071, 126943, 70621, 9343, 6121, 5503, 127],1572607,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : Covers (99911288695537453316886806590109892227397926879177342794184589210421650480168960,62374189049040355679018729528510214732993192537429407334666305921593325592819655,[1048447, 524287, 131071, 126943, 70621, 9343, 6143, 6121, 5503, 127],1048447,6) :=
  node (add c43 (add c42 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : Covers (99923295797821627371411139449374589996310311793628776098642289790937339506196480,62381685038651827775191026611644214150280243902219154556341953765066692161682645,[1048573, 131071, 126943, 70621, 9343, 8191, 6143, 6121, 5503, 127],1048573,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : Covers (1386716941092308211115949669016899446823872864598536820694712320,865730521148622852940676696197280863124049485336847450109602745,[126943, 70621, 9343, 8191, 6143, 6121, 5503, 127],126943,6) :=
  node (add c44 (add c45 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : Covers (154680522316297838969569761172168862834785649940234240,96569527883115555470754779402350681234233680340112915,[35311, 9343, 8191, 6143, 6121, 5503, 3967, 127],35311,6) :=
  node (add c46 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : Covers (89354029554702044893081133300581034286218780772465318111451881565763665920,55783541927057536194348711890363055546229759482254903941816615487504634505,[524221, 131071, 35311, 24481, 6143, 5503, 3967, 127, 73],524221,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : Covers (183701202438629851467429085383809854330305256426769318069463039344640,114684543578369534610059727463944291532612946696464904021336528074885,[282487, 131071, 24481, 8191, 6143, 5503, 3967, 127, 73],282487,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : Covers (650297366396554372105820726486823703415030926718194465143521280,405981668460387680176644332177920723900968705450038069084016355,[131071, 35311, 24481, 8191, 6143, 5503, 3967, 127, 73],131071,6) :=
  node (add c49 (add c48 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : Covers (629816809691194139195261431145808015490094649973407578912194560,393195527152207530915791910183501998566888712041139402337147715,[126943, 35311, 24481, 8191, 6143, 5503, 127, 73],126943,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : Covers (48327298235534490462832192635560548701955068890037158303263994733165281280,30170590889030194429331483229888200600658334231045701164329835082276591385,[282487, 262111, 131071, 24571, 12241, 5503, 3967, 127, 73],282487,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : Covers (89682510179647849322473229616121116513396286297729670641066727956618936320,55988620100883571824326710504395679826249394233833799467112293580469603955,[524221, 131071, 35311, 24571, 12241, 5503, 3967, 127, 73],524221,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : Covers (72222495141152203364122679776815611849668172174697210937645532844423905280,45088349316636487938727732248790538914751676808593087084406240218509127385,[391711, 282487, 131071, 24571, 8191, 5503, 3967, 127, 73],391711,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : Covers (255665710193538144502147630259747712645026238901111590360105678274560,159612121324650295194921296373958939401642117366792408445012479223855,[391711, 131071, 35311, 24571, 8191, 5503, 3967, 127, 73],391711,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : Covers (171077349252125720253009659297246427111789063216976148732916069826560,106803466669369544189047578224442896843601065645660512392888292495855,[262111, 131071, 35311, 24571, 12241, 5503, 3967, 127, 73],262111,6) :=
  node (add c52 (add c53 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : Covers (632132123508374413377418670293064069790973194148622295116021760,394641039894485161640942895515658167835751094463577315257794065,[126943, 35311, 24571, 12241, 8191, 5503, 127, 73],126943,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : Covers (652687970226947717971743603105719795781151046945489518728314880,407474187154944066403346590659846007392292065749474506575032305,[131071, 35311, 24571, 12241, 8191, 5503, 3967, 127, 73],131071,6) :=
  node (add c55 (add c56 (add c54 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : Covers (351670302073421491535953344257599971143008798502993475277946880,219546921676566936343437828192269723188585255131139909887277555,[70621, 24571, 12241, 8191, 5503, 3967, 127, 73],70621,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : Covers (1401528949269331752528603251524428209917490054525522751384453120,874997818526766121659836237897700426628488391975383092081373535,[97927, 70621, 8191, 6143, 5503, 3967, 127, 73],97927,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : Covers (141017615277020212417118486281206080809004888406097920,88040697046408836701108241794752230653448428610599905,[24571, 12241, 8191, 5503, 3967, 2207, 127, 73],24571,6) :=
  node (add c57 (add c58 (add c59 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : Covers (140501109279342700650980578753723232556001045008875520,87718216775594592457768542891104528046358348492779955,[24481, 8191, 6143, 5503, 3967, 2207, 127, 73],24481,6) :=
  node (add c50 (add c51 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : Covers (94015569488366641698568901280266889785655139258859520,58694992402312610557195641562811293408251137888984455,[16381, 12241, 6143, 5503, 3967, 2207, 127, 73],16381,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : Covers (202653997666536616509575451227492639000796867141304320,126523342696908649739645644296711408432864656003780605,[35311, 12241, 8191, 6143, 5503, 3967, 127, 73],35311,6) :=
  node (add c60 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : Covers (46545343241417252743803400609992849580387364219085216798117891932160,29058139165837764895222897579568652875820408268577122900387059017455,[131071, 70621, 18541, 16381, 6143, 6121, 5503, 3967],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : Covers (59739615040534447047252841428227510064523687328947942250788285317120,37295773797310757286873115541279734589167946810541743415360139831465,[126943, 70621, 24571, 16381, 6121, 5503, 127, 73],126943,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : Covers (188706957479835412499365711669557099805025165975224320,117816735423349657217617360414985400729853664657318605,[24571, 16381, 6121, 5503, 3967, 2207, 127, 73],24571,6) :=
  node (add c66 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : Covers (4380395398626468027004127808455167162290033131520,2734828463739785207747013095136095869112562100765,[9343, 8191, 6143, 6121, 5503, 3967, 2207, 127],9343,6) :=
  node (add c47 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : Covers (8692347119149397491086316119903222337669284495360,5427213373241930593689111612642443916217062390055,[18541, 8191, 6143, 6121, 5503, 3967, 2207],18541,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : Covers (160848217425351179788275773414500685922771200838205440,100422931571798041911665767682623622389838684960180065,[24571, 12241, 9343, 5503, 3967, 2207, 127],24571,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : Covers (454028104660640315829900846511152297054044160,283494260535909224488094455509865303794285865,[7933, 6143, 6121, 5503, 2207, 127, 73],7933,6) :=
  node (add c39 (add c38 (add c37 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : Covers (468792315777661389876297924706246485690286080,292714167156136702102859156067226358676288355,[8191, 6143, 6121, 5503, 3967, 2207, 127, 73],8191,6) :=
  node (add c68 (add c69 (add c61 (add c62 (add c63 (add c64 (add c67 (add c65 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : Covers (663951098023499157814521653144966751114329310454680984103801028491689155666903040,414501673693471419779213442457246902485427807185614162034657579848569002640194315,[1015423, 524287, 524221, 131071, 12241, 9343, 5503, 2207, 127],1015423,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : Covers (931902303339009957178626017497742845803696875410932318159732285112320,581783708930980874194097619050564134385527332043617506221802990460665,[391711, 262111, 131071, 9343, 7933, 5503, 2207, 127],391711,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : Covers (1630206296325362465913236031573531552383995897768897177238347703244961479700650617573820334080,1017730418406621339088316400262170875247960187579541560608816788313318127952833795897236727265,[1048573, 1048447, 1015423, 783421, 131071, 9343, 5503, 2207, 127],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : Covers (1482847828965183972537073031171381644119150679766797959664384799020837199979479040,925736959454313099619666724909545671781046651018487655538257997216667074339066315,[1015423, 783421, 524287, 131071, 9343, 8191, 5503, 2207, 127],1015423,5) :=
  node (add c75 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : Covers (1864032149665039572508192976520939907904745404313602136580277592391680,1163711692390999117124427660033966977061569214321993702990375926457305,[524287, 391711, 131071, 9343, 8191, 7933, 5503, 2207, 127],524287,5) :=
  node (add c76 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : Covers (2379049667457238882593910877118247196419044796715271214973583360,1485237098092677699104946297271621512762029486135486382107735015,[262111, 131071, 12241, 9343, 7933, 5503, 2207, 127],262111,5) :=
  node (add c74 (add c73 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : Covers (9076462227815738625449849213764525074849853485209647841280,5666443217158675901068426343311122054251937103499991919865,[131071, 12241, 9343, 8191, 7933, 5503, 2207, 127],131071,5) :=
  node (add c78 (add c77 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : Covers (69247911283994587901686471662632179831312969094922240,43231860725550853362440405149202508977973290075607815,[12241, 9343, 8191, 7933, 5503, 2207, 127],12241,5) :=
  node (add c79 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : Covers (10073965458785912959043835409036934790582891938694917731432700110763458560,6289175066175112598883987744719862068484107261060296904112827216537726405,[282487, 131071, 63463, 16381, 12241, 5503, 127, 73],282487,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : Covers (35661569549099122649612852259341758908636444516917241551615290245120,22263591125167220434511987258599022498324196373851883110064630289315,[131071, 63463, 35311, 16381, 12241, 5503, 127, 73],131071,5) :=
  node (add c81 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : Covers (2037463453210111825489116525038471206305476921971624929363885040013247397232640,1271979235479436078837034487320921261749113803208541518731876180126152372543145,[524287, 131071, 97927, 70621, 16381, 7933, 5503, 127, 73],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : Covers (3886153131885741854646904993130628979311899036353349550941248016382689280,2426112483199919278633714906760841412716916122674301515642913480834261335,[131071, 97927, 70621, 16381, 7933, 5503, 127, 73],131071,5) :=
  node (add c83 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : Covers (169869664110194414429737524107028873843078288728611819751155607190876694054992011624096449579121199022080,106048796193853574899877440366139393897806776018436565301747269400239860943423652532498071978326094501485,[33554167, 1048573, 391711, 141241, 16381, 7933, 5503, 127, 73],33554167,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : Covers (1207015263888786422601226438590138775197502146365347827667347761645428445884745528094228480,753533897454452997542586616036513716291095288227912311768610695913239462757802239176573605,[1048573, 391711, 141241, 131071, 16381, 7933, 5503, 127, 73],1048573,5) :=
  node (add c85 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : Covers (1151101652233210457822935184917935000483992685652464993092855403286204355519730155520,718627980554957067884245175144232892026683204915549333969700436605977326097279101385,[524287, 391711, 141241, 131071, 16381, 7933, 5503, 127, 73],524287,5) :=
  node (add c86 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : Covers (1583316227227845076586851218363904487534132718535849048010440601724343749181440,988458654157552973278944441601141566733284624764309312808500846429213899103705,[282481, 131071, 16381, 12241, 7933, 5503, 127, 73],282481,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : Covers (2323981751317783800948523536372006219692184614123884685055681373765110312468480,1450855489981270696165499587444809104792925975486439369209372019323193192952465,[391711, 149503, 131071, 70621, 16381, 7933, 5503, 127],391711,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : Covers (5605016345210827863675742944201416329302867858963930615084998696286289920,3499204031979329488634437153653313202421701370231305159669148885869187305,[141241, 131071, 16381, 12241, 7933, 5503, 127, 73],141241,5) :=
  node (add c88 (add c87 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : Covers (39683779224386711202586645220270290206191273551521010854313863413760,24774704455358780301997558454367451394578779322089939604428946877105,[131071, 70621, 16381, 12241, 7933, 5503, 127, 73],131071,5) :=
  node (add c90 (add c89 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : Covers (42762881051718352231412833741771059641287749168120808525733937807360,26697011787346777613922508820817062526582549688575696833541736050455,[141241, 16381, 12241, 7933, 5503, 127, 73],141241,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : Covers (272076183693688374707129304957136222142306858191812450802728960,169859016297786851664456571313250242222339009955305774046620765,[63463, 35311, 16381, 12241, 5503, 127, 73],63463,5) :=
  node (add c82 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : Covers (302763208193868341084187661897814103745966137325447165331374080,189017436773647719953289121578132854670970537510890583000274255,[70621, 16381, 12241, 7933, 5503, 127, 73],70621,5) :=
  node (add c91 (add c92 (add c84 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : Covers (317965246315918936330492346685693926065968345177901579653611520,198508322357246859231327711022010158909982467758460257846551885,[74167, 35311, 16381, 12241, 7933, 5503],74167,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : Covers (4287094789072361885590717650276317631134294374634634608640,2676504676705905041748051168606120766782834249173625168155,[35311, 16381, 12241, 7933, 5503, 127, 73],35311,5) :=
  node (add c93 (add c94 (add c95 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : Covers (1494514176106980243804518913047530631487442853107153998494382837472673314897920,933019914050706497094676145051787628289283259341119661574759206015878151501305,[524287, 131071, 70621, 63463, 18541, 12241, 8191, 5503],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : Covers (21748043598301304792469002321704911177038489449582324574212293918720,13577356179205158620726792519298124286996868050796453658954599593465,[70621, 63463, 18541, 12241, 8191, 5503],70621,5) :=
  node (add c97 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : Covers (1662851409166386723972410010742122585246940413454547223438496733224646203146240,1038119280451288143569467163157357080608507273216340070615755625338725941283655,[262111, 141241, 131071, 18541, 12241, 7933, 5503],262111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : Covers (1792079690224557649253656164748108717364051328720041084617848225929238297968640,1118796893152749507207429881675524436163960089601065806042513533584277815962505,[282481, 131071, 18541, 12241, 8191, 7933, 5503],282481,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : Covers (33558275770428119496358635751921066143719670912938010224748857917440,20950628847691151824715387092279082568626479958563955650701149872985,[97927, 70621, 18541, 8191, 7933, 5503],97927,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : Covers (307949981568085083861530434166476610362755082687863903234293760,192256640081635188127140546286488782189389389144821705426921165,[63463, 35311, 18541, 12241, 8191, 5503],63463,5) :=
  node (add c98 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : Covers (4852356951469889762093949863961877763184720198661664931840,3029428802320016200418205037368053545993561431776337478955,[35311, 18541, 12241, 8191, 7933, 5503],35311,5) :=
  node (add c102 (add c101 (add c99 (add c100 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : Covers (139338522448212563505696789885772374860222076038833691256799650791465135991485890560,86988903204808376827916573232388893925213693016483901050553927261775889561644497365,[262111, 141241, 131071, 63463, 24481, 5503, 127, 73],262111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : Covers (3763747136521742172251727177451505273212220126405948234356845380779376640,2349729254778553291574209940092282369979703397748349363679489509361726115,[131071, 70621, 63463, 24481, 8191, 5503, 127, 73],131071,5) :=
  node (add c104 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : Covers (406602925722676034036133539492162677968987700052005397421096960,253850105487218113399521477462894767098777931915990516722747265,[63463, 35311, 24481, 8191, 5503, 127, 73],63463,5) :=
  node (add c105 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : Covers (5085982092164266503027264597733683079890612328145658839040,3175304103872094710084709691440193925870103595107707089255,[28031, 24481, 8191, 7933, 5503, 2207, 127],28031,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : Covers (121406173229280751177806911256125895761619120260382720,75798042443032059181219766322282596550163808704755605,[16381, 12241, 7933, 5503, 2207, 127, 73],16381,5) :=
  node (add c96 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : Covers (181434863447640785638815089816412781103403693212958720,113278302731693293499508033657029500405626042421166105,[24481, 8191, 7933, 5503, 2207, 127, 73],24481,5) :=
  node (add c107 (add c106 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : Covers (137413823954176760367409092205535731852761673047736320,85792778520008388332763304278215104244953737695798405,[18541, 12241, 8191, 7933, 5503, 2207],18541,5) :=
  node (add c103 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : Covers (7410949409674078328519528217319368560714144808960,4627192628229782014603489794413198006847189347705,[12241, 8191, 7933, 5503, 2207, 127, 73],12241,5) :=
  node (add c108 (add c109 (add c110 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : Covers (8906960822640929733849957004805111181873709699852684915275606267758974095851520,5560584284092232806965858355922238848018280853622990705093257939939360358448005,[1048573, 131071, 35311, 24481, 16381, 9343, 5503, 3967, 127],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : Covers (16201698256468954621669615110737951070462243225610723044638022696960,10114692120842668359560547900848626168114273453465375017923268023255,[131071, 35311, 24481, 16381, 9343, 5503, 3967, 127],131071,5) :=
  node (add c112 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : Covers (5048980805280079336899378084721692960085561713711372042240,3152222764964486424436158082476614940634314936345541402505,[35311, 16381, 12241, 9343, 5503, 3967, 127],35311,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : Covers (712954980245193363770203093824083196987310080,445194280276702784917306380455167811999440355,[9343, 8191, 6121, 5503, 3967, 2207, 127],9343,5) :=
  node (add c114 (add c113 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : Covers (73897803492942759737939590903507860848640,46149155223166079193894588232112209636055,[7933, 6121, 5503, 2207, 127, 73],7933,5) :=
  node (add c111 (add c80 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : Covers (9347537485229958572588047045408849920,5838273512730653788624940038272774805,[6143, 5503, 3967, 3061, 2207, 127, 73],6143,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : Covers (160848217425351179788275773414500685922771200838205440,100423669881938627652708783162940169327947626092810395,[24571, 12241, 8191, 6277, 3967, 2207, 127],24571,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : Covers (164947600192604044360563148133118903044802291727073280,102983279799687573966543040196420876200778249354060035,[24571, 12553, 8191, 6121, 3967, 2207, 127],24571,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : Covers (6545996151121242869456119705945819873138987499520,4087081107074951269899832451383344972852046155745,[12241, 8191, 6277, 6143, 3967, 2207, 127],12241,6) :=
  node (add c118 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : Covers (517875806878542860243480653051783088827269120,323367885405034018192216772167076960188394035,[7933, 6277, 6143, 6121, 2207, 127],7933,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : Covers (2729617387825581642401137883554456782366500723363602759680,1704099494449025357562675071279465347582013955681750854665,[35311, 12241, 9343, 8191, 7933, 6143, 127, 43],35311,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : Covers (103441308737763567041904031073558313848693432191549440,64581546872042238172838018544453871990645745091093115,[16381, 9343, 7933, 6143, 6121, 2207, 127, 43],16381,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : Covers (40628024020361238339967589567263742614911561626917055453574293892637042873197746194485828145643520,25363876540848938015500249062559918958817704480282425725773655559122103005948187061755975754774065,[4194271, 1129951, 1048573, 1015423, 24481, 16381, 6143, 127, 73, 43],4194271,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : Covers (8175419173730399277195237237440330878610983986212012222060298501898064803921920,5103884776550333810862748297780914701679487735980918811584658582413889618764805,[1015423, 524287, 131071, 35311, 24481, 16381, 6143, 127, 73, 43],1015423,6) :=
  node (add c124 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126 : Covers (8051236895848826970009805989852840664206266531234255071832356239263662080,5026363177267339631722689261303825796421282299082174435269497128205575035,[524287, 131071, 35311, 24481, 16381, 7933, 6143, 127, 73, 43],524287,6) :=
  node (add c125 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c127 : Covers (6451733986242500096142733028331265228776613909934929024645910110365695575854195671040,4027789795461412428852703260869088277514210890005525837555387190861001722086213070105,[1015423, 786271, 524287, 131071, 35311, 16381, 12241, 127, 73, 43],1015423,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c128 : Covers (6353733993132425564239896859175344711939656645829652465025358973557544016936960,3966612727367227676399592348084579803209313645648686151047777321235585290156135,[786271, 524287, 131071, 35311, 16381, 12241, 7933, 127, 73, 43],786271,6) :=
  node (add c127 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129 : Covers (8080834613381152532762068163657544350987516592005886595256296769511751680,5044841698812785510847522480270262801514126358022470816102561739191176185,[524287, 131071, 35311, 24571, 16381, 12241, 7933, 127, 73, 43],524287,6) :=
  node (add c128 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c130 : Covers (15412968851816468301319252326312149717307122406017087164414018191360,9622290270048247450056023666942462432816618298799075346332374709255,[131071, 35311, 24571, 16381, 12241, 7933, 127, 73, 43],131071,6) :=
  node (add c129 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131 : Covers (303712949239466092696330386928896247972807655655976689268162560,189613653846502749368482049350771622382669187380600285293183965,[63463, 35311, 16381, 12241, 6143, 127, 73, 43],63463,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132 : Covers (4785594183150543500194289470075889448708049534475871191040,2987782705615913987181224482781646351144275993580515974555,[35311, 16381, 12241, 7933, 6143, 127, 73, 43],35311,6) :=
  node (add c131 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c133 : Covers (3330075336100338550259800658662912197939912583856510730240,2079035112562335322676499299550503596442072029630054600855,[24571, 16381, 12241, 7933, 2207, 127, 73, 43],24571,6) :=
  node (add c130 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c134 : Covers (3317878250789861972467053545718110712598280151309421117440,2071419909268590250068917803601639271681997694736614980405,[24481, 16381, 7933, 6143, 2207, 127, 73, 43],24481,6) :=
  node (add c126 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135 : Covers (17381303494391250945426660400082712146183940464828909139631496232960,10851193786969375360840433329378811493599687347002372027964485887605,[131071, 35311, 24481, 18541, 8191, 7933, 6143, 43],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c136 : Covers (1791140839987769995842722180906326124438403252105547187460912538853722596311040,1118207014744926047572197682938806284154108259406700438683982256559614400941655,[391711, 262111, 131071, 35311, 24571, 18541, 7933, 43],391711,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c137 : Covers (4928059692956367677005370446851480427170766559506187651462709322532782080,3076590282119640224816429902321463354989828507269769451281394024970428785,[282487, 131071, 24571, 18541, 12241, 8191, 7933, 43],282487,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138 : Covers (17445200125160600368884237372389200345397916228321867305735851868160,10891086252180242718484142287331676696590740484587855197872447316055,[131071, 35311, 24571, 18541, 12241, 8191, 7933, 43],131071,6) :=
  node (add c137 (add c136 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c139 : Covers (3769152538272035001765182750148194236003043531306764861440,2353176852574217643473840028872833598781054728122266183655,[24571, 18541, 12241, 8191, 7933, 2207, 43],24571,6) :=
  node (add c138 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c140 : Covers (3755347242470127010956177929721963669454114916712201584640,2344557507951219817259496062302545249756176012338170951205,[24481, 18541, 8191, 7933, 6143, 2207, 43],24481,6) :=
  node (add c135 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141 : Covers (1461819375954850335034715820752951548638507238145783045635554447238103040,912615405210732486873856774996772136455955233134360727647870100593506565,[131071, 63463, 35311, 24571, 24481, 8191, 127, 73, 43],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c142 : Covers (120459224100222510396940899528709185202814780850731105085321849149017555103719096320,75202267109317430153817987985797680990605144670167880816065063583091006424325036785,[524287, 141241, 131071, 24571, 24481, 8191, 7933, 127, 73, 43],524287,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c143 : Covers (243197495237458229353716871619160579664619251723752790844694273278483292487680,151827684207805673152339207606344710711898588762920442504707730482615367971065,[149503, 131071, 70621, 24571, 24481, 8191, 7933, 127, 43],149503,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c144 : Covers (1626695574950892480159172140004017147799518753503269416501861309921361920,1015549415114115925114139566472543766425413461689199832141881637710382855,[131071, 70621, 24571, 24481, 8191, 7933, 127, 73, 43],131071,6) :=
  node (add c143 (add c142 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c145 : Covers (4976614844244200243404983501732719840676653636794963722240,3107066637606894025666527034509241105213257148975848036355,[24571, 24481, 8191, 7933, 2207, 127, 73, 43],24571,6) :=
  node (add c144 (add c141 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c146 : Covers (12730069305968025394423533114612829155409382620910047937401989365760,7947477400962642279025930205440371153123074854060942137173249478655,[70621, 25111, 24571, 12241, 8191, 7933, 127],70621,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c147 : Covers (9052838218746653611604580443517395511922205743073609180031756533760,5651722045195407285297025542649082846192972943540796293892436556655,[50221, 35311, 24571, 12241, 8191, 7933, 127],50221,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c148 : Covers (202531940592715295596816844446228220766590169167953920,126452591982698873699341786435604619478786258148868505,[24481, 8191, 7933, 6143, 2207, 127, 73, 43],24481,6) :=
  node (add c145 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c149 : Covers (135523170116406419919412366053349837129249250523217920,84613369930500806750905510542936941778603721038218005,[16381, 12241, 7933, 6143, 2207, 127, 73, 43],16381,6) :=
  node (add c132 (add c133 (add c134 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c150 : Covers (203276482486896505326565783095037980584782846041784320,126917472227723296665435522834412038119899397450097955,[24571, 12241, 8191, 7933, 2207, 127, 73, 43],24571,6) :=
  node (add c146 (add c147 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c151 : Covers (6314327233412499514217069409935191908722587729920,3942466691413359268227703958516199987219690195415,[9343, 8191, 7933, 6143, 6121, 2207, 127, 43],9343,6) :=
  node (add c123 (add c122 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c152 : Covers (675762760425139074723573352946831325847879680,421970105042637190220240175373670126000180905,[8191, 7933, 6143, 6121, 2207, 127, 73, 43],8191,6) :=
  node (add c151 (add c148 (add c149 (add c150 (add c139 (add c140 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c153 : Covers (1426180512318227698852923772723089014214118621862236471285436815575614482208260699308687360,890357501141868302382444710549308254099287255348297216860808030988509974869052769382697765,[16777183, 131071, 126943, 70621, 24481, 16381, 9343, 6143, 127, 43],16777183,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c154 : Covers (1237016767271769572918128188220360096612363210699685394849030981959024640,772270913565858754218019836209069918531886389225226812388579309163201915,[126943, 70621, 24481, 16381, 9343, 6143, 127, 43],126943,6) :=
  node (add c153 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c155 : Covers (1241564251507308305928610646227868976960991292104920738592859622935101440,775110028888800108242758277664027489410031472147912585564306286730486265,[126943, 70621, 24571, 16381, 12241, 9343, 127, 43],126943,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c156 : Covers (3907518827247349416527873497755233992755020132825211863040,2439591102016442544610349053201829788897630714978468897255,[24481, 16381, 9343, 6143, 3967, 2207, 127, 43],24481,6) :=
  node (add c154 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c157 : Covers (85173022488673944381594826436454666731520,53191743986214192640897538809236118240285,[8191, 6143, 6121, 3967, 2207, 127, 73, 43],8191,6) :=
  node (add c156 (add c155 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c158 : Covers (31171560364191164615943281450539922073148692625645402234584280596480,19460542901229802301222388586208098735035505659024050900599666974605,[131071, 63463, 35311, 12553, 12241, 8191, 127],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c159 : Covers (16795333374327914638573809986877673161696677937380444310080040468480,10485332378846196857540007357436825390566505521022480172206278134855,[70621, 63463, 12553, 12241, 8191, 127],70621,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c160 : Covers (725597318848031340164407215120053637854967546138249740942471994563629397635372154880,452988661641239313653681367448093492094658160891362528689960420735390504747035247945,[524287, 282481, 131071, 12553, 12241, 8191, 7933, 127],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c161 : Covers (1284168097359425377260681303817458595914744706601155625187431593805500026716160,801704364292344512916026134442727663089417537165576115649743911476237469745785,[262111, 141241, 131071, 12553, 12241, 7933, 127],262111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c162 : Covers (4899310589974611529654045994908507034835279218811636343194632805081415680,3058644483796347779818573560219630855207975007403642409703308565745952935,[141241, 131071, 12553, 12241, 8191, 7933, 127],141241,5) :=
  node (add c161 (add c160 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c163 : Covers (25916006029893861476211018284302230829740203533527545543891311656960,16179461164194436438055564667471061878921673828170247480006369048295,[97927, 70621, 12553, 8191, 7933, 127],97927,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c164 : Covers (264643473060757510377124196188038465298384563490804933664440320,165219614245248362944392911734976685479200566015197519376743585,[70621, 12553, 12241, 8191, 7933, 127],70621,5) :=
  node (add c163 (add c162 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c165 : Covers (182749467506258988219982339776532240317062932121995624662958080,114091628947452272209529872510720720759606547668018541615746795,[48767, 35311, 12553, 12241, 8191, 7933],48767,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c166 : Covers (106120395295320807680392085602134324414343629640826880,66254857471057856338583794581581087722762770124239035,[12553, 12241, 8191, 7933, 2207, 127],12553,5) :=
  node (add c164 (add c165 (add c158 (add c159 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c167 : Covers (10623857084590097721967147198678302720,6635580421424063069641931219689237265,[6277, 6121, 3967, 2207, 127],6277,5) :=
  node (add c166 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c168 : Covers (1692235916627922542524234979082240,1057126082750368499226052448572445,[6121, 3967, 2207, 127, 73, 43],6121,5) :=
  node (add c167 (add c157 (add c121 (add c120 (add c119 (add c152 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c169 : Covers (1521409095903313569757169115463680,950394516153451699271518808118635,[5503, 3967, 3061, 2207, 127, 73],5503,5) :=
  node (add c117 (add c116 (add c71 (add c72 (add c70 (add c115 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c170 : Covers (8692347119149397491086316119903222337669284495360,5427603855564237191981909276028858779310108752035,[9343, 8191, 7873, 6143, 6121, 5503, 2207],9343,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c171 : Covers (276418803761503192179718225920,172704800318635598631931457045,[3967, 3061, 2207, 127, 73, 43],3967,5) :=
  node (add c168 (add c169 (add c30 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c172 : Covers (9668958276724940183219177517041064508928213596222273198129985734634905711823112193966080,6036284614748790970594110943092108615072123878897862168947617102189631143232167579121645,[786271, 524287, 182431, 131071, 24481, 16381, 9343, 5503, 127],786271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c173 : Covers (495250356739359885988661821440,309482862701278615481106089665,[5503, 3061, 2851, 127, 73],5503,4) :=
  node (add c172 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c174 : Covers (21266761333706021928960,13294615262859762228815,[2063, 1531, 127, 73, 31, 23],2063,5) :=
  node (add c25 (add c26 (add c24 (add c23 (add c22 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c175 : Covers (10303663436873072640,6444311809432749505,[1531, 127, 73, 43, 31, 23],1531,4) :=
  node (add c174 (add c171 (add c170 (add c173 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c176 : Covers (990431131600464660417751328270599506353393786779158114975602442240,618321382244492313862338170026451873375594754618968892979473639865,[2096893, 1048573, 131071, 6143, 5503, 1531, 1487, 1471, 127, 73],2096893,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c177 : Covers (1760130484195543710267134723942608143195626151977911560241214914560,1098841371391510689240532234890164459589617887058003562463499233585,[2795521, 1048447, 524287, 131071, 6143, 1531, 1487, 1471, 73],2795521,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c178 : Covers (472332474412375952440968083398874481186647387411646995496960,294875028074628659575065666214943668263280365101590254237805,[1048573, 1048447, 131071, 6143, 5503, 1531, 1487, 1471, 127, 73],1048573,6) :=
  node (add c176 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c179 : Covers (450452208821099848404564754989990674179073091085271040,281215545388474297521551352375984951227315947579796785,[1048447, 524287, 131071, 6143, 5503, 1531, 1487, 1471, 127, 73],1048447,6) :=
  node (add c178 (add c177 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c180 : Covers (429637148262097737231188151429532675134172692480,268221040632930703718501128217244125098661112655,[524287, 131071, 8191, 6143, 5503, 1531, 1487, 1471, 127, 73],524287,6) :=
  node (add c179 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c181 : Covers (69104700940375798044929556480,43148282803744414280149056485,[3061, 1487, 1471, 127, 73, 43],3061,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c182 : Covers (124216941206998168660774748160,77571055298597030964933112655,[5503, 1531, 1487, 1471, 127, 73],5503,5) :=
  node (add c180 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c183 : Covers (19147375171358140947075515722047160320,11953797701076289249028828410712210545,[33023, 8191, 3061, 1523, 1471, 73, 31],33023,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c184 : Covers (21192915978182012109299426195260047360,13230877260456029080981519160583290665,[36551, 8191, 3061, 1471, 73, 43, 31],36551,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c185 : Covers (14559983203220253011838673413640028160,9089780276526260464899097908166863065,[25111, 8191, 3061, 1523, 1471, 31],25111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c186 : Covers (579801815993160760267548320071680,361984002091762990916295564022415,[8191, 3061, 1523, 1471, 73, 43, 31],8191,5) :=
  node (add c183 (add c184 (add c185 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c187 : Covers (899926681916242491724550501353038513438720,561821669481526195170984769996243277813635,[131071, 9137, 8191, 3967, 1531, 1471, 73, 43],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c188 : Covers (126457801234872114055193793711004225421335593127772160,78946984566034274562257709356101050777311155362162605,[524287, 262111, 131071, 9343, 3967, 1531, 1523, 1471, 43],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c189 : Covers (387653332837173703985777464821162224993866386914672640,242010694926404620591849951717017317077181733693097835,[803497, 524287, 131071, 8191, 3967, 1531, 1523, 1471],803497,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c190 : Covers (254922624098426119799702102521804635594810562046853120,159147248860043600215288237589054795536501711884375565,[528383, 524287, 131071, 9343, 8191, 3967, 1531, 1523, 1471],528383,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c191 : Covers (482457122279300886854450745143313642341196103680,301196762310754888433746425583440034097428781555,[524287, 131071, 9343, 8191, 3967, 1531, 1523, 1471, 43],524287,5) :=
  node (add c189 (add c190 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c192 : Covers (241199114293808200941455447599419070093795000320,150579710284699553035375108206194414084864120915,[262111, 131071, 9343, 3967, 1531, 1523, 1471, 43],262111,5) :=
  node (add c188 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c193 : Covers (920213932570077680310155382429721150095360,574488328550497892249371862326245041546765,[131071, 9343, 8191, 3967, 1531, 1523, 1471, 43],131071,5) :=
  node (add c191 (add c192 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c194 : Covers (449908413792476943952379953404708158177280,280884595426594038710826409252161236964655,[36551, 16381, 3967, 1531, 1471, 73, 43],36551,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c195 : Covers (12308722198305891441025934378548592640,7684730798790567664655588335535586905,[16381, 3967, 1531, 1523, 1471, 73, 43],16381,5) :=
  node (add c194 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c196 : Covers (7020675144730206911545985278547066880,4383031551987074884981207607527561715,[9343, 8191, 3967, 1531, 1523, 1471, 43],9343,5) :=
  node (add c193 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c197 : Covers (558748022911599832105481687531520,348850959421533162736619951539505,[6091, 3967, 1531, 1471, 73, 43],6091,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c198 : Covers (751356500934311527348671369707520,469124644331272063039838125605005,[8191, 3967, 1531, 1523, 1471, 73, 43],8191,5) :=
  node (add c195 (add c196 (add c187 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c199 : Covers (727693173634378376218793780183040,454348163042361283859728464219815,[7933, 1531, 1523, 1471, 73, 43],7933,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c200 : Covers (29045795796363186060756625557997376765658231443221527920640,18133153518988824930869217574380993436200723510001331923565,[1048573, 131071, 63487, 8191, 6091, 5503, 1531, 1471, 73],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c201 : Covers (52834095544181319194153876900769322431644958720,32984171384516424302002616137930152405543876815,[131071, 63487, 8191, 6091, 5503, 1531, 1471, 73],131071,5) :=
  node (add c200 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c202 : Covers (3385185500258294182342519124943298256494378044088703278162925857013760,2113355351784052172228095211572014778189700863902046208491460648016815,[1048447, 524287, 253951, 194911, 149503, 131071, 5503, 1531, 1471],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c203 : Covers (3228758603438886985661205062094923407259471184158588006427525120,2015700699972485182587288829642332686525595346166326202937736145,[524287, 253951, 194911, 149503, 131071, 8191, 5503, 1531, 1471],524287,5) :=
  node (add c202 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c204 : Covers (3494378367514176462437414008275475312268987803996688302510328543969280,2181524211814748437339894701123516306651256422848397478240900397104685,[1048573, 262111, 194911, 149503, 131071, 5503, 1531, 1471, 31],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c205 : Covers (4752248931185791545382723644921210251041237753193992028160,2966811639827824616372741904416196352716555495818603403695,[195967, 194911, 149503, 131071, 8191, 5503, 1471, 31],195967,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206 : Covers (14277028782575420038275680834865325448268850127446785092769160903946970071040,8913079896752760948004721447726284587562110914060815513808502832028868417395,[4194271, 1048573, 253951, 195967, 149503, 8191, 6091, 5503, 1471],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c207 : Covers (3403525858411064451266719277811978086155240706287837608844156616048640,2124805209675520376146154574786097347186670373638698120370046168815055,[1048447, 524287, 253951, 195967, 149503, 131071, 6091, 5503, 1471],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c208 : Covers (4341394265294768555589721300893244266725284810930760113748705280,2710318126191779971017479710210293627732045093993503032475946035,[524221, 253951, 149503, 131071, 6091, 5503, 1531, 1471],524221,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c209 : Covers (24250127220698234126912167521846476215715003231109120,15139343051778231112242070881404503578237945653189585,[194911, 149503, 131071, 8191, 5503, 1531, 1471, 31],194911,5) :=
  node (add c205 (add c204 (add c203 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c210 : Covers (24381510277385648628010197652895718329508895056199680,15221365853275723875885619100082583090315864655245745,[195967, 149503, 131071, 8191, 6091, 5503, 1471, 31],195967,5) :=
  node (add c207 (add c206 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c211 : Covers (4007278211558999252976511840050335904822552017224572254224000346245595314397034090375778177575876034560,2501724175941900239108562328700439865926296549127204130765887104863228290679524023616382367476517223065,[12050431, 8126431, 4194271, 2096893, 1048573, 195967, 194911, 5503, 73],12050431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c212 : Covers (31786767786720031205738466160913488943715470844887040,19844495694586895355763709787871790885243476691562065,[195967, 194911, 131071, 8191, 5503, 1471, 73, 31],195967,5) :=
  node (add c211 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c213 : Covers (109909032678791506877052211914667432462704967680,68616449019869716225208113723322462210414499895,[132071, 131071, 8191, 6091, 1531, 1471, 73, 31],132071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c214 : Covers (124415773378233429070104290766327759274518773760,77673107478686329207905510111817719770756630735,[149503, 131071, 8191, 6091, 5503, 1531, 1471, 31],149503,5) :=
  node (add c209 (add c210 (add c208 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c215 : Covers (832190264997815637508724119530766797373440,519542132791223782853223748766364017917745,[131071, 8191, 6091, 5503, 1531, 1471, 73, 31],131071,5) :=
  node (add c213 (add c214 (add c212 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c216 : Covers (311055492117103452398890778076563468451840,194191610864148776966394432603802058440145,[48991, 8191, 6091, 5503, 1471, 73, 31],48991,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c217 : Covers (448297807548261768594482365660311752540160,279873590420382370134641295398270130029665,[70607, 8191, 6091, 5503, 1531, 73, 31],70607,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c218 : Covers (604638239412475424127432368096572751216640,377478746998504871900690090247038717872945,[95231, 8191, 6091, 5503, 1531, 1471, 73],95231,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c219 : Covers (6349107856733822918004792171713003520,3963822148234344613630961454222246095,[8191, 6091, 5503, 1531, 1471, 73, 31],8191,5) :=
  node (add c215 (add c216 (add c217 (add c218 (add c201 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c220 : Covers (839293661875669612090216840183360341934080,523977560620011114442185764024261067487885,[131071, 8191, 6143, 5503, 1531, 1523, 1471, 73, 31],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c221 : Covers (9738355845916093457950882805726576640,6080116619759231936488930038876776435,[9343, 8191, 5503, 1531, 1523, 1471, 31],9343,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c222 : Covers (781653134036501508290150053969920,488055430989243993096422731078285,[6143, 5503, 1531, 1523, 1471, 73, 31],6143,6) :=
  node (add c220 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c223 : Covers (4571533177009809117751912059917947186782917823037440,2854007106180691591088957186053276710942239139278065,[131071, 100447, 48991, 8191, 6143, 6091, 1471, 31],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c224 : Covers (237455292447283566367445531010138006010830746950314251779824880189440,148242336401329235456804090691558049858009096857296807951387556465295,[524287, 262111, 253951, 149503, 131071, 48991, 6143, 6091, 1471, 43],524287,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c225 : Covers (45511440516583795772458506490103806813305569280,28413064662764359225153137336637995270562974895,[131071, 48991, 8191, 6143, 6091, 1471, 73, 43, 31],131071,6) :=
  node (add c224 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c226 : Covers (347224735386534086398761798783140615946240,216776134024798462094232418587162646737745,[48991, 8191, 6143, 6091, 1471, 73, 43, 31],48991,6) :=
  node (add c225 (add c223 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c227 : Covers (7087376212167988373586744749819166720,4424815456406247312654006217206479695,[8191, 6143, 6091, 1531, 1471, 73, 43, 31],8191,6) :=
  node (add c226 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c228 : Covers (4075286047129302315310275345814259639275875132240413088660120641165658547004807388856320,2544181169345560051557297889946566681554536153613124349810681020601620741599124470393995,[16252861, 1048573, 194911, 131071, 48991, 16381, 9343, 1471, 43],16252861,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c229 : Covers (250742672098569612866353959432760804790926984566805101074513562052373209531023360,156537434815049488921199651553444447814728505560536348019630575847638193767800295,[8126431, 1048573, 194911, 131071, 48991, 16381, 9343, 1471, 43],8126431,5) :=
  node (add c228 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c230 : Covers (30855198455923782155114810464513922566622963751718478795431200562851348480,19262753208025698971811814012011478078719736322198065549271331516583133945,[1048573, 253951, 194911, 131071, 48991, 16381, 9343, 1471, 43],1048573,5) :=
  node (add c229 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c231 : Covers (8650858331301264634313951093741143721697607680,5400795220933236067961191490843460300725928845,[48991, 16381, 9343, 6091, 1471, 43, 31],48991,5) :=
  node (add c230 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c232 : Covers (128309858945089261515414426950726194298880,80104595113454350894877145072415390513585,[11903, 9343, 8191, 6091, 1531, 1471, 43],11903,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c233 : Covers (10778717989338815651496507640349982720,6729781997265760807769230032127647695,[9343, 8191, 6091, 1531, 1471, 43, 31],9343,5) :=
  node (add c232 (add c231 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c234 : Covers (884027239878786226299953133649920,551988271310552977690386547974155,[6277, 6091, 1531, 1471, 31],6277,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c235 : Covers (127222189784586834031599943680,79449036462517335682308762995,[5503, 1531, 1523, 1471, 73, 31],5503,5) :=
  node (add c222 (add c221 (add c219 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c236 : Covers (140813513838608828655615344640,87938230254986932880418440015,[6091, 1531, 1471, 73, 43, 31],6091,5) :=
  node (add c234 (add c227 (add c233 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c237 : Covers (91718322867957950115804610560,57273183290351857287246749555,[3967, 1531, 1523, 1471, 73, 43],3967,5) :=
  node (add c197 (add c198 (add c199 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c238 : Covers (70776588866352631868597207040,44192894895832375890159390065,[3061, 1523, 1471, 73, 43, 31],3061,5) :=
  node (add c186 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c239 : Covers (145112810223044357567293685760,90623587475053846279820480705,[6277, 1531, 1523, 1471, 31],6277,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c240 : Covers (142015467666515535663181332480,88688975284252951680251268595,[6143, 1531, 1523, 1471, 73, 43, 31],6143,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c241 : Covers (7552654650245240798642101201872377031677706240,4715131906062595382801029549121067331581029395,[131071, 9343, 8191, 6091, 3967, 2063, 1471, 383],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c242 : Covers (34671745035770394449018880,21660821637743621353765855,[2297, 1523, 1471, 73, 43, 31],2297,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c243 : Covers (59868356963419027490734080,37409002802319959038044905,[3967, 1523, 1471, 383, 73, 43],3967,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c244 : Covers (31141201807584897364131840,19454190264982625534531545,[2063, 1523, 1471, 383, 73, 31],2063,6) :=
  node (add c241 empty) (by decide +kernel)

private theorem c245 : Covers (15166992579077162926080,9479582671675574521855,[1531, 1471, 127, 73, 43, 31],1531,4) := Profile267Arm383.reaches1471

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c246 : Covers (14731387048085390622720,9207145285944859120835,[1487, 1471, 383, 127, 73, 43],1487,5) :=
  node (add c181 (add c182 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c247 : Covers (9900125704358461440,6191758766607168205,[1471, 383, 127, 73, 43, 31],1471,4) :=
  node (add c246 (add c242 (add c243 (add c244 (add c235 (add c236 (add c237 (add c238 (add c239 (add c240 (add c245 empty))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c248 : Covers (4373351041833774044652959653890948722074920010383360,2730266764585636116283711930135224139866599662710115,[524287, 131071, 12241, 8191, 2207, 1487, 127, 73, 43],524287,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c249 : Covers (63640633624654933295866935133976930549760,39730989412741134014512623938410772720995,[12241, 8191, 2207, 1487, 127, 73, 43],12241,6) :=
  node (add c248 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c250 : Covers (625860772481282489993733152146886858641559822981369671188480,390723134470664318142150567961767633391438182691815983470915,[524287, 131071, 12241, 9343, 8191, 6143, 5503, 1487, 127, 23],524287,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c251 : Covers (392348942504780081490698886253179010837825761186938880,244945980702109899877349033450392169897218918376954515,[24571, 16381, 12241, 5503, 1487, 127, 73, 23],24571,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c252 : Covers (18072641547660822704802765275111285301927204618240,11283406363378890853489760560564805081421069231865,[18541, 12241, 8191, 6143, 5503, 1487, 23],18541,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c253 : Covers (743953022864549596977603228338173770769367040,464490168674192423232470837795064213765648595,[9343, 8191, 6143, 6121, 5503, 1487, 127, 23],9343,6) :=
  node (add c250 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c254 : Covers (287404197796861844858056212480,179544961959020774853019969235,[6121, 1487, 127, 73, 43, 23],6121,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c255 : Covers (33852727436500227651010560,21149000495002682220254545,[2207, 1531, 1487, 127, 73, 43],2207,6) :=
  node (add c249 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c256 : Covers (15331851194067132088320,9582691660626498513935,[1531, 1487, 127, 73, 43, 23],1531,5) :=
  node (add c255 (add c254 (add c253 (add c252 (add c251 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c257 : Covers (10007735766362357760,6259106244693989885,[1487, 383, 127, 73, 43, 23],1487,5) :=
  node (add c256 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c258 : Covers (159926529419221510445208698880,99854528271762058374880641935,[6121, 827, 127, 73, 43, 31],6121,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c259 : Covers (42356243325800279222749781755474033634181120,26442908918106607520817088630092852362958185,[253951, 131071, 8191, 5503, 3307, 1531, 127, 73],253951,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c260 : Covers (155333785854114141354527293440,96987499573473038903972637335,[5503, 3307, 1531, 127, 73, 31],5503,6) :=
  node (add c259 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c261 : Covers (186325411810497252991162122240,116343940371323720995482144635,[5503, 3967, 1531, 827, 127, 73],5503,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c262 : Covers (33852727436500227651010560,21141911752012306195799045,[3967, 1531, 827, 127, 73, 43],3967,6) :=
  node (add c261 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c263 : Covers (5524270143032021483520,3449693568650082224735,[991, 827, 383, 127, 73, 43],991,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c264 : Covers (5568820708701634560,3481022773612595585,[827, 383, 127, 73, 43, 31],827,6) :=
  node (add c263 (add c262 (add c260 (add c258 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c265 : Covers (259027216824792543676027002691025633280,161709939711184753772693096952375984515,[131071, 8191, 7933, 1471, 773, 383, 127, 73],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c266 : Covers (251070960819375884040740536320,156767377899511042520719064015,[7933, 1531, 773, 127, 73, 23],7933,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c267 : Covers (7975035500139758223360,4981453028691515367365,[1531, 773, 127, 73, 31, 23],1531,6) :=
  node (add c266 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c268 : Covers (5205636749438484480,3253725035069572415,[773, 383, 127, 73, 31, 23],773,6) :=
  node (add c267 (add c265 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem full : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro p prime high residue far T allowed balance st listed seen
  have whole : Closed [(10303663436873072640,6444311809432749505,[1531, 127, 73, 43, 31, 23],1531,4),
   (9900125704358461440,6191758766607168205,[1471, 383, 127, 73, 43, 31],1471,4),
   (10007735766362357760,6259106244693989885,[1487, 383, 127, 73, 43, 23],1487,5),
   (5568820708701634560,3481022773612595585,[827, 383, 127, 73, 43, 31],827,6),
   (5205636749438484480,3253725035069572415,[773, 383, 127, 73, 31, 23],773,6)] := (add c175 (add c247 (add c257 (add c264 (add c268 empty)))))
  exact whole st listed p prime high residue far T allowed balance seen

end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := WindowCover.full
