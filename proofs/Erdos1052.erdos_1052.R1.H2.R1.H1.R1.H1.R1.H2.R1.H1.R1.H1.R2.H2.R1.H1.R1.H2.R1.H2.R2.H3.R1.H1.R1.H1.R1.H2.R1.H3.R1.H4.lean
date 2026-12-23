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
private theorem c0 : Covers (26810518043083734582341373851074560,16737803115321638464188205649588345,[131071, 9343, 2971, 1471, 383, 127, 43],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : Covers (204548019737882496508341780480,127700277828975429074228514695,[9343, 2971, 1471, 383, 127, 43],9343,5) :=
  node (add c0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : Covers (312761461644653398658860047124987697881622534327172837974999040,195255458953531473006019871115267566995548698403389796178905665,[16777183, 4194271, 16381, 11887, 5503, 1471, 383, 127, 73],16777183,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : Covers (18642071377690880582752150010692360403368201381541314560,11638155163088551457418082112787800371227320963441228255,[4194271, 524287, 16381, 11887, 5503, 1471, 383, 127, 73],4194271,5) :=
  node (add c2 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : Covers (8477497252212479160331403540695257930792960,5292471964310193505920275054535664268130815,[131071, 16381, 11887, 5503, 1471, 383, 127, 73],131071,5) :=
  node (add c3 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : Covers (1190363219327387526176817556437474696010104981304277942033889361920,743138371078650720990410716682256125933135579693070847119490730255,[2373247, 524287, 380383, 262111, 131071, 5503, 1471, 383],2373247,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : Covers (956679478476071052789560771315625008248163607332782080,597252059981187812530661285171011157240984081813617295,[380383, 262111, 131071, 18541, 5503, 1471, 383],380383,5) :=
  node (add c5 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : Covers (868674163175974609486717627110385770540312821760,542312862931739007196034933106546023298544581265,[131071, 70607, 23773, 8191, 5503, 383, 127, 73],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : Covers (180341030160088929147145089157687765251694428149514240,112586511714024298769335708829333321420447306086017695,[149503, 131071, 98047, 23773, 8191, 5503, 1471, 127],149503,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : Covers (6961609141554410494501496503178947649863680,4346165357233727406474101273184632327203415,[74167, 23773, 8191, 5503, 1471, 383],74167,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : Covers (73206119516640137277083121300359086080,45702998759904111846241962609488847665,[18541, 11887, 8191, 5503, 1471, 383],18541,5) :=
  node (add c6 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : Covers (93862705500410021768168165558986997760,58599718975200930420188241039608347745,[23773, 8191, 5503, 1471, 383, 127, 73],23773,5) :=
  node (add c9 (add c8 (add c7 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : Covers (104776973581853047555164463879799439360,65414878005571382077269919081648933345,[23773, 8191, 6143, 1471, 383, 127, 73, 43],23773,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : Covers (3464077701394399084663219232440320,2162751548201789678235360621822085,[9343, 8191, 6143, 1471, 743, 383, 127, 43],9343,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : Covers (284109766311567612916027883520,177392594418535661476701613465,[6277, 6143, 1471, 743, 383, 127],6277,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : Covers (1549404456432821707167424179559139389736388614638196427325440,967286152158021525566519652339324705177637151375779150337135,[1048447, 524287, 380383, 131071, 12553, 1471, 383, 127],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : Covers (2818694366960247149994428661144261827007935938560,1759703102617776631725812722446202048605869055215,[380383, 131071, 12553, 8191, 1471, 383, 127],380383,5) :=
  node (add c15 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : Covers (4503329202549221043127652639047680,2811668780867168442896201380629335,[11887, 8191, 6277, 1471, 383, 127],11887,5) :=
  node (add c16 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : Covers (40540777156330994993725440,25316423630030960247661445,[5503, 1471, 743, 383, 127, 73],5503,5) :=
  node (add c10 (add c11 (add c4 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : Covers (45254821011718319992995840,28260728758728000872503045,[6143, 1471, 743, 383, 127, 73, 43],6143,6) :=
  node (add c14 (add c13 (add c12 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : Covers (21890841153454890465361920,13668016464623293275631865,[2971, 1471, 383, 127, 73, 43],2971,5) :=
  node (add c1 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : Covers (32836261730182335698042880,20504324935316734476435955,[4457, 1471, 383, 127, 73, 43],4457,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : Covers (17651522896224196673647760753295360,11019901480147195739089372691277445,[95071, 8191, 1523, 383, 73, 43, 23],95071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : Covers (255699054076783610304827228160,159653404644037930398867727435,[6091, 5503, 743, 383, 73, 23],6091,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : Covers (4524279597938312274312611852451840,2824801012546090077236622111080965,[11887, 8191, 6091, 383, 73, 43, 23],11887,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : Covers (22664158911593242574192640,14151182240395156804070245,[2971, 1523, 383, 73, 43, 23],2971,6) :=
  node (add c22 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : Covers (1814386654794623907923014630247120240640,1132719201339339998711408162950165610555,[131071, 74167, 8191, 2971, 1531, 43, 23],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : Covers (11181977332174913030071292151947763163504258726909527982080,6980853498837083474385606927384042693446353400599749109085,[48676351, 524287, 262111, 94207, 1531, 127, 73, 43],48676351,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : Covers (666579156296670950184897829455285524622123529666560,416143140678990852545803550732008138554676059675995,[760567, 524287, 94207, 8191, 1531, 127, 73, 43],760567,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : Covers (876422826488454615740995978604523888228433920,547148562426440869174975446912642986817303485,[524287, 95071, 94207, 8191, 1531, 127, 73, 43],524287,5) :=
  node (add c28 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : Covers (248257874252370239270925271045556715877395131066619002880,154986274458009385527477981611438316347646942420716612765,[1048447, 524287, 195967, 131071, 94207, 2971, 127, 73, 43],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : Covers (120439932136478115753415901416778086687090289745089003520,75190078823825640334037583838541483080823381803777331645,[524287, 380287, 262111, 131071, 94207, 1531, 127, 73, 43],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : Covers (316667290459980183422942581824495601794888247541760,197694408438797424628462443208294318169230866519305,[524221, 131071, 94207, 2971, 1531, 127, 73, 43],524221,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : Covers (604070966994861305750126056946285355812782080,377120352749694164538357759815601279172774205,[262111, 131071, 94207, 2971, 1531, 127, 73, 43],262111,5) :=
  node (add c32 (add c31 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : Covers (344551282847026250819752037364551969522319360,215102090706370685247769457083876060295703965,[149503, 131071, 94207, 8191, 2971, 1531, 127, 43],149503,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : Covers (451633573663353758565959220209870775118725120,281953615709753945244909046616830029551033885,[195967, 131071, 94207, 8191, 2971, 127, 73, 43],195967,5) :=
  node (add c30 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : Covers (876422826488454615740995978604523888228433920,547149747954580100605462790218630899324243485,[380287, 131071, 94207, 8191, 1531, 127, 73, 43],380287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : Covers (2304629192844514199083315746498769059840,1438781099418544679690504251311853677155,[131071, 94207, 8191, 2971, 1531, 127, 73, 43],131071,5) :=
  node (add c33 (add c34 (add c35 (add c36 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : Covers (1671643879868420821649543721398399139840,1043605053008067850576068922007684697155,[95071, 94207, 8191, 1531, 127, 73, 43],95071,5) :=
  node (add c29 (add c27 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : Covers (182300825393154669734597374309969724362718309253120,113809524506503593650754777421659937004615662978115,[524287, 149503, 131071, 95071, 8191, 1531, 127, 43, 23],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : Covers (364557143748859838817404075432852053773199626731520,227591480506421431872911008900482170972536564901315,[1048447, 149503, 131071, 95071, 1531, 127, 43, 23],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : Covers (762281926937435672007485698025724251457908083109015943213219840,475888939579431756588988215074172181570518212718491187918990395,[4194271, 760567, 524287, 195967, 8191, 127, 73, 43, 23],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : Covers (73934547861660589364878691429149882449017623431909835860870236025691129774080,46156975799966105716586785115478462742716522977878043585667696957849053418545,[33554167, 2096893, 524287, 195967, 95071, 127, 73, 43, 23],33554167,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : Covers (525344700392474518322906068691438371612682178972656100421140480,327970209163724316222131763616690477726920235443393007863018185,[2096893, 524287, 195967, 131071, 95071, 127, 73, 43, 23],2096893,5) :=
  node (add c42 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : Covers (181743560488550974282899558737660373828380248851055902720,113461657479793689198668425353100021808442566710279614245,[760567, 524287, 195967, 131071, 8191, 127, 73, 43, 23],760567,5) :=
  node (add c41 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : Covers (250534695789331515242499653626477242823281567390939217920,156407698992616369181513679342098274793668649493986106045,[1048447, 524287, 195967, 131071, 95071, 127, 73, 43, 23],1048447,5) :=
  node (add c43 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : Covers (238957674380924485756565565127194904109008331735040,149180358179875920462849986067105227821405039543235,[524287, 195967, 131071, 95071, 8191, 127, 73, 43, 23],524287,5) :=
  node (add c44 (add c45 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : Covers (1964894258364262515575741535205771805208232687898686270267805914890240,1226673897603195505698279729754836092888059814812890910645954519987205,[11184127, 1048573, 524221, 131071, 95071, 1531, 73, 23],11184127,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : Covers (1485274400023379539332843995116173962992049905813180172800861164011520,927249533620708354092417914187556996700497112289738662838961135139845,[8454143, 1048573, 524221, 131071, 95071, 1531, 127, 73, 23],8454143,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : Covers (1583726000727448634887579808624813280003605054911564723378050029322240,988712393031592110175054027679377508849275690292662544163933802003205,[9014527, 1048573, 524221, 131071, 95071, 127, 73, 43],9014527,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : Covers (175685959456496073326033244183701385142250937033149680535470080,109679897018622508998536920204396471256814216685208502250193915,[1048573, 524221, 131071, 95071, 1531, 127, 73, 43, 23],1048573,5) :=
  node (add c47 (add c48 (add c49 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : Covers (387728151322976388580667080763116655535712504478636255402371244359680,242056798914305934173980511482330558658792894649855492613993055900765,[1521133, 1048573, 262111, 131071, 1531, 127, 73, 43, 23],1521133,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : Covers (254894145632782114252042936889923343726267708485009378136555520,159129279894858591703671218415701032492749085484211763609094705,[1048573, 760567, 262111, 131071, 1531, 127, 73, 43, 23],1048573,5) :=
  node (add c51 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : Covers (223411164876802646103737852458228645176019046296851578880,139474712088499466301570835306124827575084058038120344285,[699007, 524287, 262111, 131071, 95071, 1531, 73, 23],699007,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : Covers (243086463742932891958071568520603547032701276671946260480,151757941406901180655682740653918260810405270290396342085,[760567, 524287, 262111, 131071, 1531, 127, 73, 43, 23],760567,5) :=
  node (add c52 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : Covers (319571508137432447333411144905087103577653866659840,199507521783783688652144245525871210447917327914665,[524221, 131071, 95071, 1531, 127, 73, 43, 23],524221,5) :=
  node (add c50 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : Covers (262025447069493009150009179217362413649487231713280,163581622132023052124067132077247079549188547647395,[429823, 262111, 131071, 95071, 1531, 127, 43],429823,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : Covers (999669786463393546079573538095785060010557440,624092930598193330779963954497320141272928445,[429823, 131071, 95071, 8191, 1531, 127, 43],429823,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : Covers (457208265015726801813083691029402290791383040,285433912507670923949434195161605324358761845,[196583, 131071, 95071, 1531, 127, 73, 43, 23],196583,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : Covers (609611020020969069084111588039203054388510720,380579034002422048434046414634040243423894365,[262111, 131071, 95071, 1531, 127, 73, 43, 23],262111,5) :=
  node (add c55 (add c56 (add c53 (add c54 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : Covers (455775593530510875237589960340871628015534080,284539494932882029237516829650754696991161405,[195967, 131071, 95071, 8191, 127, 73, 43, 23],195967,5) :=
  node (add c46 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : Covers (347711230074223842114634274120273064351498240,217074855005948256681464116832307375549299645,[149503, 131071, 95071, 8191, 1531, 127, 43, 23],149503,5) :=
  node (add c39 (add c40 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : Covers (453691707733833163855053624793917936705208320,283238523915007273292909752544062875365560765,[195071, 131071, 95071, 8191, 1531, 73, 43, 23],195071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : Covers (2325765398077802882295017351510816194560,1451976582449504402463255699432836635715,[131071, 95071, 8191, 1531, 127, 73, 43, 23],131071,5) :=
  node (add c57 (add c58 (add c59 (add c60 (add c61 (add c62 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : Covers (2652826157182493912617754166567024721920,1656162347170222678406849088145412604995,[149503, 95071, 8191, 1531, 127, 43, 23],149503,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : Covers (3477291820758902551556319887854550384640,2170880629070366665681324088858364527555,[195967, 95071, 8191, 127, 73, 43, 23],195967,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : Covers (644082461072306263162243781506246512193044480,402099717352728881562775822393216020986419805,[262111, 131071, 100447, 2971, 1531, 127, 23],262111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : Covers (2457279563973821355612271782696887255040,1534081810197698233049264709963397266755,[131071, 100447, 8191, 2971, 1531, 127, 23],131071,5) :=
  node (add c66 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : Covers (683663390295766312856384940511307442023301120,426810738857206798534511707313535937076695885,[195967, 142607, 131071, 8191, 127, 73, 43, 23],195967,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : Covers (716722845161409225550326588593925360514498560,447449885989951320771807160788008745719195165,[195967, 149503, 131071, 8191, 2971, 127, 43, 23],195967,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : Covers (3488648097116704323442526027266224291840,2177972509949158779460377039570621263155,[142607, 131071, 8191, 1531, 127, 73, 43, 23],142607,6) :=
  node (add c68 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : Covers (3657346327774989924632218467269785681920,2283292013399966937146596931054763024995,[149503, 131071, 8191, 2971, 1531, 127, 43, 23],149503,5) :=
  node (add c69 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : Covers (13842671621663085235008351366021120,8642027613578442208508427973771205,[74167, 8191, 2971, 1531, 43, 23],74167,5) :=
  node (add c26 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : Covers (9143837882759652030977364228833280,5708489959373056241145474333099965,[48991, 8191, 2971, 127, 73, 43, 23],48991,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : Covers (17582925360447038262049222919454720,10977112400291023030956536925115805,[94207, 8191, 2971, 1531, 127, 73, 43],94207,5) :=
  node (add c37 (add c38 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : Covers (17744181809065268572197092830740480,11077786714448691186175856592479165,[95071, 8191, 1531, 127, 73, 43, 23],95071,5) :=
  node (add c63 (add c64 (add c65 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : Covers (24463200501491531495025005800980480,15272549804351530986980842732619165,[131071, 8191, 2971, 1531, 127, 73, 43, 23],131071,5) :=
  node (add c70 (add c71 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : Covers (12327159627704717042414944329400320,7695875494411468342326858877717405,[66047, 8191, 2971, 1531, 127, 73, 23],66047,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : Covers (51825312170563363760358077296285965974499055336433909760,32354292440040478923236762499631211320686389940854817605,[760567, 524287, 131071, 48991, 9343, 127, 43, 23],760567,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : Covers (991571495763280805717231843021024133120,619040020086699318614801417382470674595,[95071, 48991, 9343, 127, 43, 23],95071,5) :=
  node (add c78 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : Covers (10429690085022728097833556073512960,6511344364598030089246998741808445,[48991, 9343, 2971, 127, 43, 23],48991,5) :=
  node (add c79 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : Covers (360520262956248591074045460480,225090330754393827127800484595,[15823, 2971, 1531, 127, 73],15823,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : Covers (186639408122951747856330915840,116521196941745550022360726115,[8191, 2971, 1531, 127, 73, 43, 23],8191,5) :=
  node (add c72 (add c73 (add c74 (add c75 (add c76 (add c77 (add c67 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : Covers (212885574890241837398627450880,132908990724786799396766727395,[9343, 2971, 1531, 127, 43, 23],9343,5) :=
  node (add c80 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : Covers (18115382723313873202690013653893120,11309640207772070514223480150716755,[94207, 8191, 3061, 743, 127, 73, 43],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : Covers (9377664154324165339979477176811520,5854524865587701155616211709427155,[48767, 8191, 3061, 743, 73, 43, 23],48767,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : Covers (14261864234701334787885454873067520,8903819092953083675612352079338155,[74167, 8191, 3061, 743, 43, 23],74167,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : Covers (192291341747132655429369200640,120050953833282776377800801965,[8191, 3061, 743, 127, 73, 43, 23],8191,5) :=
  node (add c84 (add c85 (add c86 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : Covers (4586290175805293300073619594936320,2863421818140991178512928047748605,[16381, 4457, 1531, 127, 73, 43, 23],16381,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : Covers (4430072991206382687117870618378240,2765882634054386387742510255755215,[15823, 8191, 4457, 1531, 127, 73],15823,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : Covers (30516610467169426800044791166581390795065523351218579088343040,19051371527883002720917052199328922879018375360459704824314215,[4194271, 524287, 262111, 190207, 6143, 5503, 1531, 127, 73, 23],4194271,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : Covers (13877453644548382442498895933630697454164393328640,8663645421463871702359845127616072641286453340295,[262111, 190207, 131071, 6143, 5503, 1531, 127, 73, 23],262111,6) :=
  node (add c90 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : Covers (10375476268979891842005034635277059114797063208960,6477364941982635394532666580660631973839260472615,[195967, 190207, 131071, 8191, 6143, 5503, 127, 73, 23],195967,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : Covers (52944747453563295242106030756435025691934720,33053345420313804847411383450584190061792345,[190207, 131071, 8191, 6143, 5503, 1531, 127, 73, 23],190207,6) :=
  node (add c91 (add c92 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : Covers (41614714014644635829596126462662254379663360,25979981285510915823826378945110790700700505,[149503, 131071, 8191, 6143, 5503, 1531, 743, 127, 23],149503,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : Covers (278351843526893165598218953758175395840,173775651896690473260244804084940039335,[131071, 8191, 6143, 5503, 1531, 743, 127, 73, 23],131071,6) :=
  node (add c93 (add c94 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : Covers (200065387534954462773719873013688565760,124900876915805322416307819871901078695,[94207, 8191, 6143, 5503, 1531, 743, 127, 73],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : Covers (3081789906926179260603736082350080,1924055743842399101397570144355945,[11887, 6143, 5503, 1531, 127, 73, 23],11887,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : Covers (6934939015583378338220659827792694613114880,4329474342276254647672785817676869316970635,[131071, 16381, 9343, 5503, 1531, 743, 127, 23],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : Covers (432258738806225047189652703336356563361118289920,269859299333371975842498326883911999193035374565,[131071, 48991, 16381, 11887, 5503, 127, 73, 23],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : Covers (3297872457933235528485509516421177393807360,2058878770539417383269360322908286342463515,[48991, 16381, 11887, 5503, 127, 73, 23],48991,5) :=
  node (add c99 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : Covers (2624307383085963798616213740863717470371840,1638372174046219844477551391475836532033035,[26863, 23773, 8191, 5503, 1531, 127],26863,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : Covers (4785961409773210929936180151593033290219520,2987957085161685455861211339753292913703995,[48991, 23773, 8191, 5503, 127, 73, 23],48991,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : Covers (97688630996350647655457628829054402560,60989918253591179111698298457947233445,[23773, 8191, 5503, 1531, 127, 73, 23],23773,5) :=
  node (add c101 (add c102 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : Covers (76190064605633621133485965918580244480,47567159144400540609514918256374864565,[18541, 11887, 8191, 5503, 1531, 23],18541,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : Covers (67314509673686224862947206001412014080,42025653090147524714118109916276180165,[16381, 11887, 5503, 1531, 127, 73, 23],16381,5) :=
  node (add c100 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : Covers (3229726883167139862167037904158720,2016453200698784211459312083911385,[9343, 8191, 5503, 1531, 743, 127, 23],9343,5) :=
  node (add c98 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : Covers (345647140749907947577807994880,215825024156992851488741526695,[8191, 5503, 1531, 743, 127, 73, 23],8191,5) :=
  node (add c106 (add c103 (add c104 (add c105 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : Covers (42859527278613163179283810163317800960,26757246048585809482553564412276179095,[11887, 9343, 8191, 6143, 1531, 127, 43, 23],11887,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : Covers (1725571977919537840186003555636416966819840,1077278225750088921311917603169200184717035,[23773, 15823, 8191, 6143, 1531, 127, 73],23773,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : Covers (45885853423832681400052703415599066510945754305003520,28646332015048141120956570798161493409741585861749265,[195967, 131071, 23773, 16381, 6143, 127, 73, 43, 23],195967,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : Covers (234149725586997272003861362138711761669995888640,146179367011017881178752396057302981674167517295,[131071, 23773, 16381, 6143, 1531, 127, 73, 43, 23],131071,6) :=
  node (add c110 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : Covers (124767392307574936976501995700521734468540082637554631178271532262454418472960,77891674483287345394607453864284004481860482106389012869673229012573495472565,[3135487, 1048573, 786271, 380383, 131071, 16381, 127, 73, 43, 23],3135487,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : Covers (48264083099604301372646805863168111554898020852350729584640,30131108344668190129117615358436701564094347465368630470265,[524287, 380383, 131071, 24571, 16381, 1531, 127, 73, 43, 23],524287,6) :=
  node (add c112 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : Covers (1846383774922959535626796739572125778575360,1152705341545565164302727914188367378933415,[24571, 16381, 11887, 1531, 127, 73, 43, 23],24571,6) :=
  node (add c113 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : Covers (2021963828019721349388832022788829840670720,1262327977225077336159025739768700033169345,[23773, 18541, 8191, 6143, 1531, 43, 23],23773,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : Covers (5077840962229619323803179749698053534559670883478620603337176292513546240,3170071114405284329403142270941305660965179473429555836601999635553443705,[2147483647, 524287, 262111, 131071, 48991, 24571, 23773, 127, 73, 43, 23],2147483647,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : Covers (9021158738309630741243103378892733340318504446947743498240,5631886478165524798826345321014552960805918266824725451865,[524287, 131071, 48991, 24571, 23773, 8191, 127, 73, 43, 23],524287,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : Covers (131275137221522610943693192950635178426724515840,81955516193566464038313293800113962929645638745,[48991, 24571, 23773, 8191, 127, 73, 43, 23],48991,6) :=
  node (add c117 (add c116 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : Covers (2738407704089701355077788251336053012561920,1709633667876539398537797063337027481414995,[25111, 23773, 8191, 6143, 1531, 127, 23],25111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : Covers (112708080510496858480453957976567316480,70368435476806371058099500286207641715,[24571, 11887, 8191, 1531, 127, 73, 43, 23],24571,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : Covers (75141778240393925428406183443436666880,46913244945080182503875622245263415365,[16381, 11887, 6143, 1531, 127, 73, 43, 23],16381,6) :=
  node (add c114 (add c111 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : Covers (72582315887925373945739192211509084160,45315198996764771855126303082034248295,[15823, 11887, 8191, 6143, 1531, 127, 73],15823,6) :=
  node (add c109 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : Covers (4586850094029662155317188587683840,2863881627805395427866163374962665,[11887, 8191, 6143, 1531, 127, 73, 43, 23],11887,6) :=
  node (add c120 (add c121 (add c122 (add c119 (add c118 (add c115 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : Covers (3605276520744714264744600451153920,2250967111010836164091323665540185,[9343, 8191, 6143, 1531, 743, 127, 43, 23],9343,6) :=
  node (add c108 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : Covers (2882650194471495233141097424238547503677440,1799660190364399805202574471316913072186005,[48991, 12553, 11887, 8191, 127, 23],48991,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126 : Covers (394253769917863752705937244160,246180933424212998145526179005,[8191, 6277, 1531, 743, 127, 23],8191,5) :=
  node (add c125 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c127 : Covers (47099446868174229775319040,29413443731891617495446745,[6143, 1531, 743, 127, 73, 43, 23],6143,6) :=
  node (add c123 (add c124 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c128 : Covers (22783130874383758283243520,14225515436667751193060765,[2971, 1531, 127, 73, 43, 23],2971,5) :=
  node (add c81 (add c82 (add c83 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129 : Covers (62799262490898973033758720,39219521017080292838223065,[8191, 1531, 743, 127, 73, 43, 23],8191,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c130 : Covers (34174696311575637424865280,21340667216838831056032255,[4457, 1531, 127, 73, 43, 23],4457,6) :=
  node (add c88 (add c89 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131 : Covers (42193254486072747507056640,26349044580270156450829145,[5503, 1531, 743, 127, 73, 23],5503,5) :=
  node (add c107 (add c97 (add c95 (add c96 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132 : Covers (23473064178116779227217920,14656446567364519152460115,[3061, 743, 127, 73, 43, 23],3061,5) :=
  node (add c87 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c133 : Covers (6852583238542159018502529952746099714293760,4278073307353192225023085934483552750330665,[131071, 35311, 8191, 5503, 2971, 383, 127, 73],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c134 : Covers (1480546587139469931987173470371840,924339670752664700348219284333465,[8191, 5503, 2971, 2207, 383, 127, 73],8191,6) :=
  node (add c133 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135 : Covers (268994656093653694038367272960,167970138243260894121064743655,[8191, 2971, 2207, 383, 127, 73, 43],8191,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c136 : Covers (24035237831780868120804421861606686720,15005511599846975756058824925372384205,[9343, 9187, 8191, 2971, 127, 43, 23],9343,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c137 : Covers (279959112184427621784496373760,174819849363285126323554923505,[8191, 2971, 2297, 127, 73, 43, 23],8191,6) :=
  node (add c136 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138 : Covers (7625894653968116613120,4763104086299278628095,[1523, 743, 383, 73, 43, 23],1523,6) :=
  node (add c25 (add c24 (add c23 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c139 : Covers (7665925597033566044160,4788123674408532882215,[1531, 743, 127, 73, 43, 23],1531,5) :=
  node (add c127 (add c128 (add c129 (add c130 (add c131 (add c132 (add c126 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c140 : Covers (7365693524042695311360,4600476763589125976315,[1471, 743, 383, 127, 73, 43],1471,5) :=
  node (add c18 (add c19 (add c20 (add c21 (add c17 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141 : Covers (11048540286064042967040,6902278869640517355355,[2207, 743, 383, 127, 73, 43],2207,6) :=
  node (add c135 (add c134 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c142 : Covers (5163991655442976604160,3224399417580141999715,[1031, 743, 383, 127, 73, 23],1031,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c143 : Covers (5003867883181178880,3127448513656781765,[743, 383, 127, 73, 43, 23],743,5) :=
  node (add c138 (add c139 (add c140 (add c141 (add c142 (add c137 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c144 : Covers (2062753343160606296573355378776401876771757477131714560,1287773900881821530165717761090937411615280744188662745,[253951, 149503, 131071, 65983, 48991, 8191, 1471, 127],253951,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c145 : Covers (54330393406247183873422562490676966399672320,33918745728687946583631727167357444916296665,[131071, 65983, 48991, 8191, 1471, 127, 73, 31],131071,5) :=
  node (add c144 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c146 : Covers (414508006334283324229603290486732226560,258781467515224165403725669044696728615,[65983, 48991, 8191, 1471, 127, 73, 31],65983,5) :=
  node (add c145 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c147 : Covers (398828266036478232430423340604110929920,248992301473698325159303632005829701735,[63487, 48991, 8191, 1471, 1031, 127, 73],63487,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c148 : Covers (3594373466750526620798800248176640,2244002833837569949165457982442105,[28031, 8191, 1531, 1471, 1031, 127, 31],28031,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c149 : Covers (6253225072292012066321200431759360,3904009353849551343546498142404985,[48767, 8191, 1531, 1471, 1031, 73, 31],48767,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c150 : Covers (8140681458941831981352533895413760,5082409043981513444496001959662585,[63487, 8191, 1531, 1471, 1031, 127, 73],63487,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c151 : Covers (6281947234697552804158633767075840,3921941523047211636387034070058905,[48991, 8191, 1471, 1031, 127, 73, 31],48991,5) :=
  node (add c146 (add c147 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c152 : Covers (96167954482837291866406256640,60038301719018248970675678215,[6143, 1531, 1471, 1031, 127, 73, 31],6143,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c153 : Covers (128223939310449722488541675520,80054326775269164466678248455,[8191, 1531, 1471, 1031, 127, 73, 31],8191,5) :=
  node (add c148 (add c149 (add c150 (add c151 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c154 : Covers (15570600903792448682065920,9722380108190541408677665,[1523, 1471, 1031, 383, 73, 31],1523,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c155 : Covers (23478504512411448209571840,14663366453390461993258435,[2297, 1471, 1031, 127, 73, 31],2297,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c156 : Covers (16205272136283988709867520,10118942179224825898494565,[1531, 1523, 1031, 73, 31, 23],1531,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c157 : Covers (93162705905248626495581061120,58170091188668181048520526695,[3967, 2207, 1531, 1031, 127, 73],3967,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c158 : Covers (92859441888629978622874091520,57982342621300790943307355705,[3061, 2851, 1031, 127, 73],3061,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c159 : Covers (968688831854882287731254203565330430689280,604750285777432295078665461165791040142805,[131071, 9343, 6121, 3967, 1031, 127, 23],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c160 : Covers (60189444490278979366520935152951450924000215040,37576406890081295503100815697004198189374462885,[94207, 65983, 12241, 3967, 127, 73],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c161 : Covers (81104458659285567645036871518939675888420126720,50633836337507721242053423280911226668440375365,[126943, 65983, 12241, 127, 73, 23],126943,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c162 : Covers (638899504185196367256718486253305992314880,398870645388148391341416409576827605054555,[65983, 12241, 3967, 127, 73, 23],65983,5) :=
  node (add c160 (add c161 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c163 : Covers (912182415286720710574092736920336004546560,569486184169881568026625277677647245341595,[94207, 12241, 3967, 1031, 127, 73],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c164 : Covers (10442885858705192221511287871486665408200490384097280,6519469226745811017095616216367192833348435405844145,[149503, 131071, 63463, 8191, 3061, 1031, 127, 23],149503,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c165 : Covers (10857547278784876521243552548093031171919531663687680,6778345460951559937932654378213391814487651283169945,[149503, 131071, 65983, 8191, 7933, 3061, 127, 23],149503,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c166 : Covers (72623791194783260121759635515391101053614161920,45339193601142184022612618999039429406016275815,[131071, 65983, 8191, 7933, 3061, 127, 73, 23],131071,5) :=
  node (add c165 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c167 : Covers (532914813388761195290950464849534580162560,332702235748690601793524257248582413055665,[63463, 8191, 3061, 1031, 127, 73, 23],63463,5) :=
  node (add c164 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c168 : Covers (554075555380121308301999172328118141583360,345913234820381198149191041489264821402265,[65983, 8191, 7933, 3061, 127, 73, 23],65983,5) :=
  node (add c166 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c169 : Covers (1058371544976218135483248080322560,660842045768759609530751804331635,[8191, 3967, 3061, 1031, 127, 73, 23],8191,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c170 : Covers (790936352336963797049370696744960,493836425607444459765319471897685,[6121, 3967, 1031, 127, 73, 23],6121,5) :=
  node (add c162 (add c163 (add c159 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c171 : Covers (1025039042705238609243663362949120,640026852531262358980277629564505,[7933, 3061, 1031, 127, 73, 23],7933,5) :=
  node (add c167 (add c168 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c172 : Covers (3125741218946726566253239638856835357442135679560543192754421760,1951385253928219016999959091332428094643914484198664041169110815,[4194271, 524287, 65983, 16381, 6143, 6121, 127, 73, 31, 23],4194271,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c173 : Covers (1421433383548734115816854349413322781507176271708160,887395949208384587047092156144490600800672341516095,[131071, 65983, 16381, 6143, 6121, 127, 73, 31, 23],131071,6) :=
  node (add c172 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c174 : Covers (424930291694203398335991828900485950323918668730497971343242674831360,265281997849205033680468082593492490428538571384940606577204011676545,[1572607, 524287, 253951, 131071, 94207, 16381, 6121, 1031, 127, 73],1572607,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c175 : Covers (515379681970049545816532379565990572645688604102586531840,321749948333929985073448145830966784084541453986419749505,[253951, 131071, 94207, 16381, 6143, 6121, 1031, 127, 73],253951,6) :=
  node (add c174 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c176 : Covers (15483378461833969534180468956729294210843279360,9666337304061152720242617105167853830055563905,[94207, 16381, 6143, 6121, 1031, 127, 73, 31],94207,6) :=
  node (add c175 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c177 : Covers (10844676082982895781073412699991781475121889280,6770345455580445613805434887537980184790474945,[65983, 16381, 6143, 6121, 127, 73, 31, 23],65983,6) :=
  node (add c173 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c178 : Covers (408571250285490599171536438569899745442963860714600529920,255070429127576822620780226652180171129226220409032450545,[253951, 131071, 65983, 18541, 8191, 6143, 6121, 23],253951,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c179 : Covers (12274568668701553752451667579248419735789895680,7663083761181676462094290229524552262145180145,[65983, 18541, 8191, 6143, 6121, 31, 23],65983,6) :=
  node (add c178 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c180 : Covers (51008143538125131370285444896094079773145768972927467530485760,31844392253720094065169693853573443902841346120035455250684265,[253951, 131071, 94207, 65983, 24571, 8191, 6121, 127, 73],253951,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c181 : Covers (1532420502138147772628857390537319637989618394071040,956701433399514500846105511259879607931609559087465,[94207, 65983, 24571, 8191, 6121, 127, 73, 31],94207,6) :=
  node (add c180 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c182 : Covers (15651039107729206076141837779730826965192540160,9771157164233997277803626408015957763129444055,[63487, 24571, 8191, 6121, 1031, 127, 73, 23],63487,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c183 : Covers (246519643203900045302133281560780414648320,153907999499645553858327317529824338260265,[24571, 8191, 6121, 1031, 127, 73, 31, 23],24571,6) :=
  node (add c182 (add c181 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c184 : Covers (164353117164507998621990371908216862801920,102607420935399203034197215760695636524415,[16381, 6143, 6121, 1031, 127, 73, 31, 23],16381,6) :=
  node (add c176 (add c177 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c185 : Covers (186023409746325681262907183245156700651520,116137243853442196658143616227279030388815,[18541, 8191, 6143, 6121, 1031, 31, 23],18541,6) :=
  node (add c179 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c186 : Covers (14992479213381848986031064881886658560,9360915680928270694050374174876180965,[12241, 6143, 1031, 127, 73, 31, 23],12241,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c187 : Covers (10032542861952630852276301544879554560,6263806906501385937012222438233052715,[8191, 6143, 6121, 1031, 127, 73, 31, 23],8191,6) :=
  node (add c183 (add c184 (add c185 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c188 : Covers (933954297605272292968886967252247839950820857610240,583071095117367749133603988294992020557273888727165,[94207, 62983, 12241, 8191, 1031, 73],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c189 : Covers (978439609633975088582164321846378786220547495690240,610843879604484959291913563337225259076744565992165,[94207, 65983, 12241, 8191, 7873, 73],94207,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c190 : Covers (9913747214729877430461181293013840013064929280,6189254462167012527026696405734096410641182595,[62983, 12241, 8191, 1031, 73, 23],62983,5) :=
  node (add c188 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c191 : Covers (10385950340034552146125215712533742211070689280,6484060415940269399215701204127349974808077595,[65983, 12241, 8191, 7873, 73, 23],65983,5) :=
  node (add c189 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c192 : Covers (157401041768224905221344806506634066001920,98268651257752290729668266131084521388965,[12241, 8191, 7873, 1031, 73, 23],12241,5) :=
  node (add c190 (add c191 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c193 : Covers (12857461343589683484834570046286069760,8027828711522938545026408474069481365,[8191, 7873, 6121, 1031, 73, 23],8191,5) :=
  node (add c192 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c194 : Covers (8891813523783802718311444230636650517265121280,5551190573651313424436340526770486620970313195,[65983, 9343, 8831, 8191, 6121, 127, 31],65983,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c195 : Covers (411509407195086709769610099356682010149558115368960,256906011924820474903392615597163784286453308330695,[65983, 35323, 12241, 8191, 127, 73, 31],65983,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c196 : Covers (817430907793925879348362253620256796106978681159680,510327325053394729946540374322717281272596298686215,[131071, 35323, 12241, 8191, 1031, 127, 73, 31],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c197 : Covers (6236502897597701105868242291414312714439229440,3893518208096335039379728348167918771296444665,[35323, 12241, 8191, 1031, 127, 73, 31],35323,6) :=
  node (add c195 (add c196 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c198 : Covers (176551435216784653659501820049097291202560,110226147498693062293115770126204421235355,[12241, 8831, 8191, 1031, 127, 73, 31],12241,6) :=
  node (add c197 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c199 : Covers (109403530425514849573563543989565823750272813713577738240,68300415865676791254337160545570589303383719678949663355,[253951, 94207, 24481, 9343, 8191, 1031, 127],253951,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c200 : Covers (89109796038108930489972385108475705679580101384308442132564652474811652337827840,55630810870650118986096685532872899686277423860822923887048370185128890739246705,[8126431, 524287, 524221, 131071, 24481, 9343, 1031, 127, 23],8126431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c201 : Covers (20917525205097405687156279346295824774015751699801507957947980840960,13058735439711330799870532729991632231025311426514532335946061332955,[524287, 262111, 253951, 131071, 24481, 9343, 1031, 127, 23],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c202 : Covers (39897013101763545393288191502181672618896010779955879131217920,24907608694686938260667406840130753253514413720947748725308965,[262111, 253951, 131071, 24481, 9343, 1031, 127, 23],262111,5) :=
  node (add c201 (add c200 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c203 : Covers (599379440006546116615333231008753855574338258862080,374194034476391060837713572261213403696984815922565,[131071, 24481, 9343, 8191, 1031, 127, 31, 23],131071,5) :=
  node (add c202 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c204 : Covers (301738380198607932729691680258801379441964230901760,188374583064565856423273299498070847221262896514245,[65983, 24481, 9343, 8191, 127, 31, 23],65983,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c205 : Covers (584618111634802869663777630501427672668805697372160,364978431152316396385743728350209467913067191232145,[127843, 24481, 9343, 8191, 127, 23],127843,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206 : Covers (4572902221729630406305948112554579586596208640,2854895701386203361824610877014849995017851515,[24481, 9343, 8191, 1031, 127, 31, 23],24481,5) :=
  node (add c203 (add c204 (add c205 (add c199 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c207 : Covers (6598786442662543215177540026155060355986882560,4119721434699171037260652279412752982884508005,[35327, 12241, 9343, 8191, 1031, 127, 31],35327,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c208 : Covers (11858688679567468966406013960046775132498165760,7403650316323103338595607644664914898643778405,[63487, 12241, 9343, 8191, 1031, 127, 23],63487,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c209 : Covers (9109194328458075960082038949148833317503631360,5687051128201502362897790067374012079042341605,[48767, 12241, 9343, 8191, 1031, 31, 23],48767,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c210 : Covers (3898271041885319655815161882494507241690890240,2433725473611370378088582358792416724326048815,[16381, 12241, 11903, 1031, 127, 73, 23],16381,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c211 : Covers (19484645566340301363497396902796039360568574817159086080,12164214645044168322910063954887935200435628344981715555,[131071, 24481, 18541, 16381, 1031, 31, 23],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c212 : Covers (385502622179400517643331902001136817468973263093760,240676182159407173401879687884635872575274656220035,[63487, 18541, 16381, 12241, 1031, 23],63487,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c213 : Covers (283233786824649948866365966937587368347710531829760,176828012860393890972815935360931752775748965701135,[35327, 24481, 16381, 1031, 127, 73, 31],35327,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c214 : Covers (8017260723070933788110449698188048243538001920,5005463607450219123413138261412850023374443505,[24481, 16381, 1031, 127, 73, 31, 23],24481,5) :=
  node (add c213 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c215 : Covers (327475725964828600118881206526756320706560,204463200337004988497738583448913444033105,[16381, 12241, 1031, 127, 73, 31, 23],16381,5) :=
  node (add c214 (add c212 (add c211 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c216 : Covers (19438051795033222276285334243204136960,12137081818018231614562344730960121515,[11903, 8191, 6121, 1031, 127, 73, 23],11903,6) :=
  node (add c210 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c217 : Covers (1632900856437602677779345954570240,1019665783249452374574674009154005,[8191, 6121, 1031, 127, 73, 31, 23],8191,5) :=
  node (add c216 (add c206 (add c207 (add c208 (add c209 (add c198 (add c194 (add c215 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c218 : Covers (1224675642328202008334509465927680,764718215907872779515593021393365,[6143, 6121, 1031, 127, 73, 31, 23],6143,6) :=
  node (add c186 (add c187 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c219 : Covers (200045024882097681857972797440,124933542870098477293839735565,[6143, 3061, 1031, 127, 73, 31, 23],6143,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c220 : Covers (2579147163264305800098877269080026830958755840,1610197196468594622808562789297778978201677695,[16381, 9343, 7933, 6143, 1531, 1031, 127, 23],16381,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c221 : Covers (30326401661864787270696960,18942287690722244672756405,[2851, 1531, 1031, 127, 73],2851,5) :=
  node (add c158 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c222 : Covers (23478504512411448209571840,14663496644484038580418585,[2207, 1531, 1031, 127, 73, 31],2207,6) :=
  node (add c157 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c223 : Covers (42193254486072747507056640,26357087081408328522211385,[3967, 1531, 1031, 127, 73, 23],3967,5) :=
  node (add c220 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c224 : Covers (10216929726897932206080,6383703288371990419355,[1471, 1031, 383, 127, 73, 31],1471,5) :=
  node (add c154 (add c155 (add c152 (add c153 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c225 : Covers (10633380666853010964480,6644085475525164739655,[1531, 1031, 127, 73, 31, 23],1531,5) :=
  node (add c221 (add c222 (add c223 (add c219 (add c217 (add c218 (add c193 (add c169 (add c170 (add c171 empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c226 : Covers (6940848999251312640,4339703119219572005,[1031, 383, 127, 73, 31, 23],1031,5) :=
  node (add c224 (add c225 (add c156 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c227 : Covers (445203645808161747829309775558077317120,277939108213888949259349060451899319135,[131071, 48991, 3967, 1471, 1151, 127, 73, 43],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c228 : Covers (55215686540660685521799161617066229760,34471328708248547519378915846598832865,[48991, 8191, 7873, 1471, 1151, 73, 43],48991,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c229 : Covers (69330385789952466229269626880,43283935631776091751556801535,[3967, 1531, 1471, 1151, 127, 73, 43],3967,6) :=
  node (add c227 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c230 : Covers (137577484301936925173706915840,85902300284591169740359641665,[7873, 1531, 1471, 1151, 73, 43],7873,6) :=
  node (add c228 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c231 : Covers (155857957117647048105252618240,97339713022981630024472444015,[4603, 2851, 1531, 127, 73, 43],4603,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c232 : Covers (13522857215608397876545825681375072185609093120,8442343255822125295036585871672878769548780415,[126943, 16381, 5503, 3061, 1151, 127, 73, 23],126943,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c233 : Covers (5893031108340550827152952087970582058583970000404480,3679000384718545693617117760846105432675547224092185,[524287, 131071, 12241, 7933, 1151, 127, 73, 43, 23],524287,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c234 : Covers (2946155872095791737378529696811952981070635880939520,1839278980614383915849135404682681764137057403632755,[262111, 126943, 12241, 1151, 127, 73, 43, 23],262111,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c235 : Covers (58832091395449655331910789140330754062147289195359600117927594981762300641280,36728585660863502752224112222499680304717893961261191750924216047542957555435,[67108351, 1048573, 524221, 12241, 3967, 1151, 127, 73, 43, 23],67108351,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c236 : Covers (876673165740229402920083466515922698595657500207419787598533115248640,547302759098692542038830789069749013870388410546121029719896053585685,[1048573, 524221, 131071, 12241, 3967, 1151, 127, 73, 43, 23],1048573,6) :=
  node (add c235 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c237 : Covers (836062276711256814416611003625802946282911363630435036152463360,521950077961851527779974106781072003446959258483787995418436345,[524287, 524221, 131071, 12241, 3967, 1151, 127, 73, 43, 23],524287,6) :=
  node (add c236 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c238 : Covers (1191572149821705122848285426355378084747212810009832325120,743894299189445807902893524748532428081659100450455275085,[391711, 262111, 131071, 3967, 1151, 127, 73, 43, 23],391711,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c239 : Covers (2052792730778147484292002906925682526114844526625911868914567758064878878720,1281549641279169779862730061469255334989620920253159988290304813451106897195,[1048573, 1048447, 783421, 131071, 3967, 1151, 127, 73, 43, 23],1048573,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c240 : Covers (1957699438263916027187402040223849271596324652934282052496598006497280,1222184474785417686572828082993988339380873740076427667210871168198215,[1048447, 783421, 524287, 131071, 3967, 1151, 127, 73, 43, 23],1048447,6) :=
  node (add c239 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c241 : Covers (1867235607549364419777997611921477528305003827499582289724047360,1165709353725479386724200730217157700275620741989273341628972345,[783421, 524287, 131071, 8191, 3967, 1151, 127, 73, 43, 23],783421,6) :=
  node (add c240 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c242 : Covers (2383435246328753111066574096619034860273267571627529338880,1487973074152313234805041899843325236718980908080423350445,[524287, 391711, 131071, 8191, 3967, 1151, 127, 73, 43, 23],524287,6) :=
  node (add c241 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c243 : Covers (3041959781221165353239843115236137991042431199477760,1899089632891202462792450364550733648229585333193235,[262111, 131071, 12241, 3967, 1151, 127, 73, 43, 23],262111,6) :=
  node (add c238 (add c237 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c244 : Covers (4546041958482271406300686066854543419405493872885760,2838088821871061526997697634775085471733956607889235,[391711, 131071, 8191, 3967, 1151, 127, 73, 43, 23],391711,6) :=
  node (add c242 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c245 : Covers (1735079489423182093802532906163256829953636743249920,1083203670910924920338557736422463508251342736735155,[149503, 131071, 12241, 8191, 3967, 1151, 127, 43, 23],149503,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c246 : Covers (11605572355409768927938603021746955465764372480,7245364112498912532447895603582961601113975885,[131071, 12241, 8191, 3967, 1151, 127, 73, 43, 23],131071,6) :=
  node (add c243 (add c244 (add c245 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c247 : Covers (11240064827614881185823349166814006917159976960,7017175855322302062290920276839513656950900205,[126943, 12241, 8191, 1151, 127, 73, 43, 23],126943,6) :=
  node (add c234 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c248 : Covers (13237605967889267683429969071680121078137487360,8264251214310754631753459853228124514586313805,[149503, 12241, 8191, 3967, 1151, 127, 43, 23],149503,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c249 : Covers (8341505130450771416955870921880624241018142720,5207589908875228333836767104292635774169300045,[94207, 12241, 8191, 3967, 1151, 127, 73, 43],94207,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c250 : Covers (88543490260389472411640953229880946851840,55278163075729280561282782641339133760435,[12241, 8191, 3967, 1151, 127, 73, 43, 23],12241,6) :=
  node (add c246 (add c247 (add c248 (add c249 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c251 : Covers (7232763458617012940013147625378283520,4515820854156464387001289326144852035,[8191, 6121, 3967, 1151, 127, 73, 43, 23],8191,6) :=
  node (add c250 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c252 : Covers (7004973789143967366462928864715735040,4373581593947409593710319646478709705,[7933, 6121, 1151, 127, 73, 43, 23],7933,6) :=
  node (add c233 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c253 : Covers (87586256109532179833992966857091826319360,54681211545330020651623086962865763744865,[9343, 8191, 7933, 3061, 1151, 127, 43, 23],9343,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c254 : Covers (882905695631959587403948684738560,551314962050599973996006510333885,[6121, 3967, 1151, 127, 73, 43, 23],6121,6) :=
  node (add c251 (add c252 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c255 : Covers (793778658732163601612436060241920,495652056226834121369061236132555,[5503, 3967, 3061, 1151, 127, 73, 23],5503,6) :=
  node (add c232 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c256 : Covers (1144229629066312866132461428408320,714520763592127037038117896827105,[7933, 3061, 1151, 127, 73, 43, 23],7933,6) :=
  node (add c253 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c257 : Covers (245895222596380445856016104620063574515470431713262305280,153511721618066481640433212711479412018580025428153921615,[253951, 131071, 94207, 9343, 8191, 6121, 4603, 127, 43],253951,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c258 : Covers (329668239302740321865681052353174110114397898670080,205810792017068135892276899229861498626286446805665,[131071, 24481, 8191, 4603, 127, 73, 43, 31, 23],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c259 : Covers (2515169062063143324780891817880051499285872640,1570223710943443903626865586055355483869707615,[24481, 8191, 4603, 127, 73, 43, 31, 23],24481,6) :=
  node (add c258 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c260 : Covers (2759884882087422689196710962974009618365153280,1723006394635584068589048251223602563751152145,[26863, 12241, 8191, 4603, 127, 43, 31],26863,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c261 : Covers (78415288268822874614028993926085098864640,48955538051042814890841258265619041050545,[9343, 8191, 6121, 4603, 127, 43, 31, 23],9343,6) :=
  node (add c257 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c262 : Covers (102735440816238188251813243112492913131520,64140505328354393351042260775922367708415,[12241, 8191, 4603, 127, 73, 43, 31, 23],12241,6) :=
  node (add c259 (add c260 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c263 : Covers (137478515883974350591505027664504076369920,85833315724513791151329407219212834362515,[16381, 6121, 4603, 127, 73, 43, 31, 23],16381,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c264 : Covers (8392047117810667231809609795171778560,5239809274434637149827813150553252815,[8191, 6121, 4603, 127, 73, 43, 31, 23],8191,6) :=
  node (add c261 (add c262 (add c263 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c265 : Covers (1024419814185872464820509008199680,639703244345578946383568935484465,[6121, 4603, 127, 73, 43, 31, 23],6121,6) :=
  node (add c264 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c266 : Covers (6309278066677346539885989390646856590328519891423864322785280,3938864487421731517355726739438282941048746840754491364250905,[253951, 131071, 94207, 16381, 12241, 5503, 1151, 127, 73],253951,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c267 : Covers (3605518861546817600713020568645939424644733066772767080355728119834869760,2250909715447596384391045900009850333056657992777855775293165529605571955,[1048573, 253951, 131071, 97927, 16381, 5503, 1151, 127, 73, 23],1048573,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c268 : Covers (263718287484899415704260592651520027449243027374080,164640978403384499149418065360790419565194796688665,[131071, 16381, 12241, 5503, 1151, 127, 73, 31, 23],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c269 : Covers (197032199530191268776602411782669473633189935185920,123008118440450090776793210447666710536738339185105,[97927, 16381, 5503, 1151, 127, 73, 31, 23],97927,6) :=
  node (add c267 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c270 : Covers (189547519129771455037437300968280019729143425925120,118335349943524071010133650337938850363377911297305,[94207, 16381, 12241, 5503, 1151, 127, 73, 31],94207,6) :=
  node (add c266 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c271 : Covers (2277298582114518990020509737287208329375907840,1421752723971210622548462977933132856421577015,[18541, 12241, 8191, 5503, 1151, 31, 23],18541,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c272 : Covers (21716314358070789412838136214546186950163647341065666560,13557538507527531763610332930678746470344818715631413385,[131071, 94207, 12553, 12241, 8191, 1151, 127, 31],131071,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c273 : Covers (1396895654530605415756549859573760,872347874159721713328190790361935,[6277, 6121, 1151, 127, 31, 23],6277,6) :=
  node (add c272 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c274 : Covers (1752015989769669806254710671278080,1094152431616933096866790838381315,[7873, 6121, 1151, 73, 43, 23],7873,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c275 : Covers (200045024882097681857972797440,124943800410091787589881834165,[5503, 3061, 1151, 127, 73, 31, 23],5503,6) :=
  node (add c271 (add c268 (add c269 (add c270 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c276 : Covers (144218506310349491572026900480,90069426899297496160105621685,[3967, 3061, 1151, 127, 73, 43, 23],3967,6) :=
  node (add c254 (add c255 (add c256 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c277 : Covers (47099446868174229775319040,29424837275170694596571585,[3967, 1531, 1151, 127, 73, 43, 23],3967,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c278 : Covers (36345389695148561384079360,22704670254423366816260555,[3061, 1151, 127, 73, 43, 31, 23],3061,6) :=
  node (add c275 (add c276 (add c265 (add c273 (add c274 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c279 : Covers (11404944811420947578880,7126714340364850603955,[1471, 1151, 383, 127, 73, 43, 31],1471,6) :=
  node (add c229 (add c230 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c280 : Covers (7747924464280535040,4844809204870734605,[1151, 383, 127, 73, 43, 31, 23],1151,6) :=
  node (add c279 (add c277 (add c278 (add c231 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem full : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro p prime high residue far T allowed balance st listed seen
  have whole : Closed [(5003867883181178880,3127448513656781765,[743, 383, 127, 73, 43, 23],743,5),
   (6940848999251312640,4339703119219572005,[1031, 383, 127, 73, 31, 23],1031,5),
   (7747924464280535040,4844809204870734605,[1151, 383, 127, 73, 43, 31, 23],1151,6)] := (add c143 (add c226 (add c280 empty)))
  exact False.elim (whole st listed p prime high residue far T allowed balance seen)

end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := WindowCover.full
