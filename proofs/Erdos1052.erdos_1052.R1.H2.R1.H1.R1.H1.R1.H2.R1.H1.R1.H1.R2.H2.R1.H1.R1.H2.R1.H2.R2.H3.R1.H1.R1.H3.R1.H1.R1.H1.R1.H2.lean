import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private theorem c0 : Covers (142042366450742562969028161966973027937949843456,88676388044505743341624344866680155513660752513,[2031103, 524287, 131071, 18541, 6143, 6121, 5503, 1471],2031103,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : Covers (171199307040140385674313620936196096,106880574874064815290370981740518759,[126943, 24571, 6121, 5503, 1471, 127, 73],126943,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : Covers (1017667473171154954511789850624,635331437155557763427554967423,[18541, 6143, 6121, 5503, 3967, 1471],18541,5) :=
  node (add c0 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : Covers (1348620707084544253169221238784,841957216026601035822148379513,[24571, 6121, 5503, 3967, 1471, 127, 73],24571,5) :=
  node (add c1 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : Covers (8758317183811117865052950866153997863766458368,5467791152986768406922568220494727398720507691,[524287, 146891, 131071, 7933, 5503, 1471, 127, 73],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : Covers (5217567298214835118182421247529990666179356076802048,3257305744453189111091696437928832403162826349171139,[783421, 149503, 131071, 7933, 5503, 1471, 127],783421,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : Covers (9051545973204655043564083730681031265744067110109184,5650848113945787533554521166264804558289403694231969,[1015423, 524287, 149503, 131071, 12241, 5503, 1471, 127],1015423,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : Covers (8914055579939665640721593866878300360976367616,5565018828553014392577793851690186807162535903,[524287, 149503, 131071, 12241, 7933, 5503, 1471, 127],524287,4) :=
  node (add c6 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : Covers (15019772759980528736632245161383717502976,9376809813846240063977169549470570514233,[132071, 131071, 12241, 7933, 1471, 127, 73],132071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : Covers (22184392693643782949545136956519508606976,13849699534317146803765326537883211763233,[195071, 131071, 12241, 7933, 5503, 1471, 73],195071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : Covers (84966859467978723745453082822049792,53044880880210505599865097882158951,[97927, 7933, 5503, 1471, 127, 73],97927,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : Covers (113724125931162765284331615795806208,70998249531284233964891380768454623,[131071, 12241, 7933, 5503, 1471, 127, 73],131071,4) :=
  node (add c8 (add c9 (add c7 (add c5 (add c4 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : Covers (55064299988520154846228192633552896,34376497547160633092857319298002119,[63463, 12241, 5503, 1471, 127, 73],63463,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : Covers (6494535864077491263521357591807567476518027264,4054518386649981261029220152775864827871597797,[391711, 262111, 70607, 5503, 3967, 127, 73],391711,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : Covers (8290949410393225615270776717504342392832,5176007205033690403229102628038900184347,[131071, 70607, 12241, 8191, 5503, 3967, 127, 73],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : Covers (17864961701038649933393058218164950663168,11153071136224260740459642239161541930439,[282427, 12241, 8191, 5503, 3967, 127, 73],282427,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : Covers (19151087121245705322319380492280762658643408366600192,11955931064329905427128468402179550107923195261995139,[4194271, 524287, 74167, 12241, 8191, 5503, 3967, 1471],4194271,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : Covers (9130904882685767701132116396971519034582368256,5700386550793248367469908571972099005301172829,[1048447, 131071, 74167, 12241, 5503, 3967, 1471],1048447,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : Covers (8708972579170133093040490703374434435072,5436981126173519851237028263681520387107,[131071, 74167, 12241, 8191, 5503, 3967, 1471],131071,4) :=
  node (add c17 (add c16 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : Covers (17415818944331679727806313318198240346112,10872676335440085615640292018996017350787,[262111, 74167, 12241, 5503, 3967, 1471],262111,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : Covers (8434690972062479975608307280343354834944,5265746771595891772211870504356594841731,[126943, 74167, 12241, 8191, 5503, 1471],126943,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : Covers (4591880599665963363232881503714147231998388924841984,2866694554493669759346155358969406076341265353944467,[786431, 524287, 126943, 97927, 8191, 5503, 1471, 127, 73],786431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : Covers (5838878122540745243368633910769331909177638912,3645195261241825105249100504646187747356430957,[524287, 126943, 97927, 8191, 5503, 1471, 127, 73],524287,4) :=
  node (add c21 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : Covers (2370310939744385297973313107948234180570885031723008,1479774144427358498866994748713507138147645293395347,[786431, 262111, 131071, 97927, 5503, 3967, 1471, 127, 73],786431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : Covers (19423673699383011732438687631452873565763963406769105889215897638273024,12126108108639095070538564593176708064804358055542893560932700703234893,[2795521, 1048447, 786431, 524287, 131071, 97927, 3967, 1471, 73],2795521,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : Covers (5212358937582562851028087747596699215138254123180063752122793984,3254051551083199459588771907361767624501805906527155218245292569,[1048573, 1048447, 786431, 131071, 97927, 5503, 3967, 1471, 127, 73],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : Covers (10096419601820847872419641471650685752902674015002775395147710464,6303150918018811920552153629130454729836159697193256497395668659,[2031103, 1048447, 786431, 524287, 131071, 97927, 5503, 1471, 127, 73],2031103,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : Covers (4971499719187373003742758579916885925804860253613020151808,3103687216505173327396398585108992275719999109661389863527,[1048573, 786431, 131071, 97927, 8191, 5503, 3967, 1471, 127, 73],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : Covers (4970902327906817116415329530959855208252592686047969673216,3103314267183304795745047705178149374914103173100161093453,[1048447, 786431, 524287, 131071, 97927, 5503, 3967, 1471, 127, 73],1048447,5) :=
  node (add c25 (add c26 (add c24 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : Covers (19425975853791673292792139003307124824239533765472363463220281460391936,12127547742658704308640864755854594001765565258830266200192931474500427,[2096893, 1397761, 1048573, 131071, 97927, 3967, 1471, 73],2096893,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : Covers (18816486317639176225256634192368862927268719348324702784022733888946176,11747046035614274213034897979157989196763041745051335556945663749486617,[2031103, 1397761, 1048573, 1048447, 131071, 97927, 1471, 73],2031103,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : Covers (7788553980722772709848442823164397644666195854502168320528089088,4862360233591430905636141517939504490803942955320823087505531877,[1175123, 1048573, 1048447, 131071, 5503, 3967, 1471, 127, 73],1175123,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : Covers (10382237962416600286163093055322671342798802230439301180496543744,6481587359644957531896090023543081632438189910642548491726202889,[1397761, 1175123, 1048447, 524287, 131071, 3967, 1471, 73],1397761,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : Covers (8835014826023977287642064203711839212541657076563240288256,5515667176665725657566135650092017288775889766979753176243,[1397761, 1048447, 524287, 131071, 97927, 3967, 1471, 73],1397761,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : Covers (6321588794946509048134814681901150926977615678930944,3946547397680372883821210742085436962327272334968217,[1048573, 131071, 97927, 8191, 5503, 3967, 1471, 127, 73],1048573,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : Covers (4704160009337654426059599302015198979289501535305728,2936790885607225359033849876269577178721424591740723,[780287, 524287, 131071, 97927, 8191, 5503, 3967, 1471, 73],780287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : Covers (6320829172651694127928834954528624481522360084594688,3946073167491241820000798169423826597519811875549363,[1048447, 524287, 131071, 97927, 5503, 3967, 1471, 127, 73],1048447,4) :=
  node (add c33 (add c31 (add c29 (add c30 (add c32 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : Covers (6028748371546985761743868035924170279806304256,3763731659770347781052163981034641329051265229,[524287, 131071, 97927, 8191, 5503, 3967, 1471, 127, 73],524287,4) :=
  node (add c34 (add c35 (add c36 (add c27 (add c28 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : Covers (3014006220174643577541749455704033127556972544,1881632520116015898237728101656098422045475437,[262111, 131071, 97927, 5503, 3967, 1471, 127, 73],262111,4) :=
  node (add c23 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : Covers (11498924964040729068267570564125385818112,7178762127938224257042734191453614774067,[131071, 97927, 8191, 5503, 3967, 1471, 127, 73],131071,4) :=
  node (add c37 (add c38 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : Covers (13115961287108956593492697674705518198784,8188283254214497036725590632747821940531,[149503, 97927, 8191, 5503, 3967, 1471, 127],149503,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : Covers (9799836569108034823539106881006014815100367598607426125824,6117989778604109549624731778151511363752700983600965194933,[4194271, 1048447, 149503, 126943, 12241, 5503, 1471, 127],4194271,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : Covers (2336480936169145640420818411635205064216237668564992,1458653906389002892189067367881453383377636062047723,[1048447, 149503, 131071, 126943, 12241, 5503, 1471, 127],1048447,4) :=
  node (add c41 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : Covers (2407174015479289978127394073403045118547123435736364220416,1502787273903264926850630293781911771043817208445278050061,[1566847, 524287, 196583, 131071, 126943, 5503, 1471, 127, 73],1566847,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : Covers (1536316232001630010139716215869723877840813809467392,959115519194449060342605432299332207320700239682163,[524287, 196583, 131071, 126943, 12241, 5503, 1471, 127, 73],524287,5) :=
  node (add c43 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : Covers (122100094680771256049065758672904963274173947418600617150059970136375296,76226489845733107906434793440699368511088845493094658088053082388872423,[16248703, 6267367, 262111, 131071, 5503, 1471, 127, 73],16248703,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : Covers (7514451286747008010550611216310233928452013614045810493566746624,4691235346337065051064986137090410755313137638929990786837145241,[6267367, 262111, 131071, 126943, 5503, 1471, 127, 73],6267367,4) :=
  node (add c45 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : Covers (2139190906667304559330814739753714975351120216230857801728,1335487428464142507263958418499185303854086239106769076843,[1397761, 391711, 262111, 131071, 126943, 1471, 73],1397761,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : Covers (1198980383272054235613835220192947650186172826303770656768,748517734215511083213251455849068796404157860698119447423,[783421, 262111, 131071, 126943, 5503, 1471, 127, 73],783421,4) :=
  node (add c46 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : Covers (1203587007739644989063697036701522559273561717868182110208,751393631568260994640787719086977528844539871342078876053,[786431, 391711, 262111, 131071, 126943, 5503, 1471, 127, 73],786431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : Covers (107701075044586997045801078439690279968979740143773920705722667470159872,67237253137029857752408529929211154962108576439987688352698414651174879,[16777183, 5978143, 524221, 131071, 126943, 12241, 5503, 73],16777183,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : Covers (3527564878374865470984256839452843763689990006108925743303072715213720376049664,2202241509491581526327781934181154875643938567473044337976483626572681594740929,[16777183, 16248703, 12050431, 524221, 131071, 12241, 5503, 127, 73],16777183,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : Covers (4503925414514807435629867561534014332845190052188214477616840704,2811778522972901069804887393869274144578458531047370356504580161,[4194271, 524287, 524221, 126943, 12241, 5503, 1471, 127, 73],4194271,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : Covers (12940087562438129905774374246417842096310475155395389179322957824,8078434387851156783028559433234407385532965946823105663058930721,[12050431, 524287, 524221, 131071, 126943, 12241, 5503, 127, 73],12050431,4) :=
  node (add c51 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : Covers (1073827690363144649567283085487544520919289462435486892032,670385514663430443527584982913425037289783738591848346591,[524287, 524221, 131071, 126943, 12241, 5503, 1471, 127, 73],524287,4) :=
  node (add c52 (add c53 (add c50 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : Covers (2524104900455211968104910367912671438225668503750693848786927616,1575786668772659855919276845326128288663936874906742409325494347,[1566847, 786431, 524287, 262111, 131071, 126943, 5503, 1471, 127, 73],1566847,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : Covers (163578548680305631914721947347620199100196604751421599706124446661934280813792339114315481088,102121282743830092369077237520459477432781860761619750310760184301106293583100891357503415843,[67108351, 24100861, 2795521, 1048573, 262111, 126943, 12241, 73],67108351,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : Covers (2437528918610691436957384191875553717966380768096072448718818883556167208722281529344,1521737328098407489837997025444113169056737227258344498894931635276007505878082019293,[24100861, 2795521, 1048573, 262111, 131071, 126943, 12241, 73],24100861,4) :=
  node (add c56 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : Covers (3870882410873148023637679521706471430815068868925908755278301845884117876258570764288,2416572908257049244918757318618373365744542993871249908794926167174950580423017597599,[38273023, 12050431, 2795521, 1048573, 262111, 131071, 126943, 12241],38273023,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : Covers (8392949007124383667015223641782640758415000186691269634354577005346816,5239677482082525141217093258697060165719828423634241461661177005976223,[2795521, 1048573, 262111, 131071, 126943, 12241, 1471, 73],2795521,4) :=
  node (add c57 (add c58 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : Covers (14115683088475917742909664450617368237167920225069888113167441974001664,8812354429126146161647035225541207004345827966311547598913326083580671,[4194271, 1566847, 1048573, 262111, 126943, 5503, 1471, 127, 73],4194271,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : Covers (10299598657650058487779802981718792409632077569591355973162999574178502809862247685409472512,6429989205538986139800095146093774730797652497092323064178068620169696392741876373638677291,[16248703, 12050431, 4194271, 2795521, 1566847, 524287, 262111, 73],16248703,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : Covers (4486208488299151091209736793103982867987552463708975900609478656,2800720152092608013760373538937166010611475221865011904160965557,[1566847, 1397761, 524287, 262111, 131071, 126943, 1471, 73],1566847,4) :=
  node (add c61 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : Covers (2147921675539836248336323721785839793977404665931281465344,1340938555050593643637035464600767293996349639038631028383,[1048573, 262111, 131071, 126943, 12241, 5503, 1471, 127, 73],1048573,4) :=
  node (add c59 (add c60 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : Covers (1610944329287341189512263070771811584930809181076080033792,1005705514815843446053939437179334222590933814792856232501,[786431, 524287, 262111, 131071, 126943, 12241, 5503, 1471, 127, 73],786431,5) :=
  node (add c55 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : Covers (2048163777090348528990331812834824601973132061835264,1278661333703544897217716599712419032495148150901793,[524221, 131071, 126943, 12241, 5503, 1471, 127, 73],524221,4) :=
  node (add c54 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : Covers (11014298125740696903779496254843325027043282136579332856047196963009810399232,6876172110136125668601322859001691861860527815504520737158866649598684605377,[4194271, 1048573, 1048447, 780287, 391711, 126943, 5503, 1471, 73],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : Covers (2636267629753620818424597409808833404662375819841180445102761823961088,1645809176114696099613419625990082900448856786659021588856684213904481,[1397761, 786431, 783421, 524287, 131071, 126943, 8191, 1471, 73],1397761,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : Covers (3572102940010291793983384524548701790369266960203895218763477251726878306554301957765005836288,2230046279973574488296878657594786697948421547965586586443026317634093489438426113057015336387,[2147483647, 150416831, 4194271, 1048573, 1048447, 126943, 5503, 1471, 127, 73],2147483647,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : Covers (1157481552985710887928035738958796828367834734629609604360056381075022462020397627703323262976,722610035809589199144062901433672930583208654256593089535341151223527001138205793150540952451,[402603647, 259979263, 4194271, 1048573, 783421, 5503, 1471, 127, 73],402603647,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : Covers (2874990226083870178762105352206835513740388995753981852544109041642420642001727782912,1794842250422011699124183297409804463552732432790389227485912841776932540152091054333,[259979263, 4194271, 1048573, 1048447, 783421, 5503, 1471, 127, 73],259979263,4) :=
  node (add c69 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : Covers (121938374547315093908670743387412493048003151896835769236614511730217669860143364728892162048,76125527030394470987042654774230535196989658415013808493788078928703231358816868634433227827,[612366631, 12050431, 6267367, 1048447, 131071, 126943, 5503, 127],612366631,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : Covers (80178274913866260207360208673265691125994746375426175946061325642246063063680697324711968768,50054902336312695191124815725921886388119167170389782484010812782382188935252895882118954987,[402650111, 12050431, 6267367, 1048573, 1048447, 126943, 5503, 127, 73],402650111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : Covers (80169022703933687577368552829057718778348961491363886645520518159657702772664086704917839872,50049126227183162545672843098903563687273972149486373392802746336809743517432838232726510699,[402603647, 12050431, 6267367, 1048573, 131071, 126943, 5503, 127, 73],402603647,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : Covers (1940096033098822067470788017870728713373822027611922852471222688695997406136270309043557603363084723009093632,1211192405615352909721003634254317308684279053687369397976102911219724908993140649523998939108906377617499171,[536866807, 200555743, 16248703, 1048573, 1048447, 5503, 1471, 127, 73],536866807,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : Covers (1097825184267025109457521668551077020106140466149847731923972471326330528320942156602015166890800715411750912,685366858801041138495609527643695644119254899625845451916474691962716917341301799515158282560087856391325131,[303792127, 200555743, 67108351, 16248703, 1048573, 1048447, 5503, 1471],303792127,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : Covers (268500435583201525713638426064312386632293910295109642019158324676194917947338129408,167623504201800841943884857957113511988660659449083060697497441038073662280229699221,[16248703, 6267367, 1048573, 1048447, 131071, 5503, 1471, 127, 73],16248703,4) :=
  node (add c74 (add c75 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : Covers (199126419003370996721243203511801559180976327098168486157185833943704610378155556864,124313643455850668301752475428777135958914878258632300449088446376666189309091972117,[12050431, 6267367, 1048573, 1048447, 131071, 126943, 5503, 127, 73],12050431,4) :=
  node (add c71 (add c72 (add c73 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : Covers (80486572792375488006788113778926608350255785173227447118737025105862144823640717835823480832,50247371214886019887514678163247364152439210804731710490930513169056112526112225458753882329,[402651967, 12050431, 1048447, 783421, 131071, 126943, 5503, 127, 73],402651967,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : Covers (11058536676539980429985775143231559859098566398564701885393863726156331614208,6903790055063013618606124356194534113871737657746915097170318702599493637891,[4194271, 1048573, 1048447, 783421, 126943, 5503, 1471, 127, 73],4194271,4) :=
  node (add c70 (add c68 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : Covers (15761859193118001113813525149980471028657879156187577054601135565680794402816,9840051868642862948763890572906200088430988693028208301214456710049075201603,[5978143, 1048573, 1048447, 783421, 131071, 126943, 5503, 73],5978143,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : Covers (16524421614376231219033741156483150079679826175374333978830454704337953226752,10316115951027035323612282036117806571309762966870836441376117283827125296107,[6267367, 1048573, 1048447, 131071, 126943, 5503, 1471, 127, 73],6267367,4) :=
  node (add c76 (add c77 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : Covers (16587884112231476975377096477191388278301303870004880680232135448907829215232,10355735285739877373589465058686830469889729002785532522384924194771022295577,[6291437, 1048447, 783421, 131071, 126943, 5503, 1471, 127, 73],6291437,5) :=
  node (add c78 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : Covers (1550015605251821837866617838480274662347549983867915033291179528561813407740851930370408448,967667136978968644415484844391319641318589958739836431296397731118794781211910178110846407,[16777183, 6267367, 4194271, 1397761, 1048447, 126943, 1471, 73],16777183,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : Covers (177637406357016274702699618034121298075965680050931024915350596202561316681655779328,110898176286359299893969960548418611498964592842865807083688229372534221385131888897,[12050431, 4194271, 1397761, 1048447, 783421, 524287, 126943, 73],12050431,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : Covers (9825126039855770836885816565032426114220164563933847054382344570087673954304,6133778590815511335701830200449550386160308211907572971363102786861449280737,[2795521, 1048447, 783421, 524287, 131071, 126943, 1471, 73],2795521,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : Covers (14741164993671287029601894607107969081603520940239405932945026054050287714304,9202838992759619958320989560325154469492800120001169010775484243885900959487,[4194271, 1397761, 1048447, 783421, 524287, 126943, 1471, 73],4194271,4) :=
  node (add c84 (add c83 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : Covers (69565737617449877171263775949574195437553887869255795985813241452584564471529209856,43429554731622466733589265735892909992951357300394781982328035380761090988939548651,[4194271, 3145721, 2096893, 783421, 126943, 5503, 1471, 127, 73],4194271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : Covers (138599049070452380021854794843769069902258125513749135993585689853140874070499262464,86526732074988374514044683437395096266895115412238829689040227064070366236572503477,[6267367, 4194271, 2096893, 524287, 126943, 5503, 1471, 127, 73],6267367,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : Covers (22114394602399664424022140529129463899719647149130087142415395083413144731648,13805914361643154854988495717164017404261648537932887876047505605475212515331,[4194271, 2096893, 783421, 524287, 126943, 5503, 1471, 127, 73],4194271,4) :=
  node (add c88 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : Covers (3514594426320297546177714417927108466404544326223813318007278987640832,2194145059477468184178130015996857253499547387377012360616537234691297,[1397761, 1048447, 783421, 524287, 131071, 126943, 1471, 73],1397761,4) :=
  node (add c85 (add c86 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : Covers (2636580716877679947792078134949655115142405260928404711328655777726464,1646004765801497714049980164895051872869382464258250145775110550224221,[1048573, 1048447, 783421, 131071, 126943, 5503, 1471, 127, 73],1048573,4) :=
  node (add c79 (add c80 (add c81 (add c82 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : Covers (92399408772050559366476558594243268523304802900806420137859694076495293981011214336,57684500969971986029829652485780097576633229833899763526786430177507744427901374411,[6267367, 4194271, 1397761, 1048573, 126943, 8191, 1471, 73],6267367,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : Covers (9826306800256879739879048096674619227937193678143665438058837992189515005952,6134515734517045847630710182561432668572920579375552138831169127793460667683,[2795521, 1048573, 783421, 131071, 126943, 8191, 1471, 73],2795521,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : Covers (2514746288683539811027421612659526381034066792943860555152621568,1569945610795297915917523885227438175577194139768867807123403043,[1048573, 783421, 131071, 126943, 8191, 5503, 1471, 127, 73],1048573,4) :=
  node (add c93 (add c92 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : Covers (2514444108739755084326025759698080550483232715028605240382324736,1569756960937862899435690376249485608411987018794352082091671777,[1048447, 783421, 524287, 131071, 126943, 5503, 1471, 127, 73],1048447,4) :=
  node (add c90 (add c91 (add c89 (add c87 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : Covers (662743171819463504507875901722269863750334211658357516233778448978114826072900272031682002944,413747301051519741503215018980922173203423415656873729532691791427004062172914212204031984613,[259979263, 229637851, 4194271, 1048573, 1048447, 391711, 5503, 1471, 127],259979263,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : Covers (15822418120709114438883000746404162497363455737213032820375328041833747972096,9877858560223271206234368528723631153294168612849115459672878828804186076033,[5978143, 1048573, 1048447, 786431, 391711, 131071, 126943, 5503, 73],5978143,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : Covers (16651616725277596111290927158990400916084882738927012929323300526862255521792,10395523296541320060081790755632211509859768208140487843843474095560330696947,[6291437, 1048447, 786431, 391711, 131071, 126943, 5503, 1471, 127, 73],6291437,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : Covers (3528097913870077990962255725674351454837186859139577335468113518395392,2202575235116144169675552438102149989248312914004464020969598713865867,[1397761, 1048447, 786431, 524287, 391711, 131071, 126943, 1471, 73],1397761,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : Covers (2524104900455211968104910367912671438225668503750693848786927616,1575788160576911338687767392352591028972988167508224954745195147,[1048447, 786431, 524287, 391711, 131071, 126943, 5503, 1471, 127, 73],1048447,5) :=
  node (add c99 (add c97 (add c98 (add c96 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : Covers (23859623054236561064157376557040473784580455739076803998615851154924346121575120838493090314332726312161436931981312,14895445217179595390899861074465609599252185794779582039468356468660873441634632606779420628414464101171109004796137,[2147483647, 1073733343, 5591041, 1048573, 1048447, 391711, 126943, 1471, 73],2147483647,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : Covers (8301049286619938308511780599578211696973946447806951662664702504127943886119571825083949685335803432009728,5182304206210146224326231535935136134565923553208290022091137649144708888239544534736403469803923668932919,[802224127, 33554167, 5591041, 1048573, 1048447, 126943, 1471, 73],802224127,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : Covers (11110502786113210517986387273781222190978217748495193197678705283871081714320518466873602156682278174982144,6936232198083692970212341307046800342527677368981418855697743280026417561648902561715023214989103058427671,[1073733343, 5591041, 1048573, 1048447, 391711, 126943, 1471, 73],1073733343,4) :=
  node (add c101 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : Covers (10347543780956857867670343367655742831227766871413460731344024726376646559949355979834041697304576,6459920652835396739851769050490220589645670870240842335188377660380075913921677071096620695133897,[33554167, 5591041, 1048573, 1048447, 391711, 126943, 1471, 73],33554167,4) :=
  node (add c102 (add c103 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : Covers (55156670613946310334515169110063367685343179094425441791487127321873174759573815296,34434045173466028348930252483460815119346746662452027855282170809077151230162137151,[4194271, 2795521, 1048573, 1048447, 391711, 126943, 1471, 73],4194271,4) :=
  node (add c104 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : Covers (3365466781476241346033272150832699509513908546005096501411315712,2101047541234531259756861463880916994654703491811235779708624801,[1048573, 1048447, 391711, 131071, 126943, 5503, 1471, 127, 73],1048573,4) :=
  node (add c105 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : Covers (2407467895837668599782640977819282823969971332627554107392,1502973598643432942902948258092770573021800975641329466101,[786431, 524287, 391711, 131071, 126943, 8191, 5503, 1471, 127, 73],786431,5) :=
  node (add c100 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : Covers (2398253522101005566633753662268496435191094565518371192832,1497221090754099062170706174226723533389849004093055807391,[783421, 524287, 131071, 126943, 8191, 5503, 1471, 127, 73],783421,4) :=
  node (add c94 (add c95 (add c67 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : Covers (3061253733110642242155254335809431487998925949894656,1911132189147468681808001284401009844502316128994571,[524287, 391711, 131071, 126943, 8191, 5503, 1471, 127, 73],524287,4) :=
  node (add c107 (add c108 (add c66 (add c106 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : Covers (4574305576517115720050341915642731542951764231716864,2855728047336857603127115824399085869742810720260193,[783421, 131071, 126943, 8191, 5503, 1471, 127, 73],783421,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : Covers (3907054219567947413481944315261138605348749312,2439164653273228079794049837210678382772052533,[262111, 131071, 126943, 12241, 5503, 1471, 127, 73],262111,4) :=
  node (add c65 (add c63 (add c64 (add c62 (add c47 (add c48 (add c49 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : Covers (2189579295952779466263237716538499465941614592,1366945054133392897928846079095168681679782873,[146891, 131071, 126943, 8191, 5503, 1471, 127, 73],146891,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : Covers (2228513894984916410180398466719575090244091904,1391251924407245089345543807060779785127561109,[149503, 131071, 126943, 12241, 8191, 5503, 1471, 127],149503,4) :=
  node (add c42 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : Covers (2907752719141277918762780191164925032133558272,1815300724039288220461961137817658331034283413,[195071, 131071, 126943, 12241, 8191, 5503, 1471, 73],195071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : Covers (2930290664675960560111458236445853954011561984,1829371163493371112277446193209696611437438349,[196583, 131071, 126943, 12241, 5503, 1471, 127, 73],196583,5) :=
  node (add c44 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : Covers (7815062426248473986386054896989194837020377088,4878934186549442527291807695982522432360378261,[524287, 131071, 126943, 12241, 8191, 5503, 1471, 127, 73],524287,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : Covers (4456483719194690018502842734594736221725917184,2782174799599510323515116485053963502678473269,[262111, 149503, 126943, 12241, 5503, 1471, 127],262111,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : Covers (6659970358523037543217348054471269208905744384,4157812808031420994671836716036233113443111669,[391711, 149503, 126943, 8191, 5503, 1471, 127],391711,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : Covers (14906048634049365971347913545587911294976,9305846199790272364738793248702566404203,[131071, 126943, 12241, 8191, 5503, 1471, 127, 73],131071,4) :=
  node (add c111 (add c112 (add c113 (add c114 (add c115 (add c116 (add c109 (add c110 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : Covers (16705164306280360918146039707477565505536,10429042687805791501772673429631029607463,[146891, 126943, 8191, 5503, 1471, 127, 73],146891,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : Covers (2616017002217331528052581249486741354167361286388155023536160768,1633168993863580433670001998390189406178990078690348217971287769,[1048447, 783421, 524287, 132071, 131071, 3967, 1471, 127, 73],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : Covers (4064882663905170396343169819803764635474067456,2537697351744078095889335812532014405607932301,[262111, 132071, 131071, 12241, 3967, 1471, 127, 73],262111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : Covers (6074744071403148678016938318180671823078752256,3792454217293530508139328835732677738954445901,[391711, 132071, 131071, 8191, 3967, 1471, 127, 73],391711,5) :=
  node (add c121 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : Covers (1351982994809640838985632870264210730268242567233536,844036634499198038196763566649778504892582969158471,[524287, 149503, 146891, 131071, 8191, 5503, 3967, 1471, 127],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : Covers (1302925694931700831838439090357130458811858107071733179218919424,813410402628706848723239167565465949728489470254691740459141791,[1048573, 524221, 146891, 131071, 5503, 3967, 1471, 127, 73],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126 : Covers (1392709376999970003218391742958496268072951492779297472512,869462942384792049639225268590302855944322072352498133901,[587563, 524287, 262111, 131071, 5503, 3967, 1471, 127, 73],587563,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c127 : Covers (4521009330261965366312624183556049691335458816,2822458387496417650985306591444299869419893721,[262111, 146891, 131071, 5503, 3967, 1471, 127, 73],262111,5) :=
  node (add c125 (add c126 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c128 : Covers (2578702916735917737933412304428502522026524672,1609875191448954557707445667448894412588111033,[149503, 146891, 131071, 8191, 5503, 3967, 1471, 127],149503,5) :=
  node (add c124 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129 : Covers (1795428115646231637819659173189691171574262819454976,1120879225605333618186824691165142471137789601655051,[524287, 195071, 149503, 131071, 12241, 8191, 5503, 3967, 1471],524287,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c130 : Covers (1897231548044261712672164941048042006074319624255913852928,1184433654360618068805860578147655514535907676857029185479,[1048573, 196583, 149503, 131071, 12241, 5503, 3967, 1471, 127],1048573,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131 : Covers (1809344450696147065130515291288971504227951126249472,1129567187368564772129227605658028114910366447407123,[524287, 196583, 149503, 131071, 12241, 5503, 3967, 1471, 127],524287,5) :=
  node (add c130 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132 : Covers (8050365866250750471539315199595256113272130513740941707389217145880576,5025804141355662341445352706819893028842088000695850508338841128094613,[4194271, 2031103, 524287, 391711, 262111, 149503, 5503, 1471, 127],4194271,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c133 : Covers (1973721812138418017299436911132127204954883340340542417252909056,1232185695962469210628829995789232565130690706046119677858165663,[1397761, 783421, 262111, 149503, 131071, 3967, 1471],1397761,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c134 : Covers (944989244628118878901872541041847474485518922087244234752,589952606966415614592918375310896339746578158554151174901,[524287, 391711, 262111, 149503, 131071, 5503, 3967, 1471, 127],524287,4) :=
  node (add c132 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135 : Covers (2100727161673909533105304561591318578823392598008226706636317142540875626184704,1311473626463244064379630469333510250230443792484331609800817086368329467913859,[779943551, 1048573, 524221, 149503, 131071, 12241, 5503, 1471, 127],779943551,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c136 : Covers (2693434872673849008377089014759004737336930503924759296729614020247552,1681498135065987697845110420476456058587814123081750578896468221926909,[2031103, 1048573, 524221, 149503, 131071, 12241, 5503, 1471, 127],2031103,4) :=
  node (add c135 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c137 : Covers (4941643100277137908648050767169785593610347939426678184777171198803968,3085044617167424929176067331339316162495219081264772764900661578862591,[2795521, 524287, 524221, 149503, 131071, 12241, 3967, 1471],2795521,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138 : Covers (1326094022105145284720570199634782235344389309422244895746162688,827874379126015617053940849123090290639034122386580384597171203,[1048573, 524221, 149503, 131071, 12241, 5503, 3967, 1471, 127],1048573,4) :=
  node (add c136 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c139 : Covers (1767699592518727417866162658412198363529368733076211950675820544,1103566961996502594391552533978215925580676761599992546970908671,[1397761, 524287, 524221, 149503, 131071, 12241, 3967, 1471],1397761,4) :=
  node (add c137 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c140 : Covers (1264664222177114142369131982706782959852513327073000947712,789524791431798851442809274245179201294553762481563405311,[524287, 524221, 149503, 131071, 12241, 5503, 3967, 1471, 127],524287,4) :=
  node (add c138 (add c139 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141 : Covers (1897235166733163104966295202078624584017328080158166351872,1184437043251798387586571198700377368425296220453088278421,[786431, 524287, 262111, 149503, 131071, 12241, 5503, 3967, 1471, 127],786431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c142 : Covers (1802423943763959653667206842502303074809110492872704,1125247444560737944280362426134724568311970654534923,[391711, 262111, 149503, 131071, 5503, 3967, 1471, 127],391711,4) :=
  node (add c134 (add c133 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c143 : Covers (15304814762586706145112239143135686015915815062891174429583104245950033083943092224,9554720540484553994363749651392145829786868287298863381389958853057464243199376757,[6267367, 1048573, 1048447, 786431, 149503, 131071, 5503, 3967, 1471, 127],6267367,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c144 : Covers (4730161384019816747656741243725883129655032740243454478828100835576463228928,2953018308169647051973379289422991196693823556142585071132328192650973516481,[2031103, 1048447, 786431, 783421, 524287, 149503, 131071, 5503, 1471, 127],2031103,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c145 : Covers (2328862226660878393059509135783240606908869629641541978563431924498432,1453898846178478911199175664367090785988609911039757743025502986628927,[1048447, 786431, 783421, 524287, 149503, 131071, 5503, 3967, 1471, 127],1048447,5) :=
  node (add c144 (add c143 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c146 : Covers (67837620122324661911939898737359524943247663109007320520840917235321647505150929128128512,42350699995769727123411970191702420286312533854239960808748867827177001153586204109040061,[5591041, 1048573, 1048447, 783421, 149503, 131071, 3967, 1471],5591041,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c147 : Covers (12133269634233594008404855255488963406686564527507988765035375737710725032140865536,7574743235789136070261686543114675833411440526771304450950881566988509144108620221,[2795521, 1048573, 1048447, 783421, 149503, 131071, 3967, 1471],2795521,4) :=
  node (add c146 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c148 : Covers (9101048139276535070967100439954782839734624531069451999830475014022852639165775872,5681740923399820248812024191716449975639466046044032902656695085333730601457601993,[2096893, 1397761, 1048573, 783421, 149503, 131071, 3967, 1471],2096893,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c149 : Covers (347641912604755197192426454526894163078984500978618892823746407435498806928827273564704686997504,217031149144822154088618948905970693847794196350123296779733500515595232268087409368225521801023,[6267367, 4194271, 2096893, 2031103, 1048573, 149503, 5503, 1471, 127],6267367,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c150 : Covers (6306869815937290606635309591800211813348002498077443487399669654291476381696,3937351485956646315098059768305336575097920412261341243913882807204458182723,[2031103, 1048573, 1048447, 783421, 149503, 131071, 5503, 1471, 127],2031103,4) :=
  node (add c149 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c151 : Covers (17628870523088620821021274199049298614038069629375979410765169766637235032358387712,11005624820341688281905836572053501944901543721341454873132076982629341234050790723,[2096893, 2031103, 1397761, 783421, 524287, 149503, 131071, 1471],2096893,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c152 : Covers (4139194645769707621815548717054562832125543506961849211426772732608512,2584083161947172557283055952526552468193936121369634237013889432249537,[1397761, 1048447, 783421, 524287, 149503, 131071, 3967, 1471],1397761,4) :=
  node (add c151 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c153 : Covers (2221247240359920943203200478977727657364857035963197009831133184,1386716587656294415644449041646445443583328400042880320154955841,[786431, 783421, 524287, 149503, 131071, 8191, 5503, 3967, 1471, 127],786431,5) :=
  node (add c145 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c154 : Covers (2824461924692689187626139931968342663275219009352616640512,1763303567199531065846144215635504505269156989033850802111,[783421, 524287, 149503, 131071, 8191, 5503, 3967, 1471, 127],783421,4) :=
  node (add c153 (add c152 (add c150 (add c147 (add c148 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c155 : Covers (2835313841531027904760397945140330061403505436358944489472,1770078396744910355536102608490767344229128910308608424021,[786431, 524287, 391711, 149503, 131071, 8191, 5503, 3967, 1471, 127],786431,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c156 : Covers (4601400885762906558050830310284859985931272192,2872647039681647807389535719279582570599167893,[262111, 149503, 131071, 12241, 5503, 3967, 1471, 127],262111,4) :=
  node (add c142 (add c141 (add c140 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c157 : Covers (6876541111295780634489099478476006725404065792,4293018776627985640741374555568917627691972693,[391711, 149503, 131071, 8191, 5503, 3967, 1471, 127],391711,4) :=
  node (add c154 (add c155 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c158 : Covers (3451050664322179918538122732713644989448454144,2154482539846619832513923873103907048830824429,[196583, 149503, 131071, 12241, 5503, 3967, 1471, 127],196583,5) :=
  node (add c131 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c159 : Covers (6003882662587902050059473795268944022739091456,3748219973363335313908644791713794717359185301,[262111, 195071, 131071, 12241, 5503, 3967, 1471, 73],262111,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c160 : Covers (30777777756868756408195301197859990274048,19214644787607257428877920304472703361131,[262111, 131071, 12241, 5503, 3967, 1471, 127, 73],262111,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c161 : Covers (17248387446061093602401355846188078727168,10768179845547945912171967568870821405511,[146891, 131071, 8191, 5503, 3967, 1471, 127, 73],146891,5) :=
  node (add c127 (add c128 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c162 : Covers (17555094332815386392270595433573663113216,10959658464092112911665423119516474205963,[149503, 131071, 12241, 8191, 5503, 3967, 1471, 127],149503,4) :=
  node (add c156 (add c157 (add c158 (add c129 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c163 : Covers (88738574253098977127506490035273728,55399791918814063965008282215232303,[99053, 12241, 8191, 3967, 1471, 127, 73],99053,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c164 : Covers (113724125931162765284331615795806208,70998513781006266563456395760332693,[126943, 12241, 8191, 5503, 1471, 127, 73],126943,4) :=
  node (add c119 (add c120 (add c117 (add c118 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c165 : Covers (117422238420479628586998310637666304,73307281219053215732563380798488821,[131071, 12241, 8191, 5503, 3967, 1471, 127, 73],131071,4) :=
  node (add c160 (add c161 (add c162 (add c122 (add c123 (add c159 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c166 : Covers (66050009111519791080186549733687296,41235100994401022623728363834335477,[73727, 12241, 8191, 5503, 3967, 1471, 127, 73],73727,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c167 : Covers (63254924090524487421194280376467456,39490102349365537786612619328752357,[70607, 12241, 8191, 5503, 3967, 127, 73],70607,5) :=
  node (add c14 (add c15 (add c13 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c168 : Covers (87729835235906441255703510773661696,54770026382176257578279971858409677,[97927, 8191, 5503, 3967, 1471, 127, 73],97927,4) :=
  node (add c39 (add c40 (add c22 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c169 : Covers (43689328943557361808248394875928576,27275111834117143926802407789670517,[48767, 12241, 8191, 5503, 3967, 1471, 73],48767,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c170 : Covers (66444187768326821083377767207141376,41481190546906026895629302162045917,[74167, 12241, 8191, 5503, 3967, 1471],74167,4) :=
  node (add c18 (add c19 (add c20 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c171 : Covers (4404726893484239603590766843542779199488,2749851344331658278421513723310835058991,[131071, 28031, 16381, 6121, 5503, 3967, 1471, 127],131071,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c172 : Covers (84646476592956392169090401987198976,52845957567597163179683140039563137,[70607, 16381, 6121, 5503, 3967, 127, 73],70607,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c173 : Covers (1198822748030766940985304809472,748452102023838474650999759791,[16381, 6121, 5503, 3967, 1471, 127, 73],16381,4) :=
  node (add c172 (add c171 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c174 : Covers (895860583652340916343676076032,559294437511373345229405290251,[12241, 8191, 5503, 3967, 1471, 127, 73],12241,4) :=
  node (add c163 (add c164 (add c165 (add c166 (add c167 (add c168 (add c169 (add c170 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c175 : Covers (72150147790754493464799726054408192,45044075967540253881128275227509861,[70607, 12241, 9343, 5503, 3967, 127],70607,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c176 : Covers (70874548639960751136571392,44251106067794034329581393,[7933, 6121, 5503, 1471, 127, 73],7933,4) :=
  node (add c10 (add c11 (add c12 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c177 : Covers (54884450068555439246671872,34266298320239348655819803,[6143, 6121, 5503, 3967, 1471, 127, 73],6143,5) :=
  node (add c2 (add c3 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c178 : Covers (73179266758073918995562496,45690257128614765560771611,[8191, 6121, 5503, 3967, 1471, 127, 73],8191,4) :=
  node (add c173 (add c174 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c179 : Covers (29563330845634786083434457640992768,18456314420290602367565953250438963,[24571, 16381, 5503, 3967, 3061, 1471, 127, 73],24571,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c180 : Covers (2410847603493215541215628252080988827389848792858624,1505081117718512533083260705297504714261021823446717,[1048447, 524287, 131071, 24571, 18541, 5503, 3967, 3061, 1471],1048447,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c181 : Covers (1807988538195330211915797881268525713520814756724736,1128718605241516803329027102004177921427337662412381,[786271, 524287, 131071, 18541, 8191, 5503, 3967, 3061, 1471],786271,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c182 : Covers (2299444134085062436301684253373547212059967488,1435533811168816862543610411682712349084905411,[524287, 131071, 24571, 18541, 8191, 5503, 3967, 3061, 1471],524287,5) :=
  node (add c180 (add c181 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c183 : Covers (33461316111571249149007551799492608,20889965549515173585070529223880643,[24571, 18541, 8191, 5503, 3967, 3061, 1471],24571,5) :=
  node (add c182 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c184 : Covers (1203130833698306449757221945344,751142176561418028064220147753,[16381, 6143, 5503, 3967, 3061, 1471, 127, 73],16381,5) :=
  node (add c179 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c185 : Covers (1748072280776894769693651369984,1091382390839283956166076780213,[23801, 8191, 6143, 5503, 3061, 1471, 127, 73],23801,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c186 : Covers (56240243913801486287917819512225792,35111196051220339480565152695993727,[63463, 9343, 8191, 5503, 3061, 1471, 127],63463,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c187 : Covers (886175531227175820747476041728,553254590095336487095869289129,[9343, 8191, 7933, 5503, 3061, 1471, 127],9343,4) :=
  node (add c186 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c188 : Covers (11577025259712634945536,7229391613754947611433,[7933, 5503, 3061, 1471, 127, 73],7933,4) :=
  node (add c187 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c189 : Covers (1459166279268040704,911306140647289501,[5503, 3967, 3061, 1471, 127, 73],5503,4) :=
  node (add c188 (add c176 (add c177 (add c178 (add c175 (add c184 (add c185 (add c183 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem full : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro p prime high residue far T allowed balance st listed seen
  obtain rfl := List.mem_singleton.mp listed
  change SharpCheck.Inv T 1014272730602209046504779410309120 633452801659142478309199894310155 [5503, 3967, 3061, 1471, 127, 73] 5503 4 at seen
  have exactRatio : ((1459166279268040704 : ℕ) : ℚ) / ((911306140647289501 : ℕ) : ℚ) =
      ((1014272730602209046504779410309120 : ℕ) : ℚ) / ((633452801659142478309199894310155 : ℕ) : ℚ) := by decide +kernel
  have reduced : SharpCheck.Inv T 1459166279268040704 911306140647289501 [5503, 3967, 3061, 1471, 127, 73] 5503 4 := by
    unfold SharpCheck.Inv at seen ⊢
    exact ⟨by decide +kernel, exactRatio.trans seen.2.1, seen.2.2⟩
  exact c189 p prime high residue far T allowed balance reduced

end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := WindowCover.full
