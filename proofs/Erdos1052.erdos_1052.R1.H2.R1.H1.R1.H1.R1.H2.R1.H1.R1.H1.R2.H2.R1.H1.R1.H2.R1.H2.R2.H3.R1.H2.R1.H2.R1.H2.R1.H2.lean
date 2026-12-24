import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! A conservative sieve for the original T at 131. The recurrence and soundness argument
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
  3487678767926884782009194591967242416772339912410500411039865802892986869553072247901286615896913573983482472419725985

private def keep (r : ℕ) : Bool :=
  (fun g => sel (sel (Nat.beq g 1) true (Nat.beq g r)) (fermatF 3 r) false)
    (Nat.gcd r wheel)

private def test (r : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (keep (Nat.succ n)) true false) r

private theorem keep_prime {r : ℕ} (hr : r.Prime) : keep r = true := by
  have ok : fermatF 3 r = true := by
    rw [FastSharp.fermatF_eq]
    exact TernaryCheck.fermat_ok Nat.prime_three hr
  have hg : Nat.gcd r wheel = 1 ∨ Nat.gcd r wheel = r :=
    (Nat.dvd_prime hr).mp (Nat.gcd_dvd_left r wheel)
  dsimp only [keep]
  rcases hg with h | h
  · rw [h, ok]
    rfl
  · rw [h, ok, TernaryCheck.beq_false hr.ne_one]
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
private theorem c0 : Covers (1576360837750044456124416,984119324698274787770533,[262111, 733, 131, 127, 73, 61],262111,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : Covers (788276644051298021277696,492117858493262681489413,[131071, 8191, 733, 131, 127, 73, 61],131071,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : Covers (734139833647104,458379922300933,[733, 131, 127, 73, 61],733,4) :=
  node (add c0 (add c1 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : Covers (1524290335801344,952404668027723,[1523, 367, 131, 73, 61],1523,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : Covers (180158801289075542590488576,112477449515611989811046237,[9343, 8191, 1531, 1471, 131, 127, 61],9343,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : Covers (2355820329620441660805284364288,1470825448401111862131245116639,[15607, 8191, 6143, 1471, 383, 131, 127, 73],15607,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : Covers (2998843197968351232,1872941720565699929,[1951, 1471, 383, 131, 127, 73],1951,5) :=
  node (add c5 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : Covers (1467839917007062785961601531904,916411587425195845412277683971,[9343, 8191, 6143, 1951, 1531, 131, 127, 23],9343,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : Covers (19175907252678319669248,11974773211981733467267,[6143, 1951, 1531, 131, 127, 73, 23],6143,6) :=
  node (add c7 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : Covers (200085866037202920953284674493374662137815150060245014806528,124913052489172234688048259514910531654921827508068622367337,[524221, 131071, 24571, 24481, 131, 127, 73, 61, 23],524221,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : Covers (452130527432673348736206750494100553728,282279093839554421122687962744483548647,[24481, 8191, 6143, 131, 127, 73, 61, 23],24481,6) :=
  node (add c9 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : Covers (453792636225620844912428407529656025088,283316842234046472015259422923683888477,[24571, 12241, 8191, 131, 127, 73, 61, 23],24571,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : Covers (342431347098138601105577386147439443968,213787699803079062212971590917261119867,[18541, 12241, 8191, 6143, 131, 61, 23],18541,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : Covers (18467875477194401958018411506171904,11530537716578343250794001991114887,[12241, 8191, 6143, 131, 127, 73, 61, 23],12241,6) :=
  node (add c10 (add c11 (add c12 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : Covers (14096048722341487656896261812912128,8800736368433253900185308439097001,[9343, 8191, 6143, 6121, 131, 127, 61, 23],9343,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : Covers (1543923893864658205677950337024,964041229228135956577397669863,[8191, 6287, 6121, 127, 73, 61, 23],8191,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : Covers (2294278763401934839989625946112,1432644696147363486925819378007,[9343, 8191, 6121, 131, 127, 61, 23],9343,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : Covers (4895872356452401152,3058389838181472959,[3061, 131, 127, 73, 61, 23],3061,5) :=
  node (add c16 (add c13 (add c14 (add c15 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : Covers (3121078654407278592,1949336352267903869,[1951, 1531, 131, 127, 73, 23],1951,5) :=
  node (add c8 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : Covers (1590563828662272,993926397424027,[1523, 383, 131, 73, 61, 23],1523,6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : Covers (1598913245085696,999147284606819,[1531, 131, 127, 73, 61, 23],1531,5) :=
  node (add c17 (add c18 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : Covers (3561397515400085100558286848,2223384858085046493490638277,[66943, 9343, 8191, 487, 127, 23],66943,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : Covers (1645172643776737746358370304,1027087274400550606144401919,[18541, 15583, 8191, 523, 23],18541,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : Covers (2487190138623099585045725184,1552790215669156681993081829,[28031, 15583, 8191, 523, 127, 23],28031,5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : Covers (88726817159785230630912,55395462725880513788059,[15583, 8191, 523, 127, 73, 23],15583,4) :=
  node (add c22 (add c23 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : Covers (53199652177941041774592,33213104552903910692539,[9343, 8191, 523, 487, 127, 23],9343,4) :=
  node (add c21 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : Covers (5693455926577594368,3554865091823173573,[8191, 523, 487, 127, 73, 23],8191,4) :=
  node (add c24 (add c25 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : Covers (1424184311808,891163184269,[523, 127, 73, 61, 23],523,4) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : Covers (1326339588096,829821167761,[487, 131, 127, 73, 23],487,4) :=
  node (add c26 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : Covers (1043677052928,652610897849,[383, 131, 127, 73, 61, 23],383,5) :=
  node (add c19 (add c20 (add c6 (add c4 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : Covers (2717908992,1703944903,[131, 127, 73, 61, 23],131,4) :=
  node (add c27 (add c28 (add c29 (add c2 (add c3 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exclude : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro p prime high residue far T allowed balance W member fixed
  obtain rfl := Finset.mem_singleton.mp member
  apply c30 p prime high residue far T allowed balance
  unfold SharpCheck.Inv
  rw [fixed]
  decide +kernel

end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := WindowCover.exclude
