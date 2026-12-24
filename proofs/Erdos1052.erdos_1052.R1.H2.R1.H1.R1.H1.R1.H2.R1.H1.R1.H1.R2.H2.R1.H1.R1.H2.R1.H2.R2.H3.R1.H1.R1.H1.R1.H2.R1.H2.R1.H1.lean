import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  1175347744791360171537098577492960694452278550482338638520434775574936575039385347542733589557259874432433593205447656945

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
open private table in Profile267Arm367.table_eq

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ

private abbrev Allowed (T : Finset ℕ) : Prop :=
  ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)

private abbrev Balance (p : ℕ) (T : Finset ℕ) : Prop :=
  (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r)

private def Covers (st : State) : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, Allowed T → Balance p T →
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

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
      s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ≠ 0 := by decide +kernel) : Covers s :=
  of_check_at (by decide) Profile267Arm367.table_eq h ok

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem full : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  have c0 : Covers (42225404251061823016576965672960,26361490105132621990531917731905,[131071, 65983, 733, 127, 73, 31],131071,4) := node empty
  have c1 : Covers (636822626970129282489816097112259040475181219840,397565444794820033905306891445028399855465478315,[1048447, 524287, 197971, 131071, 733, 127, 73, 31],1048447,5) := node empty
  have c2 : Covers (773624539225604455836301756387156064993280,482971235931884938087889634897767004009745,[524287, 252151, 131071, 8191, 1151, 127, 73, 31],524287,5) := node empty
  have c3 : Covers (395730369228454050642260457496919516486628802560,247052678525775758090978692184168519994394286245,[524287, 507901, 131071, 8191, 1151, 733, 127, 73, 43],524287,5) := node empty
  have c4 : Covers (571016291365933497451271721750665669408518758224363520,356482738292413272571070200626823393870138687646236105,[1048447, 699007, 524287, 253951, 131071, 1151, 733, 73],1048447,5) := node empty
  have c5 : Covers (683899710897219680889378415932641418635296442060636160,426955399415207480739637637819074525165516859350236145,[1178623, 744727, 524287, 253951, 131071, 8191, 73, 43],1178623,5) := node empty
  have c6 : Covers (642509744779563369872765791472754802350824958763991040,401115822987270930470549060472011924916292512264857435,[1048573, 786431, 253951, 131071, 8191, 1151, 733, 127, 73, 43],1048573,6) := node empty
  have c7 : Covers (642432538757058305867169649960829495119197811853230080,401067623583227152748598095511423130905251361237179465,[1048447, 786431, 524287, 253951, 131071, 1151, 733, 127, 73, 43],1048447,6) := node empty
  have c8 : Covers (646889519057273086187415109975409631387012884563230720,403850099037869819868022878116776079354917067989469305,[1048447, 791887, 524287, 253951, 131071, 733, 127, 73],1048447,5) := node empty
  have c9 : Covers (237231124966959003546232095303185377756816430787489942904704155019651317760,148102228793630733891759758458561839706831086512633247690388850163420557485,[16252861, 2096893, 1048573, 131071, 1151, 733, 127, 73, 43],16252861,5) := node empty
  have c10 : Covers (1796147155347235252938299093831503836831459388365304642928640,1121326074252843810830269064256264975115040706900454972532335,[2096893, 1048573, 253951, 131071, 1151, 733, 127, 73, 43],2096893,5) := node (add c9 empty)
  have c11 : Covers (2713246122223844276303530446109420715288022593672020355973120,1693866843861689492901750163100356755538132993044110046959845,[3167551, 1048573, 1048447, 253951, 131071, 733, 127, 73],3167551,5) := node empty
  have c12 : Covers (8467880125327505178726751646209930178566960379831670969110448046080,5286456338070609100250536134726200302836885603766918563137329055035,[4194271, 2096893, 1178623, 524287, 253951, 733, 127, 73, 43],4194271,5) := node empty
  have c13 : Covers (2018915350584679576986602596638923316982532458512864918896640,1260399325191578965748883687946296341566123315295296504002085,[2096893, 1178623, 524287, 253951, 131071, 733, 127, 73, 43],2096893,5) := node (add c12 empty)
  have c14 : Covers (856575084552311777771455826489800551115821490435522560,534755981470129286916532729260036146391370807618917595,[1048573, 1048447, 253951, 131071, 1151, 733, 127, 73, 43],1048573,5) := node (add c10 (add c11 empty))
  have c15 : Covers (1398759876153622757513280468739991270114467599058206720,873239836657574881583303286835041063422423756920475305,[1712287, 1048447, 524287, 253951, 131071, 1151, 127, 43],1712287,5) := node empty
  have c16 : Covers (616997236922835549485921199692697807985720688640,385188854599106888443595983503959741746523255815,[791887, 524287, 253951, 131071, 8191, 733, 127, 73],791887,5) := node (add c8 empty)
  have c17 : Covers (785853995941682811074162014552124228068693770240,490605572601446167739121887509175328353332712215,[1008607, 524287, 253951, 131071, 8191, 1151, 127, 73],1008607,5) := node empty
  have c18 : Covers (580252659794149517479177766558835912585605283840,362249336229827078497227389775250037684244121615,[744727, 524287, 253951, 131071, 8191, 1151, 73, 43],744727,5) := node (add c5 empty)
  have c19 : Covers (816895216315025718520062319387854887796017725440,509984504150048958838853116816889378604418393015,[1048447, 524287, 253951, 131071, 1151, 733, 127, 73, 43],1048447,5) := node (add c14 (add c15 (add c13 empty)))
  have c20 : Covers (612746210357650838064615174010374854183705640960,382534952728394618658452068165031833659928791095,[786431, 524287, 253951, 131071, 8191, 1151, 733, 127, 73, 43],786431,6) := node (add c6 (add c7 empty))
  have c21 : Covers (544630054486186723090960850467229342235875082240,340010261169532911602656310358867347486462060215,[699007, 524287, 253951, 131071, 8191, 1151, 733, 73],699007,5) := node (add c4 empty)
  have c22 : Covers (607959130589231690892235367963418800635395440640,379546394610055874970782673765769907838074613815,[780287, 524287, 253951, 131071, 8191, 1151, 733, 73, 43],780287,6) := node empty
  have c23 : Covers (438616183781404359669299729052348406363922104320,273826151173822817019477846891879281889983092535,[562943, 524287, 253951, 131071, 8191, 1151, 127, 73, 43],562943,6) := node empty
  have c24 : Covers (754795778710277653965493121141280205701120,471216487392927457844613145441654132172635,[507901, 131071, 8191, 1151, 733, 127, 73, 43],507901,5) := node (add c3 empty)
  have c25 : Covers (779147097724470568421192390455086840545280,486418964573363230414940494671537405900745,[524287, 253951, 131071, 8191, 1151, 733, 127, 73, 43],524287,5) := node (add c16 (add c17 (add c18 (add c19 (add c20 (add c21 (add c22 (add c23 empty))))))))
  have c26 : Covers (389525993497383937130004081434180683038720,243179329686390869289702906993405026250985,[262111, 253951, 131071, 1151, 733, 127, 73, 43],262111,5) := node empty
  have c27 : Covers (836593978464897841776465852837273419120640,522282931245334744175380749268776990255305,[562943, 253951, 131071, 8191, 1151, 127, 73, 43],562943,6) := node empty
  have c28 : Covers (868937570984420274964177246548105080340480,542474967944651487384254448075024980577445,[584707, 253951, 131071, 8191, 733, 73, 43],584707,5) := node empty
  have c29 : Covers (421570261394963824082921289450506458888100904960,263184454655558289209654998109185822577343107845,[524287, 524221, 131071, 1151, 733, 127, 73, 43, 31],524287,5) := node empty
  have c30 : Covers (562130138142181886194312037068683914094512701440,350935533096571547239758253223941151312749534615,[699007, 524287, 262111, 131071, 1151, 733, 73, 31],699007,5) := node empty
  have c31 : Covers (598897371014853666541323725539746088708252631040,373889198186013070915203202040474590088067820015,[744727, 524287, 262111, 131071, 1151, 73, 43, 31],744727,5) := node empty
  have c32 : Covers (470212055960502435326782815891028477560162877440,293551370372967738051145881182607554374453821115,[584707, 524287, 262111, 131071, 733, 73, 43, 31],584707,5) := node empty
  have c33 : Covers (843245066540440494435420696125449446269198008320,526434677686591574911030978027097933004195548485,[1048573, 262111, 131071, 1151, 733, 127, 73, 43, 31],1048573,5) := node empty
  have c34 : Covers (632435006179374749821983731138984429261433077760,394826635825778366264301105484147173873848086295,[786431, 524287, 262111, 131071, 1151, 733, 127, 73, 43, 31],786431,6) := node empty
  have c35 : Covers (804182696252663612139363264896373023047680,502048667748064822297571058979296561139945,[524287, 262111, 131071, 1151, 733, 127, 73, 43, 31],524287,5) := node (add c30 (add c31 (add c32 (add c33 (add c34 empty)))))
  have c36 : Covers (1486105151604596268503556042585538560,927772316638335931302779765036206135,[253951, 131071, 8191, 1151, 733, 127, 73, 43],253951,5) := node (add c24 (add c25 (add c26 (add c27 (add c28 empty)))))
  have c37 : Covers (1150392574671740930756611726135787520,718186836522455089301850965541039455,[196583, 131071, 1151, 733, 127, 73, 43, 31],196583,6) := node empty
  have c38 : Covers (3068088054925618102717018926628208640,1915404800821273515028255429872445495,[524287, 131071, 8191, 1151, 733, 127, 73, 43, 31],524287,5) := node empty
  have c39 : Covers (1533856766228987907675482301514383360,957583666480505567175175159748947735,[262111, 131071, 1151, 733, 127, 73, 43, 31],262111,5) := node (add c35 (add c29 empty))
  have c40 : Covers (874884484412383287102899928296325120,546187038658564592136118712713113655,[149503, 131071, 8191, 1151, 733, 127, 43, 31],149503,5) := node empty
  have c41 : Covers (1158515030688733038007914869198684160,723257688676981002854655476308353835,[197971, 131071, 8191, 733, 127, 73, 31],197971,5) := node (add c1 empty)
  have c42 : Covers (1141544481373691891733578331098972160,712662968757582480301965936520737335,[195071, 131071, 8191, 1151, 733, 73, 43, 31],195071,6) := node empty
  have c43 : Covers (1878780255100420750331325138987909120,1172919522166432365899529247390910405,[321053, 131071, 8191, 1151, 127, 43, 31],321053,6) := node empty
  have c44 : Covers (888714658341974242105422570362833427496960,554822153341406741664630992171257233059785,[524287, 253951, 149503, 8191, 1151, 733, 127, 43],524287,5) := node empty
  have c45 : Covers (1749555373979939332192347000164843520,1092244896962982076961266885183960855,[262111, 149503, 1151, 733, 127, 43, 31],262111,5) := node empty
  have c46 : Covers (5851913556910740094598806241280,3653351696344318121617082685385,[131071, 8191, 1151, 733, 127, 73, 43, 31],131071,5) := node (add c36 (add c37 (add c38 (add c39 (add c40 (add c41 (add c42 (add c43 (add c2 empty)))))))))
  have c47 : Covers (6674838900851312920401763368960,4167108198293784224856136847305,[149503, 8191, 1151, 733, 127, 43, 31],149503,5) := node (add c45 (add c44 empty))
  have c48 : Covers (11338082516514558933285187092480,7078395042674092143210777098185,[253951, 8191, 1151, 733, 127, 73, 43],253951,5) := node empty
  have c49 : Covers (8838768239507545761168784097280,5518060354136162864818727836885,[197971, 8191, 733, 127, 73, 31],197971,5) := node empty
  have c50 : Covers (4484657386509475868394934763520,2799766674876194752173029155945,[100447, 8191, 1151, 733, 127, 31],100447,5) := node empty
  have c51 : Covers (8709293223371062406414629601280,5437228439224408757863798525385,[195071, 8191, 1151, 733, 73, 43, 31],195071,6) := node empty
  have c52 : Covers (44646557288442536122122240,27873074107501416191354935,[8191, 1151, 733, 127, 73, 43, 31],8191,5) := node (add c46 (add c47 (add c48 (add c49 (add c50 (add c51 empty))))))
  have c53 : Covers (42913451182763248220897280,26790955005293450088455305,[7873, 1151, 733, 73, 43],7873,5) := node empty
  have c54 : Covers (15479317155671501583667601678008320,9663758473811705415284424580185095,[48767, 8191, 5503, 1487, 733, 73],48767,5) := node empty
  have c55 : Covers (1141142993288379359677168096200370421760,712410766910884337969036458500628971485,[131071, 24571, 8191, 1487, 733, 127, 73, 43],131071,5) := node empty
  have c56 : Covers (2282007387213162923612227508783504424960,1424653039389176894274111856734581717885,[262111, 24571, 1487, 733, 127, 73, 43],262111,5) := node empty
  have c57 : Covers (8706230112368616940896363038638080,5435304277154247224550331183104035,[24571, 8191, 1487, 733, 127, 73, 43],24571,5) := node (add c55 (add c56 empty))
  have c58 : Covers (8897560254834800122895550570823680,5554756652298250053139203383619935,[25111, 8191, 6143, 1487, 733, 127],25111,5) := node empty
  have c59 : Covers (13059345168552925411344544557957120,8153067019782430098703819804471345,[36857, 8191, 1487, 733, 127, 73, 43],36857,6) := node empty
  have c60 : Covers (354315078641079966665162096640,221208102118523756646059630585,[8191, 6143, 1487, 733, 127, 73, 43],8191,5) := node (add c57 (add c58 (add c59 empty)))
  have c61 : Covers (56993785643642287550706468550926397064696418124526047922749440,35580969126280676743229676263057320861040553338458072541478215,[1048573, 262111, 253951, 131071, 36551, 5503, 733, 73],1048573,5) := node empty
  have c62 : Covers (395522867671233358033911407118601936447733760,246924831180024662931254218033116958738859315,[253951, 131071, 36551, 8191, 5503, 733, 73],253951,5) := node (add c61 empty)
  have c63 : Covers (232848139838709960778028489674660817424875520,145366637799840233675832343084315811642150195,[149503, 131071, 36551, 8191, 5503, 733, 31],149503,5) := node empty
  have c64 : Covers (1557470969597535589536256485944595578880,972332580616042712693607105438123727565,[131071, 36551, 8191, 5503, 733, 73, 31],131071,5) := node (add c62 (add c63 empty))
  have c65 : Covers (9112823809387254964578507439472640,5689152212263916241456631567888715,[28031, 8191, 5503, 1523, 733, 31],28031,5) := node empty
  have c66 : Covers (1030725305056382537135880472825842324807352320,643479192447240317278024121629251478183403495,[194911, 149503, 131071, 6143, 733, 43, 31],194911,5) := node empty
  have c67 : Covers (6894299183007695694669577220849223598080,4304122274785391044179876802667849328665,[194911, 131071, 6143, 733, 73, 43, 31],194911,5) := node empty
  have c68 : Covers (35371342877851008119918615687331840,22082500601738183294836498723355015,[131071, 6143, 6091, 733, 73, 43, 31],131071,5) := node (add c67 (add c66 empty))
  have c69 : Covers (3240531762745351411386201907501231776611696640,2023048148162694795721016504467877101868305855,[1048573, 16381, 6091, 733, 73, 43, 31],1048573,4) := node empty
  have c70 : Covers (15365571117007576458744403201007152449083434957767966720,9592685229188129964319983032191209544309701339977063455,[262111, 253951, 194911, 131071, 25111, 733],262111,4) := node empty
  have c71 : Covers (45379356483727957819029983621926050343421497835520,28330287230378263962581648030168854195654317499865,[196583, 194911, 131071, 25111, 733, 31],196583,5) := node empty
  have c72 : Covers (230839521444919005712723230893287603993313280,144113617303521993064413749053421985602286655,[194911, 131071, 25111, 8191, 733, 31],194911,4) := node (add c71 (add c70 empty))
  have c73 : Covers (1184326883131459354543195036187036221440,739381652669792844243853600122219811105,[131071, 25111, 8191, 6091, 733, 31],131071,4) := node (add c72 empty)
  have c74 : Covers (1322039311402559279490078179929714851840,825359687228185385568056240891479571705,[131071, 28031, 8191, 6091, 733, 43, 31],131071,5) := node empty
  have c75 : Covers (640362791460614651003006618403455631360,399780351588496353682806925753807963385,[63487, 28031, 8191, 6091, 733, 43],63487,5) := node empty
  have c76 : Covers (98880716917808339508477851779650484111933440,61731380839837746332833113979228674579346055,[131071, 63487, 33023, 8191, 6091, 733, 73],131071,5) := node empty
  have c77 : Covers (9035697045375513874383507050987520,5641077375390382649433159128428255,[25111, 8191, 6091, 733, 31],25111,4) := node (add c73 empty)
  have c78 : Covers (11882560498028073040285159957463040,7418473902573239067828091828206215,[33023, 8191, 6091, 733, 73, 31],33023,5) := node (add c76 empty)
  have c79 : Covers (5894504181162060699671496197406720,3679920691580178335405383285523605,[16381, 6091, 733, 73, 43, 31],16381,4) := node (add c69 empty)
  have c80 : Covers (10086359492512201534195542754590720,6297042726676270003036951277486855,[28031, 8191, 6091, 733, 43, 31],28031,5) := node (add c74 (add c75 empty))
  have c81 : Covers (359815906553660157469875240960,224645668248591559453353475705,[8191, 6091, 733, 73, 43, 31],8191,4) := node (add c77 (add c78 (add c79 (add c80 empty))))
  have c82 : Covers (30771615846965564314342174754766057831131491860480,19210630865601338384459188717134767252954250860105,[262111, 131071, 100447, 24571, 1523, 733, 31],262111,5) := node empty
  have c83 : Covers (23264647215983314793132640953527258755254280192440401920,14524070000922399190192286498035935279658342479010020215,[524287, 253951, 149503, 131071, 24571, 8191, 1523, 733, 43],524287,5) := node empty
  have c84 : Covers (44373793060270909868493348986677663336285171875840,27702517897492020954538805078203227010508256887945,[253951, 149503, 131071, 24571, 8191, 1523, 733, 43],253951,5) := node (add c83 empty)
  have c85 : Covers (294702975657610741147316901642949249424424960,183984020133576706240094196266427815660064815,[252151, 131071, 24571, 8191, 1523, 73, 31],252151,5) := node empty
  have c86 : Covers (174732993086374235558268290805654861297745920,109086075256612578625556918768594047711992695,[149503, 131071, 24571, 8191, 1523, 733, 43, 31],149503,5) := node (add c84 empty)
  have c87 : Covers (566113906826656947964845110224402513920,353425272835469031115720196285466375305,[63487, 24571, 8191, 1523, 733, 73, 43],63487,5) := node empty
  have c88 : Covers (895681226577054515958492339210886840320,559177601406655815654870234162682769705,[100447, 24571, 8191, 1523, 733, 31],100447,5) := node (add c82 empty)
  have c89 : Covers (5944818399386031014245185922007040,3711336859034154574683183307005665,[16381, 6143, 1523, 733, 73, 43, 31],16381,5) := node empty
  have c90 : Covers (8916864711861406060434178273443840,5566892006796179235366613578929015,[24571, 8191, 1523, 733, 73, 43, 31],24571,5) := node (add c87 (add c88 (add c85 (add c86 empty))))
  have c91 : Covers (362887217640460933600609566720,226563510105253316322763158965,[8191, 6143, 1523, 733, 73, 43, 31],8191,5) := node (add c89 (add c90 empty))
  have c92 : Covers (363355038537846743751147778891041912122754811822080,226841027830129615387657590913096448110427025906395,[1048447, 524287, 131071, 9343, 9137, 733, 43, 31],1048447,5) := node empty
  have c93 : Covers (346564673248312499762647054399495170120744960,216359079505334666785881967245932744440517285,[524287, 131071, 9343, 9137, 8191, 733, 43, 31],524287,5) := node (add c92 empty)
  have c94 : Covers (1280725582921229302006013236806911262720,799556853544188573590085592717162564955,[253951, 9343, 9137, 8191, 733, 43],253951,5) := node empty
  have c95 : Covers (661019655701279639745039089964857425920,412672981602318323334131815677162974555,[131071, 9343, 9137, 8191, 733, 43, 31],131071,5) := node (add c93 empty)
  have c96 : Covers (5755615241232347878888124354396160,3593291774914766777614147892669405,[10663, 9137, 8191, 733, 73],10663,5) := node empty
  have c97 : Covers (8841756271743091049507244296110080,5520183115903478813101130697722735,[16381, 9137, 733, 73, 43, 31],16381,5) := node empty
  have c98 : Covers (17248036269368264998098697860220618173554601492480,10767908896586795801837409190867146422171345637685,[262111, 131071, 85303, 9343, 1523, 733],262111,4) := node empty
  have c99 : Covers (551890976828201003184260382720,344584547438284508286435974965,[9343, 8191, 1523, 733, 43, 31],9343,4) := node (add c98 empty)
  have c100 : Covers (43922840155476093441146880,27425914814868948779557255,[6091, 733, 73, 43, 31],6091,4) := node (add c81 (add c68 empty))
  have c101 : Covers (39683406470082143516098560,24778330196392025141011915,[5503, 1523, 733, 73, 31],5503,4) := node (add c65 (add c64 empty))
  have c102 : Covers (59063674746168771744890880,36881574166572247488647755,[8191, 1523, 733, 73, 43, 31],8191,4) := node (add c99 (add c96 (add c97 (add c94 (add c95 empty)))))
  have c103 : Covers (45263885504937444948049920,28263416071734098093790985,[6277, 1523, 733, 31],6277,4) := node empty
  have c104 : Covers (4414024032671951623467714540994560,2755800138245779115273096232052805,[18541, 6143, 3967, 2063, 733],18541,5) := node empty
  have c105 : Covers (83792743151454009375151716881297958890373120,52311613534763579301265186258072758655190605,[524287, 63463, 8191, 2063, 733, 127, 73],524287,4) := node empty
  have c106 : Covers (17967028398175219282091647393044989295688646670176747520,11216740992981786217564265399732224132437051328910662085,[1048447, 524287, 131071, 99023, 7933, 733, 127, 73],1048447,5) := node empty
  have c107 : Covers (32685824238267292576756206717405336415764480,20405682312906215219777728399173187530749765,[131071, 99023, 8191, 7933, 733, 127, 73],131071,5) := node (add c106 empty)
  have c108 : Covers (7110951145570204241049591708471557833414546688785784525291520,4439335382713735645696454982320513195069051584381315834316065,[1048573, 262111, 149503, 131071, 7933, 2063, 733, 127],1048573,4) := node empty
  have c109 : Covers (6781544407519358901755709857836984164603114981666324480,4233692249098284664679001826597207056703778930395228405,[524287, 262111, 149503, 131071, 7933, 2063, 733, 127],524287,4) := node (add c108 empty)
  have c110 : Covers (7692120760048629342222537457427525791303476582564670765793280,4802162282833716310323478012906471659430520185924911636234155,[562943, 528127, 524287, 149503, 131071, 8191, 7933, 127],562943,5) := node empty
  have c111 : Covers (13664095824893114310166797154650419564474399909342085120,8530459181184802564955027441333264041706745062865888085,[528127, 524287, 149503, 131071, 8191, 7933, 733, 127],528127,4) := node (add c110 empty)
  have c112 : Covers (25872697196310580598201188262410664771559924695040,16152287577012352265563069945928278693773931389355,[524287, 149503, 131071, 8191, 7933, 2063, 733, 127],524287,4) := node (add c111 empty)
  have c113 : Covers (12934769454039304545890254703210800484853963816960,8075142525178546606494156495578198690228403394315,[262111, 149503, 131071, 7933, 2063, 733, 127],262111,4) := node (add c109 empty)
  have c114 : Covers (16877216308181421342411599458641489673730685665280,10536418182438508023754851753803835352478176882955,[262111, 195071, 131071, 7933, 2063, 733, 73],262111,5) := node empty
  have c115 : Covers (49348253624554787823107124829121903937454080,30808102388600808842414688798174051032686165,[149503, 131071, 8191, 7933, 2063, 733, 127],149503,4) := node (add c112 (add c113 empty))
  have c116 : Covers (86517882157262043462985971634276009236234240,54013247394223170147048263215976928156815605,[262111, 131071, 7933, 2063, 733, 127, 73],262111,4) := node empty
  have c117 : Covers (65371648476534585153512413434810672831528960,40811570695940712820570168307070602495404085,[198047, 131071, 8191, 7933, 733, 127, 73],198047,5) := node empty
  have c118 : Covers (62844557363590507031363787660973469167779840,39233897793810803771938857514385368522131005,[190391, 131071, 8191, 2063, 733, 127, 73],190391,5) := node empty
  have c119 : Covers (186777955601169408963161851564004474880,116605528334409234064808138717001399235,[74167, 8191, 7933, 2063, 733],74167,4) := node empty
  have c120 : Covers (159821974089534777403167184603305738240,99776674864651573091198496735705364915,[63463, 8191, 2063, 733, 127, 73],63463,4) := node (add c105 empty)
  have c121 : Covers (330079821439926609476048298568077803520,206070128282381014711508724227433904555,[131071, 8191, 7933, 2063, 733, 127, 73],131071,4) := node (add c115 (add c116 (add c117 (add c118 (add c114 empty)))))
  have c122 : Covers (249373048692835178960847524394266787840,155684188820610319748668495694495254715,[99023, 8191, 7933, 733, 127, 73],99023,5) := node (add c107 empty)
  have c123 : Covers (3928867038896445345362483053854720,2452936836702339231741829728904145,[12377, 8191, 3967, 733, 127, 73],12377,5) := node empty
  have c124 : Covers (317407257949300803470874378240,198185088204115636401537507385,[8191, 3967, 2063, 733, 127, 73],8191,4) := node (add c123 empty)
  have c125 : Covers (307410789132049874845937172480,191942657150927767497667811755,[7933, 2063, 733, 127, 73],7933,4) := node (add c119 (add c120 (add c121 (add c122 empty))))
  have c126 : Covers (263852782345203805506219540480,164743705005194352380438386555,[6143, 4397, 2063, 127, 73, 31],6143,6) := node empty
  have c127 : Covers (75230881081137391284270921007088271360,46969512032285914033210543084610081195,[16381, 9343, 6143, 2063, 733, 127, 31],16381,5) := node empty
  have c128 : Covers (42944788793164681885777920,26818118998078195080650885,[4397, 2063, 127, 73, 31],4397,5) := node (add c126 empty)
  have c129 : Covers (59993811356344657914101760,37467297021877269133599815,[6143, 2063, 733, 127, 73, 31],6143,5) := node (add c127 empty)
  have c130 : Covers (1558370499874079446681513392089667962142720,972904943607335629873564032211260762226415,[70351, 8191, 7933, 4127, 127, 73],70351,5) := node empty
  have c131 : Covers (506940715765207285915933427544585991618560,316493354266155895911300602080842923217935,[16381, 7933, 6143, 4127, 733, 127, 73],16381,5) := node empty
  have c132 : Covers (4909883611905451070668842479645743563577280133052079563185000267500325260292762322316820480,3065216182691582927387986609049405205287137046098588854190494184767578752278364131656617955,[259979263, 33554167, 1048573, 24571, 16381, 9343, 4127, 733, 127],259979263,5) := node empty
  have c133 : Covers (562841371695822377858129027423194363853626309537490998853908585167181578240,351379111040300135410356650038630730317754336762023541515317967482950281355,[4194271, 1048573, 126943, 24571, 16381, 9343, 4127, 733, 127],4194271,5) := node (add c132 empty)
  have c134 : Covers (3777463776854628862106875975434240,2358779033862395570029782592404485,[7933, 6143, 4127, 733, 127, 73],7933,5) := node (add c131 empty)
  have c135 : Covers (340809843862554915445533573120,212826525436649334428093012555,[4397, 4127, 3967, 127, 73],4397,5) := node (add c130 empty)
  have c136 : Covers (5389773657300422177465781344028451753910696587990908281121857108705280,3364811067852979540997216436272296107853193143394428564125432435960485,[1048573, 1048447, 131071, 126943, 24571, 5503, 4397, 127, 73],1048573,5) := node empty
  have c137 : Covers (5140098512170263784402227543338335447866051025479277839353118720,3208943075830657036751105012500127418742608424396230461899583945,[1048447, 524287, 131071, 126943, 24571, 5503, 4397, 127, 73],1048447,5) := node (add c136 empty)
  have c138 : Covers (3854760119110473429573529879360463932655253929527876199204782080,2406510659266941046083710563608353770540780285945258579125361385,[786271, 524287, 131071, 126943, 8191, 5503, 4397, 127, 73],786271,5) := node empty
  have c139 : Covers (11012736877690384316102691863866876147215530176020480,6875235714852416334797505111643691579361003007832105,[149503, 131071, 24571, 8191, 5503, 4397, 3967, 127],149503,5) := node empty
  have c140 : Covers (71341905191822826996207855538080649304069898240,44538935154586687732442510324222551577162281655,[126943, 24571, 8191, 5503, 4397, 127, 73],126943,5) := node (add c137 (add c138 empty))
  have c141 : Covers (39537478841497979619652878850635318249306193920,24683193457381092842181633046480552106102295335,[70351, 24571, 8191, 5503, 3967, 127, 73],70351,5) := node empty
  have c142 : Covers (842992640752885055570265497440768952893440,526293762265182584946158662393446258250195,[36857, 8191, 5503, 4397, 3967, 127, 73],36857,6) := node empty
  have c143 : Covers (561995093835256703713510331627179301928960,350857748395631801142579821843052012140585,[24571, 8191, 5503, 4397, 3967, 127, 73],24571,5) := node (add c140 (add c141 (add c139 empty)))
  have c144 : Covers (22871361461633432513165811965944135680,14279343469766464577859257736480078635,[8191, 6143, 5503, 4397, 3967, 127, 73],8191,5) := node (add c142 (add c143 empty))
  have c145 : Covers (30706291580783650308254335547513646793925591040,19170179853397280651928596320342657104579844555,[63463, 16381, 5503, 4397, 127, 73],63463,4) := node empty
  have c146 : Covers (547632965822628707079990548785661120348160,341899395506468041117085471624816528655085,[18541, 8191, 7933, 5503, 4397],18541,4) := node empty
  have c147 : Covers (2791914240922049867329811030999040,1743296724425157438390826240566485,[6143, 5503, 4397, 3967, 127, 73],6143,5) := node (add c144 empty)
  have c148 : Covers (40378347802938038482981420464833141119427543040,25208043712656774654731926904554210192968248705,[131071, 9343, 8191, 7933, 6143, 4397, 127, 43],131071,5) := node empty
  have c149 : Covers (734261642903673761243236527585186052253091654513910087680,458397991905721847171793496909697939673484370077412151535,[422111, 131071, 24571, 16381, 7933, 127, 73, 43],422111,6) := node empty
  have c150 : Covers (13271292365239388988143589769086541570894725120,8285322616704950698222821786073112982240734735,[24571, 16381, 7933, 4397, 127, 73, 43],24571,5) := node (add c149 empty)
  have c151 : Covers (19906938547859083482215384653629812356342087680,12428152524679271005836088989837480167125748245,[36857, 16381, 7933, 4397, 127, 73, 43],36857,6) := node empty
  have c152 : Covers (17836202143483053147666201714728713529107415040,11135330624372129213601898328985080379819127555,[33023, 16381, 7933, 6143, 4397, 127, 73],33023,6) := node empty
  have c153 : Covers (15021139240402194519482263551361412147938590720,9377825934700353512957044059311494280185914335,[24571, 18541, 8191, 7933, 4397, 43],24571,5) := node empty
  have c154 : Covers (810114294056854412656793417719847489372160,505788573146019821636214015388139489789435,[24571, 8191, 7933, 4397, 127, 73, 43],24571,5) := node empty
  have c155 : Covers (308062345908645923484660495489754799800320,192323578157309966771688069096552328073855,[9343, 8191, 7933, 6143, 4397, 127, 43],9343,5) := node (add c148 empty)
  have c156 : Covers (540098175371943227581946515102008040488960,337199243689917003712621455621387529292285,[16381, 7933, 6143, 4397, 127, 73, 43],16381,5) := node (add c150 (add c151 (add c152 empty)))
  have c157 : Covers (4155407242302585849049021069393920,2594828906008806937644786068777045,[8191, 6143, 4397, 3967, 127, 73, 43],8191,5) := node empty
  have c158 : Covers (507251860632639874151491829760,316790246124869605377217197995,[6143, 4397, 3967, 127, 73, 43],6143,5) := node (add c157 (add c154 (add c155 (add c156 (add c153 empty)))))
  have c159 : Covers (454413125150073220594044764160,283785890350831424123526980395,[5503, 4397, 3967, 127, 73],5503,4) := node (add c147 (add c146 (add c145 empty)))
  have c160 : Covers (255900989918765655853366984177648430092922264512954094699151360,159757967860578135709261698644630636134555003258222328165783545,[786271, 262111, 131071, 9343, 7933, 5503, 733, 127],786271,4) := node empty
  have c161 : Covers (170635375801923263420355893889812863890050807121413043325501440,106526917177053368414454670460054437117835248906857317346123865,[524287, 262111, 131071, 24571, 9343, 7933, 5503, 733, 127],524287,4) := node empty
  have c162 : Covers (372130089696891113768709918271835305255443682816972507498037347614720,232319428722092097308656252543713058250567711587151268931073383256135,[1015423, 562943, 524287, 131071, 24571, 9343, 8191, 5503, 127],1015423,5) := node empty
  have c163 : Covers (288151028423746109807480505541953399893845541740067801642955870044160,179891561980325515024747775403745837964800999344451539283337092153895,[786271, 562943, 524287, 131071, 9343, 8191, 7933, 5503, 127],786271,5) := node empty
  have c164 : Covers (384232643981751558411635313319627251398883046256626977047324330557440,239875015717972995635285710497692414672144481177217756990906346867015,[1048447, 562943, 524287, 131071, 24571, 9343, 7933, 5503, 127],1048447,5) := node empty
  have c165 : Covers (387079423703557855888064456011957563749933784924323532726751003288881070080,241652039694591978193920238689273179816684734284023608706765087943136376065,[1015423, 786271, 744727, 524287, 131071, 9343, 8191, 5503],1015423,4) := node empty
  have c166 : Covers (408755472255691221119337941195168988912714341807486229186178369845744107520,255184322884839228338737399386142567781771296418310294401666617265398841945,[1015423, 786431, 786271, 524287, 131071, 9343, 8191, 5503, 733, 127],1015423,5) := node empty
  have c167 : Covers (466186813633413461781979294993464827076597912049236308506648499691014062080,291038513451440996802235312976236560986025199391409796189117206753043035065,[1015423, 896927, 786271, 524287, 131071, 8191, 5503, 733, 127],1015423,5) := node empty
  have c168 : Covers (1198187710204103409235895158997717845140389202946172542901179467593470786975859138887680,748022717794611302396089895707494681189515812313033702334095551913514460335439812276385,[2096893, 1048573, 1015423, 786271, 131071, 9343, 5503, 733, 127],2096893,4) := node empty
  have c169 : Covers (2129342108936702693948665228747285544199215631761283040173895015195372993738950228049920,1329338322523710925734504448398928662175536564054096035966702707773657655667977036712665,[2795521, 1048447, 1015423, 786271, 524287, 131071, 9343, 733],2795521,4) := node empty
  have c170 : Covers (545006256822000079465215889423094593531494812325087312422012072223194480640,340245223039687555776457045928410338258073847037104183751198477508937287435,[1048573, 1015423, 786271, 131071, 9343, 8191, 5503, 733, 127],1048573,4) := node empty
  have c171 : Covers (562731154623597964313574101886369320007118871518314657260645516649462497280,351310816635324686156566337804544543422458178221796010274922657994562632715,[1048573, 1048447, 786271, 131071, 9343, 7933, 5503, 733, 127],1048573,4) := node empty
  have c172 : Covers (519759460774346950682751898695842728821709113829913112877118898831360,324484058849205115691951867851270572728912385725270614207306956701095,[1015423, 786271, 524287, 131071, 9343, 8191, 5503, 733, 127],1015423,4) := node (add c170 (add c168 (add c169 empty)))
  have c173 : Covers (459105569332036136413930825934254879810402267475691246717281155153920,286618003976117339081580103046943550605043611767125420823752472371655,[896927, 786271, 524287, 131071, 8191, 7933, 5503, 733, 127],896927,5) := node (add c167 empty)
  have c174 : Covers (511968623575639863486590947165918806368195413968483329601699840,319620580603130954349676285789497850288680340134785289201252665,[786431, 524287, 131071, 24571, 9343, 8191, 7933, 5503, 733, 127],786431,5) := node empty
  have c175 : Covers (583901715096094146063869533614645923815679901453557098201743360,364528265669365065074993358583673505197372930919651647871729305,[896927, 524287, 131071, 24571, 8191, 7933, 5503, 733, 127],896927,5) := node empty
  have c176 : Covers (484819245781248886432192361069972204626685376808065609089679360,302671278384025942822665143270236505875198261090366788785006305,[744727, 524287, 131071, 24571, 9343, 8191, 7933, 5503],744727,4) := node (add c165 empty)
  have c177 : Covers (495782115579290898076065183577543199575060329469235626676060160,309515376057384095376733521364049114735812068185801460447426905,[761567, 524287, 131071, 24571, 9343, 8191, 5503, 733, 127],761567,5) := node empty
  have c178 : Covers (511864463292523074777385504671785115204790426294742996893040640,319555553546852017033248082672216970394517738642192085670018265,[786271, 524287, 131071, 9343, 8191, 7933, 5503, 733, 127],786271,4) := node (add c172 (add c173 (add c166 (add c171 empty))))
  have c179 : Covers (507968868703955177053101955391185065693443887296854553589186560,317123541642019761398833286085912062352836442819206273601851705,[780287, 524287, 131071, 24571, 9343, 8191, 7933, 5503, 733],780287,5) := node empty
  have c180 : Covers (651001769479929432534015588335569771281172960877079429120,406419101743358227676269483005499338516259328707522070215,[524287, 131071, 24571, 9343, 8191, 7933, 5503, 733, 127],524287,4) := node (add c174 (add c175 (add c176 (add c177 (add c178 (add c179 (add c162 (add c163 (add c164 empty)))))))))
  have c181 : Covers (325461150745245482292854106692910888462163557284189306880,203184357378789419563053576495420327259373680649829801895,[262111, 131071, 24571, 9343, 7933, 5503, 733, 127],262111,4) := node (add c160 (add c161 empty))
  have c182 : Covers (699000435100764073311670057983358362816064131332371906560,436384629778558901446654545261593009405837976681852872135,[562943, 131071, 24571, 9343, 8191, 7933, 5503, 127],562943,5) := node empty
  have c183 : Covers (236407335080762337720902053631564712321787037596338094080,147588132454208699291633443398176999543092103851428386495,[190391, 131071, 24571, 9343, 8191, 5503, 733, 127],190391,5) := node empty
  have c184 : Covers (1241687334976061692302733589812411825716348573450240,775184396605977694805077148595138423261037044037945,[131071, 24571, 9343, 8191, 7933, 5503, 733, 127],131071,4) := node (add c180 (add c181 (add c182 (add c183 empty))))
  have c185 : Covers (61972764447411362259508147947192899946882541183654453334507520,38689388038981736935154230902307163428559103433767532603341515,[524287, 131071, 63463, 36857, 9343, 8191, 5503, 733, 127],524287,5) := node empty
  have c186 : Covers (9473322562988751924917095869540495496493137920,5914232718190733990013634965744813294024132295,[24571, 9343, 8191, 7933, 5503, 733, 127],24571,4) := node (add c184 empty)
  have c187 : Covers (675920954353609714554577903392781322158080,422016701847990282335809840865248026767215,[16381, 7933, 6143, 5503, 733, 127, 73],16381,4) := node empty
  have c188 : Covers (634814515898601606941748756480,396474124272266872501893618505,[6143, 5503, 3967, 733, 127, 73],6143,4) := node (add c187 (add c186 (add c185 empty)))
  have c189 : Covers (9678786738277043656653538795954489069393674240,6042682610782378481354032199265566941489287805,[16381, 12553, 7933, 6143, 733, 127],16381,4) := node empty
  have c190 : Covers (82560524191510396183511040,51569305896934658208890965,[4397, 3967, 127, 73, 43],4397,4) := node (add c158 (add c159 empty))
  have c191 : Covers (7209921233663180144640,4502694929382523194805,[1523, 733, 73, 43, 31],1523,4) := node (add c100 (add c101 (add c102 (add c103 (add c91 empty)))))
  have c192 : Covers (4882308866890027499520,3048114558235969411585,[1031, 733, 127, 73, 31],1031,4) := node (add c0 empty)
  have c193 : Covers (7039608133655388487680,4396262219298629015545,[1487, 733, 127, 73, 43],1487,4) := node (add c54 (add c60 empty))
  have c194 : Covers (9764617733780054999040,6099185580640935883705,[2063, 733, 127, 73, 31],2063,4) := node (add c128 (add c129 (add c124 (add c125 (add c104 empty)))))
  have c195 : Covers (18772288356414369300480,11728293358411339142345,[3967, 733, 127, 73, 43],3967,3) := node (add c190 (add c135 (add c134 (add c133 (add c189 (add c188 empty))))))
  have c196 : Covers (4730919444660879360,2956464168997060535,[733, 127, 73, 43, 31],733,3) := node (add c191 (add c192 (add c193 (add c194 (add c195 (add c52 (add c53 empty)))))))
  intro p prime high mod3 far T allowed balance st listed seen
  obtain rfl := List.mem_singleton.mp listed
  exact False.elim (c196 p prime high mod3 far T allowed balance seen)

end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := WindowCover.full
