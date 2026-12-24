import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2
import Mathlib.Algebra.Order.Chebyshev

-- Credit: @ordinarybob

/-!
Equal positive differences from distinct pieces of a common Sidon set are
impossible, even after separately translating the pieces. For other pairs of
blocks, encode a repeated difference between two upper marks by two binary
labels at each mark. A single colour class removes every pair on which their
alternating pairing is one. A bounded number of earlier neighbours per mark
suffices on the residual graph. This allows quadratically many repeated
differences without requiring them all to lie on a sparse list. A bound on the total
number of remaining collisions also suffices. The explicit example meets the parent
density bound through scale 16. For quadratic packets, each forbidden gap specifies
a unique slope and has an exact count of shifts. A large first moment at scale 48
shows the limitation of averaging uniformly over the full family.
-/
namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R3

open Finset
open scoped BigOperators Classical

/-- Separate translations cancel from a positive difference. In a Sidon
source the two ordered pairs must then coincide, which disjoint pieces exclude. -/
theorem disjoint_translates {S U V : Finset ℕ} (sidon : IsSidon (S : Set ℕ))
    (su : U ⊆ S) (sv : V ⊆ S) (apart : Disjoint U V) (t w : ℕ) :
    ∀ a∈U, ∀ b∈U, ∀ u∈V, ∀ v∈V, b<a → v<u → (t+a)-(t+b) ≠ (w+u)-(w+v) := by
  intro a ha b hb u hu v hv ba vu eq
  have sum : a+v=u+b := by omega
  rcases sidon a (su ha) u (sv hu) v (sv hv) b (su hb) sum with h|h
  · exact Finset.disjoint_left.mp apart ha (h.1.symm ▸ hu)
  · omega

/-- Split a single Sidon ruler into w+1 sets of q marks. The sets occupy
consecutive dyadic blocks, have exactly q marks each, and share no positive
difference with any other set in the packet. -/
theorem pack_window (s w q : ℕ) (a : (Fin (w+1) × Fin q) ↪ ℕ)
    (fits : ∀ z, a z < 2^s) (source : IsSidon (Set.range a)) :
    ∃ T : Fin (w+1) → Finset ℕ,
      (∀ h, (T h).card=q ∧ T h ⊆ Finset.Ico (2^(s+h.val)) (2^(s+h.val+1)) ∧
        IsSidon (T h : Set ℕ)) ∧
      ∀ h k, h≠k → ∀ x∈T h, ∀ y∈T h, ∀ z∈T k, ∀ t∈T k, y<x → t<z → x-y≠z-t := by
  classical
  let base (h : Fin (w+1)) := 2^(s+h.val)
  let mark (h : Fin (w+1)) (i : Fin q) := base h+a (h,i)
  let T (h : Fin (w+1)) := univ.image (mark h)
  have inject (h : Fin (w+1)) : Function.Injective (mark h) := by
    intro i j eq
    have pair := a.injective (Nat.add_left_cancel eq)
    exact congrArg Prod.snd pair
  refine ⟨T,?_,?_⟩
  · intro h
    refine ⟨by simp [T,card_image_of_injective _ (inject h)],?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have lo : 2^s ≤ base h := Nat.pow_le_pow_right (by decide) (by omega)
      have limit := fits (h,i)
      rw [mem_Ico,pow_succ]
      change base h ≤ base h+a (h,i) ∧ base h+a (h,i)<base h*2
      omega
    · intro x hx z hz y hy t ht eq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      obtain ⟨l,_,rfl⟩ := mem_image.mp hy
      obtain ⟨n,_,rfl⟩ := mem_image.mp ht
      simp only [mark] at eq ⊢
      have bare : a (h,i)+a (h,l)=a (h,j)+a (h,n) := by omega
      rcases source _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ bare with same|swapped
      · exact Or.inl ⟨congrArg _ same.1,congrArg _ same.2⟩
      · exact Or.inr ⟨congrArg _ swapped.1,congrArg _ swapped.2⟩
  · intro h k hk x hx y hy z hz t ht yx tz eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨l,_,rfl⟩ := mem_image.mp hz
    obtain ⟨n,_,rfl⟩ := mem_image.mp ht
    simp only [mark] at eq yx tz
    have bare : a (h,i)+a (k,n) = a (k,l)+a (h,j) := by omega
    rcases source _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ bare with same|swapped
    · exact hk (congrArg Prod.fst (a.injective same.1))
    · omega

private theorem biggest_colour {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (S : Finset ℕ) (colour : ℕ → C) :
    ∃ T ⊆ S, S.card ≤ T.card * Fintype.card C ∧ ∀ u∈T, ∀ v∈T, colour u=colour v := by
  let part (c : C) := S.filter (fun x => colour x=c)
  obtain ⟨c,_,largest⟩ := Finset.exists_max_image (univ : Finset C) (fun c => (part c).card) univ_nonempty
  refine ⟨part c,filter_subset _ _,?_,?_⟩
  · calc S.card = ∑ y : C, (part y).card := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
         _ ≤ ∑ _y : C, (part c).card := sum_le_sum (fun y hy => largest y hy)
         _ = (part c).card * Fintype.card C := by simp [Nat.mul_comm]
  · exact fun _ hu _ hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm

/-- Greedy colouring uses one additional colour beyond the number of earlier
neighbours. A relation is needed only in the orientation from larger to smaller. -/
theorem earlier_neighbour_colouring (S : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E] (m : ℕ)
    (deg : ∀ u∈S, (S.filter (fun v => v<u ∧ E u v)).card ≤ m) :
    ∃ c : ℕ → Fin (m+1), ∀ u∈S, ∀ v∈S, v<u → E u v → c u≠c v := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨fun _ => 0,by simp⟩
    let x := S.max' hs
    have hx : x∈S := S.max'_mem hs
    let T := S.erase x
    obtain ⟨c,proper⟩ := ih T (Finset.erase_ssubset hx) (fun u hu =>
      (card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))).trans (deg u (mem_of_mem_erase hu)))
    let seen := (S.filter (fun v => v<x ∧ E x v)).image c
    have count : seen.card ≤ m := (Finset.card_image_le).trans (deg x hx)
    have missing : ∃ z : Fin (m+1), z ∉ seen := by
      by_contra! all
      have full := Finset.eq_univ_of_forall all
      rw [full,Finset.card_univ,Fintype.card_fin] at count
      omega
    obtain ⟨z,hz⟩ := missing
    refine ⟨Function.update c x z,?_⟩
    intro u hu v hv vu e
    have vx : v≠x := by have bound := S.le_max' u hu; change u≤x at bound; omega
    rw [Function.update_of_ne vx]
    by_cases ux : u=x
    · subst u
      rw [Function.update_self]
      exact fun eq => hz (eq ▸ mem_image_of_mem c (mem_filter.mpr ⟨hv,vu,e⟩))
    · rw [Function.update_of_ne ux]
      exact proper u (mem_erase.mpr ⟨ux,hu⟩) v (mem_erase.mpr ⟨vx,hv⟩) vu e

private def bitPair {k : ℕ} (l r : ℕ → Finset (Fin k)) (u v : ℕ) :=
  (l u ∩ r v).card % 2

private def hit (B : ℕ → Finset ℕ) (j u v : ℕ) : Prop :=
  ∃ i, j/3 < i ∧ i<j ∧ ∃ a∈B i, ∃ b∈B i, b<a ∧ a-b=u-v

/-- A finite thinning theorem for an alternating binary part and a residual
part of bounded earlier degree. -/
def H1 : Prop := ∀ (S : Finset ℕ) (k m : ℕ) (l r : ℕ → Finset (Fin k))
    (E : ℕ → ℕ → Prop) [DecidableRel E],
    (∀ u∈S, (S.filter (fun v => v<u ∧ E u v)).card ≤ m) →
    ∃ T ⊆ S, S.card ≤ T.card*((m+1)*2^(k+1)) ∧
      ∀ u∈T, ∀ v∈T, v<u → ¬E u v ∧ bitPair l r u v=bitPair l r v u

theorem alternating_thinning : H1 := by
  intro S k m l r E inst deg
  obtain ⟨c,proper⟩ := earlier_neighbour_colouring S E m deg
  let colour (x : ℕ) : Fin (m+1) × Finset (Fin k) × Fin 2 :=
    (c x,l x,⟨bitPair l r x x,Nat.mod_lt _ (by decide)⟩)
  obtain ⟨T,sub,count,same⟩ := biggest_colour S colour
  refine ⟨T,sub,?_,?_⟩
  · simpa [Fintype.card_prod,Fintype.card_finset,pow_succ,Nat.mul_assoc] using count
  · intro u hu v hv vu
    have eq := same u hu v hv
    have ec : c u=c v := congrArg Prod.fst eq
    have el : l u=l v := congrArg (fun t => t.2.1) eq
    have ep : bitPair l r u u=bitPair l r v v := congrArg (fun t => t.2.2.val) eq
    refine ⟨fun e => proper u (sub hu) v (sub hv) vu e ec,?_⟩
    unfold bitPair at ep ⊢
    rw [el] at ep ⊢
    exact ep.symm

private def withBit {k : ℕ} (s : Finset (Fin k)) (b : Bool) : Finset (Fin (k+1)) :=
  if b then insert 0 (s.map (Fin.succEmb k)) else s.map (Fin.succEmb k)

private theorem withBit_inter {k : ℕ} (s t : Finset (Fin k)) (b c : Bool) :
    (withBit s b ∩ withBit t c).card = (s∩t).card+(if b && c then 1 else 0) := by
  have nz (u : Finset (Fin k)) : (0 : Fin (k+1)) ∉ u.map (Fin.succEmb k) := by
    intro mem
    obtain ⟨x,_,eq⟩ := Finset.mem_map.mp mem
    exact Fin.succ_ne_zero x eq
  cases b <;> cases c <;>
    simp [withBit,Finset.insert_inter_of_notMem (nz t),Finset.inter_insert_of_notMem (nz s),
      ←Finset.map_inter,nz]

private def pulse (G : ℕ → ℕ → ℕ) (a b u v : ℕ) : ℕ :=
  if G u a%2=1 ∧ G v b%2=1 then 1 else 0

private def pivot (G : ℕ → ℕ → ℕ) (a b u v : ℕ) : ℕ :=
  (G u v+pulse G a b u v+pulse G a b v u)%2

private def sweep (G : ℕ → ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [] => G
  | (a,b)::tail => sweep (pivot G a b) tail

/-- Each recorded pivot contributes one pair of bits at every mark. Together
these bits reconstruct the original conflict matrix from the residual matrix. -/
theorem pivot_labels (G : ℕ → ℕ → ℕ) (P : List (ℕ × ℕ)) :
    ∃ l r : ℕ → Finset (Fin P.length), ∀ u v,
      (bitPair l r u v+bitPair l r v u+sweep G P u v)%2=G u v%2 := by
  induction P generalizing G with
  | nil =>
    exact ⟨fun _ => ∅,fun _ => ∅,by simp [bitPair,sweep]⟩
  | cons ab tail ih =>
    obtain ⟨a,b⟩ := ab
    obtain ⟨l,r,cert⟩ := ih (pivot G a b)
    let L (u : ℕ) := withBit (l u) (decide (G u a%2=1))
    let R (u : ℕ) := withBit (r u) (decide (G u b%2=1))
    refine ⟨L,R,fun u v => ?_⟩
    have extra (x y : ℕ) : bitPair L R x y =
        ((l x ∩ r y).card+pulse G a b x y)%2 := by
      unfold bitPair L R
      rw [withBit_inter]
      by_cases first : G x a%2=1 <;> by_cases second : G y b%2=1 <;>
        simp [first,second,pulse]
    have prev := cert u v
    simp only [bitPair,pivot,Nat.mod_mod] at prev
    rw [extra,extra]
    simp only [sweep]
    omega

/-- Pivoting on an edge of a symmetric binary matrix with zero diagonal
clears its two rows. Already isolated rows remain isolated. -/
theorem pivot_clears (G : ℕ → ℕ → ℕ) (a b : ℕ)
    (symm : ∀ x y, G x y=G y x) (diag : ∀ x, G x x%2=0) (edge : G a b%2=1) :
    (∀ v, pivot G a b a v=0 ∧ pivot G a b b v=0) ∧
      ∀ x, (∀ v, G x v%2=0) → ∀ v, pivot G a b x v=0 := by
  have back : G b a%2=1 := by rw [symm b a]; exact edge
  constructor
  · intro v
    have sa := symm v a
    have sb := symm v b
    by_cases va : G v a%2=1 <;> by_cases vb : G v b%2=1 <;>
      simp [pivot,pulse,diag,edge,back,va,vb] <;> omega
  · intro x row v
    simp [pivot,pulse,row]

/-- This check needs only a list of pivots and the number of residual
neighbours at each mark. It constructs the labels used by the thinning lemma. -/
theorem thinning_from_pivots (S : Finset ℕ) (G : ℕ → ℕ → ℕ) (P : List (ℕ × ℕ)) (m : ℕ)
    (deg : ∀ u∈S, (S.filter (fun v => v<u ∧ sweep G P u v%2=1)).card ≤ m) :
    ∃ T ⊆ S, S.card ≤ T.card*((m+1)*2^(P.length+1)) ∧
      ∀ u∈T, ∀ v∈T, v<u → G u v%2=0 := by
  classical
  obtain ⟨l,r,cert⟩ := pivot_labels G P
  let E (u v : ℕ) := sweep G P u v%2=1
  obtain ⟨T,sub,count,clear⟩ := alternating_thinning S P.length m l r E deg
  refine ⟨T,sub,count,fun u hu v hv vu => ?_⟩
  obtain ⟨res,eq⟩ := clear u hu v hv vu
  have h := cert u v
  change sweep G P u v%2≠1 at res
  omega

/-- In a q-separated block, at most floor(D/q)+1 earlier marks lie within
distance D of any given mark, independently of which lengths are forbidden. -/
theorem nearby_marks (S : Finset ℕ) (u D q : ℕ) (hq : 0<q)
    (spaced : ∀ x∈S, ∀ y∈S, x<y → q≤y-x) :
    (S.filter (fun v => v<u ∧ u-v≤D)).card ≤ D/q+1 := by
  let bin (v : ℕ) := (u-1-v)/q
  have enter {v : ℕ} (hv : v∈S.filter (fun v => v<u ∧ u-v≤D)) : bin v∈Finset.range (D/q+1) := by
    obtain ⟨_,lo,len⟩ := mem_filter.mp hv
    apply Finset.mem_range.mpr
    have bound : (u-1-v)/q ≤ D/q := Nat.div_le_div_right (by omega)
    dsimp [bin]
    omega
  have strict {x y : ℕ} (hx : x∈S.filter (fun v => v<u ∧ u-v≤D))
      (hy : y∈S.filter (fun v => v<u ∧ u-v≤D)) (xy : x<y) : bin y < bin x := by
    obtain ⟨xs,_,_⟩ := mem_filter.mp hx
    obtain ⟨ys,below,_⟩ := mem_filter.mp hy
    have gap := spaced x xs y ys xy
    have sep : u-1-y+q≤u-1-x := by omega
    have div : (u-1-y+q)/q ≤ (u-1-x)/q := Nat.div_le_div_right sep
    rw [Nat.add_div_right _ hq] at div
    exact div
  rw [← Finset.card_range (D/q+1)]
  apply Finset.card_le_card_of_injOn bin (fun _ hx => enter hx)
  intro x hx y hy eq
  rcases lt_trichotomy x y with lt|same|gt
  · exact False.elim ((strict hx hy lt).ne eq.symm)
  · exact same
  · exact False.elim ((strict hy hx gt).ne eq)

/-- Consecutive marks of the finite quadratic Sidon construction are separated
by at least p. This spacing estimate does not require p to be prime. -/
theorem quadratic_spacing {p x y : ℕ} (hp : 0<p) (xy : x<y) :
    p ≤ (2*p*y+(y*y)%p)-(2*p*x+(x*x)%p) := by
  have far := Nat.mul_le_mul_left (2*p) (show x+1≤y by omega)
  rw [Nat.mul_add,Nat.mul_one] at far
  have rem := Nat.mod_lt (x*x) hp
  omega

private def parabola (p x : ℕ) := 2*p*x+x^2%p

private def gapStep (p d : ℕ) := (d+p)/(2*p)

private noncomputable def gapEnd (p d : ℕ) [Fact p.Prime] : ℕ :=
  let h : ZMod p := gapStep p d
  (((d : ZMod p)+h^2)/(2*h)).val

/-- An integer gap in the quadratic ruler determines its index distance by
rounding, then its upper endpoint by one division modulo p. -/
theorem parabola_gap_decode {p x y : ℕ} [Fact p.Prime] (odd : 2<p) (xy : y<x) (xp : x<p) :
    gapStep p (parabola p x-parabola p y)=x-y ∧
    gapEnd p (parabola p x-parabola p y)=x := by
  let d := parabola p x-parabola p y
  let h := x-y
  have hp : 0<p := by omega
  have hp2 : 0<2*p := by omega
  have delta : x=y+h := by dsimp [h]; omega
  have lr := Nat.mod_lt (x^2) hp
  have rr := Nat.mod_lt (y^2) hp
  have scale : 2*p*x=2*p*y+2*p*h := by rw [delta,Nat.mul_add]
  have positive := quadratic_spacing hp xy
  simp only [←pow_two] at positive
  have sum : d+parabola p y=parabola p x := by
    dsimp [d,parabola]; omega
  have round : gapStep p d=h := by
    change (d+p)/(2*p)=h
    have value : d+(2*p*y+y^2%p)=2*p*x+x^2%p := sum
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hp2).mpr
      rw [Nat.succ_mul,Nat.mul_comm h (2*p)]
      omega
    · apply (Nat.le_div_iff_mul_le hp2).mpr
      rw [Nat.mul_comm h (2*p)]
      omega
  have castMark (z : ℕ) : ((parabola p z : ℕ) : ZMod p)=(z:ZMod p)^2 := by
    simp [parabola,ZMod.natCast_mod]
  have fieldEq : (d:ZMod p)+(y:ZMod p)^2=(x:ZMod p)^2 := by
    have eq := congrArg (fun t : ℕ => (t:ZMod p)) sum
    simpa only [Nat.cast_add,castMark] using eq
  have cx : (x:ZMod p)=(y:ZMod p)+(h:ZMod p) := by
    rw [←Nat.cast_add,←delta]
  have nonzero (t : ℕ) (lo : 0<t) (hi : t<p) : (t:ZMod p)≠0 := by
    intro zero
    have val := congrArg ZMod.val zero
    rw [ZMod.val_natCast_of_lt hi,ZMod.val_zero] at val
    omega
  have hne := nonzero h (by dsimp [h]; omega) (by dsimp [h]; omega)
  have two : (2:ZMod p)≠0 := by simpa using nonzero 2 (by decide) odd
  have endEq : ((d:ZMod p)+(h:ZMod p)^2)/(2*(h:ZMod p))=(x:ZMod p) := by
    apply (div_eq_iff (mul_ne_zero two hne)).mpr
    rw [eq_sub_of_add_eq fieldEq,cx]
    ring
  refine ⟨round,?_⟩
  change gapEnd p d=x
  simp only [gapEnd,round,endEq,ZMod.val_natCast_of_lt xp]

/-- An exact membership test for a gap from an arbitrary selection I of the
quadratic ruler's indices. There is only one candidate ordered pair to test. -/
theorem parabola_gap_iff {p d : ℕ} [Fact p.Prime] (odd : 2<p) (I : Finset ℕ)
    (inside : ∀ x∈I, x<p) :
    (∃ x∈I, ∃ y∈I, y<x ∧ parabola p x-parabola p y=d) ↔
    let x := gapEnd p d
    let h := gapStep p d
    x∈I ∧ x-h∈I ∧ x-h<x ∧ parabola p x-parabola p (x-h)=d := by
  constructor
  · rintro ⟨x,hx,y,hy,lt,rfl⟩
    obtain ⟨step,top⟩ := parabola_gap_decode odd lt (inside x hx)
    dsimp only
    rw [step,top,show x-(x-y)=y by omega]
    exact ⟨hx,hy,lt,rfl⟩
  · rintro ⟨hx,hy,lt,eq⟩
    exact ⟨_,hx,_,hy,lt,eq⟩

/-- For a fixed upper mark, a set of r allowed difference residues modulo p
can reach at most 2r earlier indices of the quadratic ruler. The only possible
ambiguity in the lower index is reflection about p/2. -/
theorem neighbours_per_residue {p x : ℕ} [Fact p.Prime] (odd : 2<p) (I : Finset ℕ)
    (inside : ∀ y∈I, y<p) (F : Finset (ZMod p)) :
    (I.filter (fun y => y<x ∧ ((parabola p x-parabola p y : ℕ) : ZMod p)∈F)).card ≤ 2*F.card := by
  classical
  let gap (y : ℕ) : ZMod p := ((parabola p x-parabola p y : ℕ) : ZMod p)
  let tag (y : ℕ) := (gap y,decide (2*y<p))
  have castMark (z : ℕ) : ((parabola p z : ℕ) : ZMod p)=(z:ZMod p)^2 := by
    simp [parabola,ZMod.natCast_mod]
  have eqGap {y : ℕ} (below : y<x) : gap y = (x:ZMod p)^2-(y:ZMod p)^2 := by
    have bound := quadratic_spacing (by omega : 0<p) below
    simp only [←pow_two] at bound
    have order : parabola p y≤parabola p x := by dsimp [parabola]; omega
    simp only [gap,Nat.cast_sub order,castMark]
  have size : (F ×ˢ (univ : Finset Bool)).card=2*F.card := by simp [Nat.mul_comm]
  rw [←size]
  apply card_le_card_of_injOn tag
  · intro y hy
    exact mem_product.mpr ⟨(mem_filter.mp hy).2.2,mem_univ _⟩
  · intro y hy z hz same
    obtain ⟨iy,ly,_⟩ := mem_filter.mp hy
    obtain ⟨iz,lz,_⟩ := mem_filter.mp hz
    have gaps : gap y=gap z := congrArg Prod.fst same
    have sides : decide (2*y<p)=decide (2*z<p) := congrArg Prod.snd same
    rw [eqGap ly,eqGap lz] at gaps
    have factor : ((y:ZMod p)-(z:ZMod p))*((y:ZMod p)+(z:ZMod p))=0 := by
      linear_combination -gaps
    have yp := inside y iy
    have zp := inside z iz
    rcases mul_eq_zero.mp factor with plus|minus
    · have val := congrArg ZMod.val (sub_eq_zero.mp plus)
      simpa only [ZMod.val_natCast_of_lt yp,ZMod.val_natCast_of_lt zp] using val
    · have zero : ((y+z:ℕ):ZMod p)=0 := by simpa only [Nat.cast_add] using minus
      have rem : (y+z)%p=0 := by simpa only [ZMod.val_natCast,ZMod.val_zero] using congrArg ZMod.val zero
      obtain ⟨k,eq⟩ := Nat.dvd_of_mod_eq_zero rem
      have small : k<2 := by
        by_contra! large
        have b := Nat.mul_le_mul_left p large
        omega
      have sign : (2*y<p) ↔ (2*z<p) := by simpa using sides
      interval_cases k <;> simp at eq <;> omega

/-- Short lengths cost at most floor(D/q)+1 earlier neighbours, even if all
occur in other packets. Only long residual neighbours after the pivots need
a separate estimate. -/
theorem long_residual_thinning (S : Finset ℕ) (G : ℕ → ℕ → ℕ) (P : List (ℕ × ℕ))
    (D q m : ℕ) (hq : 0<q) (spaced : ∀ x∈S, ∀ y∈S, x<y → q≤y-x)
    (long : ∀ u∈S, (S.filter (fun v => v<u ∧ D<u-v ∧ sweep G P u v%2=1)).card ≤ m) :
    ∃ T ⊆ S, S.card ≤ T.card*((D/q+1+m+1)*2^(P.length+1)) ∧
      ∀ u∈T, ∀ v∈T, v<u → G u v%2=0 := by
  apply thinning_from_pivots
  intro u hu
  let near := S.filter (fun v => v<u ∧ u-v≤D)
  let far := S.filter (fun v => v<u ∧ D<u-v ∧ sweep G P u v%2=1)
  have sub : S.filter (fun v => v<u ∧ sweep G P u v%2=1) ⊆ near∪far := by
    intro v hv
    obtain ⟨mem,lo,hit⟩ := mem_filter.mp hv
    apply mem_union.mpr
    rcases le_or_gt (u-v) D with short|large
    · exact Or.inl (mem_filter.mpr ⟨mem,lo,short⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem,lo,large,hit⟩)
  exact (card_le_card sub).trans ((card_union_le near far).trans
    (Nat.add_le_add (nearby_marks S u D q hq spaced) (long u hu)))

/-- In each block, after the alternating part covers the bulk of the shared
differences, a mark may still have m earlier conflicting neighbours. Only
the product of the two colour costs must grow polynomially in the scale. -/
def H2 : Prop := ∃ d h J : ℕ, ∀ N : ℕ, ∃ B : ℕ → Finset ℕ,
    (∀ j, B j ⊆ Finset.Ico (2^j) (2^(j+1))) ∧
    (∀ j, IsSidon (B j : Set ℕ)) ∧
    ∀ j, J≤j → j≤N →
      2^j ≤ (B j).card^2*(j+1)^(2*(d+1)) ∧
      ∃ k m : ℕ, ∃ l r : ℕ → Finset (Fin k), (m+1)*2^(k+1) ≤ (j+1)^h ∧
        ∀ u∈B j, ((B j).filter (fun v => v<u ∧ hit B j u v ∧ bitPair l r u v=bitPair l r v u)).card ≤ m

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_ii_R2.H1 := by
  classical
  intro thin
  rintro ⟨d,h,J,family⟩
  refine ⟨d+h,J,fun N => ?_⟩
  obtain ⟨B,location,sidon,data⟩ := family N
  have select (j : ℕ) : ∃ T ⊆ B j,
      (J≤j → j≤N → 2^j ≤ T.card^2*(j+1)^(2*(d+h+1))) ∧
      ∀ u∈T, ∀ v∈T, v<u → ¬hit B j u v := by
    by_cases active : J≤j ∧ j≤N
    swap
    · refine ⟨∅,empty_subset _,fun lo hi => (active ⟨lo,hi⟩).elim,by simp⟩
    obtain ⟨size,k,m,l,r,cost,deg⟩ := data j active.1 active.2
    let E (u v : ℕ) := hit B j u v ∧ bitPair l r u v=bitPair l r v u
    obtain ⟨T,sub,count,indep⟩ := thin (B j) k m l r E deg
    refine ⟨T,sub,fun _ _ => ?_,?_⟩
    · have shrink := count.trans (Nat.mul_le_mul_left T.card cost)
      calc 2^j ≤ (B j).card^2*(j+1)^(2*(d+1)) := size
           _ ≤ (T.card*(j+1)^h)^2*(j+1)^(2*(d+1)) :=
             Nat.mul_le_mul_right _ (Nat.pow_le_pow_left shrink 2)
           _ = T.card^2*(j+1)^(2*(d+h+1)) := by
             rw [mul_pow,←pow_mul,Nat.mul_assoc,←pow_add]
             congr 2; ring
    · intro u hu v hv vu collision
      obtain ⟨missing,equal⟩ := indep u hu v hv vu
      exact missing ⟨collision,equal⟩
  choose T sub count avoid using select
  refine ⟨T,fun j => (sub j).trans (location j),?_,count,?_⟩
  · intro j a ha b hb u hu v hv eq
    exact sidon j a (sub j ha) u (sub j hu) b (sub j hb) v (sub j hv) eq
  · intro i j near lt a ha b hb u hu v hv ba vu eq
    exact avoid j u hu v hv vu ⟨i,near,lt,a,sub i ha,b,sub i hb,ba,eq⟩

/-- A directly checkable form of the reduction. A binary matrix can include
extra edges. It only has to contain the actual cross-block collisions, and a
short pivot list must leave few earlier neighbours per mark. -/
theorem of_pivot_blocks (d h J : ℕ)
    (families : ∀ N : ℕ, ∃ B : ℕ → Finset ℕ,
      (∀ j, B j ⊆ Ico (2^j) (2^(j+1))) ∧ (∀ j, IsSidon (B j : Set ℕ)) ∧
      ∀ j, J≤j → j≤N → 2^j ≤ (B j).card^2*(j+1)^(2*(d+1)) ∧
        ∃ (G : ℕ → ℕ → ℕ) (P : List (ℕ × ℕ)) (m : ℕ),
          (m+1)*2^(P.length+1) ≤ (j+1)^h ∧
          (∀ u∈B j, ∀ v∈B j, v<u → hit B j u v → G u v%2=1) ∧
          ∀ u∈B j, ((B j).filter (fun v => v<u ∧ sweep G P u v%2=1)).card ≤ m) :
    OMA.R_Erdos1191_erdos_1191_parts_ii_R2.H1 := by
  classical
  apply main alternating_thinning
  refine ⟨d,h,J,fun N => ?_⟩
  obtain ⟨B,loc,sidon,data⟩ := families N
  refine ⟨B,loc,sidon,fun j hj hn => ?_⟩
  obtain ⟨size,G,P,m,cost,cover,degree⟩ := data j hj hn
  obtain ⟨l,r,cert⟩ := pivot_labels G P
  refine ⟨size,P.length,m,l,r,cost,fun u hu => (card_le_card ?_).trans (degree u hu)⟩
  intro v hv
  obtain ⟨mem,lo,collision,eq⟩ := mem_filter.mp hv
  have value := cover u hu v mem lo collision
  have identity := cert u v
  exact mem_filter.mpr ⟨mem,lo,by omega⟩

/-- If every packet has internally disjoint differences, only collisions
between different packets need binary labels or a residual-degree estimate. -/
theorem of_interpacket_bounds (d h J : ℕ)
    (families : ∀ N : ℕ, ∃ (B : ℕ → Finset ℕ) (packet : ℕ → ℕ),
      (∀ j, B j ⊆ Ico (2^j) (2^(j+1))) ∧ (∀ j, IsSidon (B j : Set ℕ)) ∧
      (∀ i j, i<j → packet i=packet j → ∀ a∈B i, ∀ b∈B i, ∀ u∈B j, ∀ v∈B j,
        b<a → v<u → a-b≠u-v) ∧
      ∀ j, J≤j → j≤N → 2^j ≤ (B j).card^2*(j+1)^(2*(d+1)) ∧
        ∃ k m : ℕ, ∃ l r : ℕ → Finset (Fin k), (m+1)*2^(k+1) ≤ (j+1)^h ∧
          ∀ u∈B j, ((B j).filter (fun v => v<u ∧
            (∃ i, j/3 < i ∧ i<j ∧ packet i≠packet j ∧
              ∃ a∈B i, ∃ b∈B i, b<a ∧ a-b=u-v) ∧ bitPair l r u v=bitPair l r v u)).card ≤ m) :
    OMA.R_Erdos1191_erdos_1191_parts_ii_R2.H1 := by
  classical
  apply main alternating_thinning
  refine ⟨d,h,J,fun N => ?_⟩
  obtain ⟨B,packet,loc,sidon,within,data⟩ := families N
  refine ⟨B,loc,sidon,fun j hj hn => ?_⟩
  obtain ⟨size,k,m,l,r,cost,degree⟩ := data j hj hn
  refine ⟨size,k,m,l,r,cost,fun u hu => (Finset.card_le_card ?_).trans (degree u hu)⟩
  intro v hv
  obtain ⟨hv,lt,⟨i,near,ij,a,ha,b,hb,ba,eq⟩,par⟩ := mem_filter.mp hv
  have diff : packet i≠packet j := fun same => within i j ij same a ha b hb u hu v hv ba lt eq
  exact mem_filter.mpr ⟨hv,lt,⟨i,near,ij,diff,a,ha,b,hb,ba,eq⟩,par⟩

/-- An average bound suffices even when individual marks have many repeated
gaps. Removing the marks with more than m earlier conflicts costs at most half
the block, after which the alternating thinning theorem applies. -/
theorem average_alternating_thinning (S : Finset ℕ) (k m : ℕ) (l r : ℕ → Finset (Fin k))
    (E : ℕ → ℕ → Prop) [DecidableRel E]
    (average : 2*(∑ u∈S, (S.filter (fun v => v<u ∧ E u v)).card) ≤ S.card*(m+1)) :
    ∃ T ⊆ S, S.card ≤ T.card*(2*((m+1)*2^(k+1))) ∧
      ∀ u∈T, ∀ v∈T, v<u → ¬E u v ∧ bitPair l r u v=bitPair l r v u := by
  classical
  let degree (u : ℕ) := (S.filter (fun v => v<u ∧ E u v)).card
  let L := S.filter (fun u => degree u ≤ m)
  let H := S \ L
  have high (u : ℕ) (hu : u∈H) : m+1≤degree u := by
    have props := mem_sdiff.mp hu
    have no : ¬degree u ≤ m := fun le => props.2 (mem_filter.mpr ⟨props.1,le⟩)
    omega
  have total : H.card*(m+1) ≤ ∑ u∈S, degree u := by
    calc H.card*(m+1) = ∑ _u∈H, (m+1) := by simp
         _ ≤ ∑ u∈H, degree u := sum_le_sum high
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have cap : 2*H.card≤S.card := by
    refine Nat.le_of_mul_le_mul_right (c:=m+1) ?_ (by omega)
    · rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left 2 total).trans average
  have split : H.card=S.card-L.card := card_sdiff_of_subset (filter_subset _ _)
  have less := card_le_card (show L⊆S from filter_subset _ _)
  have half : S.card≤2*L.card := by omega
  obtain ⟨T,sub,keep,clean⟩ := alternating_thinning L k m l r E (fun u hu =>
    (card_le_card (filter_subset_filter _ (show L⊆S from filter_subset _ _))).trans
      ((mem_filter.mp hu).2))
  refine ⟨T,sub.trans (filter_subset _ _),?_,clean⟩
  calc S.card ≤ 2*L.card := half
       _ ≤ 2*(T.card*((m+1)*2^(k+1))) := Nat.mul_le_mul_left 2 keep
       _ = _ := by ring

/-- At every active scale it is enough to bound the total number of residual
conflicts after the binary labels have been chosen. -/
theorem of_average_collisions (d h J : ℕ)
    (families : ∀ N : ℕ, ∃ B : ℕ → Finset ℕ,
      (∀ j, B j ⊆ Ico (2^j) (2^(j+1))) ∧ (∀ j, IsSidon (B j : Set ℕ)) ∧
      ∀ j, J≤j → j≤N → 2^j ≤ (B j).card^2*(j+1)^(2*(d+1)) ∧
        ∃ k m : ℕ, ∃ l r : ℕ → Finset (Fin k), 2*((m+1)*2^(k+1)) ≤ (j+1)^h ∧
          2*(∑ u∈B j, ((B j).filter (fun v => v<u ∧ hit B j u v ∧
            bitPair l r u v=bitPair l r v u)).card) ≤ (B j).card*(m+1)) :
    OMA.R_Erdos1191_erdos_1191_parts_ii_R2.H1 := by
  classical
  refine ⟨d+h,J,fun N => ?_⟩
  obtain ⟨B,loc,sid,data⟩ := families N
  have select (j : ℕ) : ∃ T ⊆ B j,
      (J≤j → j≤N → 2^j ≤ T.card^2*(j+1)^(2*(d+h+1))) ∧
      ∀ u∈T, ∀ v∈T, v<u → ¬hit B j u v := by
    by_cases active : J≤j ∧ j≤N
    swap
    · exact ⟨∅,empty_subset _,fun lo hi => (active ⟨lo,hi⟩).elim,by simp⟩
    obtain ⟨size,k,m,l,r,cost,avg⟩ := data j active.1 active.2
    let E (u v : ℕ) := hit B j u v ∧ bitPair l r u v=bitPair l r v u
    obtain ⟨T,sub,count,clean⟩ := average_alternating_thinning (B j) k m l r E avg
    refine ⟨T,sub,fun _ _ => ?_,?_⟩
    · have shrink := count.trans (Nat.mul_le_mul_left T.card cost)
      calc 2^j ≤ (B j).card^2*(j+1)^(2*(d+1)) := size
           _ ≤ (T.card*(j+1)^h)^2*(j+1)^(2*(d+1)) :=
             Nat.mul_le_mul_right _ (Nat.pow_le_pow_left shrink 2)
           _ = T.card^2*(j+1)^(2*(d+h+1)) := by
             rw [mul_pow,←pow_mul,Nat.mul_assoc,←pow_add]
             congr 2; ring
    · intro u hu v hv lt collision
      obtain ⟨no,eq⟩ := clean u hu v hv lt
      exact no ⟨collision,eq⟩
  choose T sub count avoid using select
  refine ⟨T,fun j => (sub j).trans (loc j),?_,count,?_⟩
  · intro j a ha b hb u hu v hv eq
    exact sid j a (sub j ha) u (sub j hu) b (sub j hb) v (sub j hv) eq
  · intro i j near lt a ha b hb u hu v hv ba vu eq
    exact avoid j u hu v hv vu ⟨i,near,lt,a,sub i ha,b,sub i hb,ba,eq⟩

namespace ExplicitBlocks
open Finset

private def block (j : Fin 17) : Finset ℕ :=
  match j.val with
  | 0 => {1}
  | 1 => {2}
  | 2 => {4}
  | 3 => {8}
  | 4 => {16}
  | 5 => {32}
  | 6 => {88, 105}
  | 7 => {128, 202}
  | 8 => {349, 369}
  | 9 => {678, 732, 825}
  | 10 => {1147, 1409, 1535}
  | 11 => {2243, 2675, 3685, 3738}
  | 12 => {4183, 4272, 4970, 7314, 7389}
  | 13 => {8827, 9678, 11039, 11369, 12270, 14352, 15394}
  | 14 => {16384, 16927, 19432, 22125, 23761, 24461, 29456, 31361, 31530}
  | 15 => {36834, 37701, 40213, 40399, 43004, 46245, 47806, 50622, 50890, 51160, 51855, 54471}
  | 16 => {70024, 72594, 75081, 76814, 84065, 85575, 92700, 100082, 105510, 107590, 108004, 110168, 111966, 112404, 123216, 125672}
  | _ => ∅

private def edges : Finset (Fin 17 × ℕ × ℕ) := univ.biUnion (fun j =>
  (((block j) ×ˢ (block j)).filter (fun e => e.2<e.1)).image (fun e => (j,e)))

private theorem edge_mem (j : Fin 17) {x y : ℕ} (hx : x∈block j) (hy : y∈block j)
    (lt : y<x) : (j,x,y)∈edges :=
  mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr
    ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,lt⟩,rfl⟩⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
private theorem certificate :
    (∀ j : Fin 17, ∀ x∈block j, 2^j.val≤x ∧ x<2^(j.val+1)) ∧
    (∀ j : Fin 17, 2^j.val≤(block j).card^2*(j.val+1)^2) ∧
    (edges.image (fun z => z.2.1-z.2.2)).card=edges.card := by decide +kernel

/-- A single finite witness with logarithmic loss exponent one. Across all
seventeen blocks the 268 positive differences are distinct, including scales
that the parent problem permits to collide. -/
theorem horizon_16 : ∃ B : ℕ → Finset ℕ,
    (∀ j, B j ⊆ Ico (2^j) (2^(j+1))) ∧
    (∀ j, IsSidon (B j : Set ℕ)) ∧
    (∀ j≤16, 2^j ≤ (B j).card^2*(j+1)^2) ∧
    ∀ i j, i≠j → ∀ a∈B i, ∀ b∈B i, ∀ u∈B j, ∀ v∈B j, b<a → v<u → a-b≠u-v := by
  let B (j : ℕ) := if h : j<17 then block ⟨j,h⟩ else ∅
  obtain ⟨loc,count,distinct⟩ := certificate
  have as_block {j x : ℕ} (hx : x∈B j) : ∃ h : j<17, x∈block ⟨j,h⟩ := by
    by_cases h : j<17
    · exact ⟨h,by simpa [B,h] using hx⟩
    · simp [B,h] at hx
  have unique {i j a b u v : ℕ} (ha : a∈B i) (hb : b∈B i) (hu : u∈B j) (hv : v∈B j)
      (ba : b<a) (vu : v<u) (same : a-b=u-v) : i=j ∧ a=u ∧ b=v := by
    obtain ⟨hi,hai⟩ := as_block ha
    obtain ⟨_,hbi⟩ := as_block hb
    obtain ⟨hj,huj⟩ := as_block hu
    obtain ⟨_,hvj⟩ := as_block hv
    have eq := (card_image_iff.mp distinct) (edge_mem ⟨i,hi⟩ hai hbi ba)
      (edge_mem ⟨j,hj⟩ huj hvj vu) same
    exact ⟨congrArg (fun z : Fin 17 × ℕ × ℕ => z.1.val) eq,
      congrArg (fun z : Fin 17 × ℕ × ℕ => z.2.1) eq,congrArg (fun z : Fin 17 × ℕ × ℕ => z.2.2) eq⟩
  refine ⟨B,?_,?_,?_,?_⟩
  · intro j x hx
    obtain ⟨h,inside⟩ := as_block hx
    exact mem_Ico.mpr (loc ⟨j,h⟩ x inside)
  · intro j a ha u hu b hb v hv eq
    rcases lt_trichotomy a u with lt|eqx|gt
    · have back : v<b := by omega
      have hit := unique hu ha hb hv lt back (by omega)
      exact Or.inr ⟨hit.2.2,hit.2.1.symm⟩
    · exact Or.inl ⟨eqx,by omega⟩
    · have back : b<v := by omega
      have hit := unique ha hu hv hb gt back (by omega)
      exact Or.inr ⟨hit.2.1,hit.2.2.symm⟩
  · intro j le
    have h : j<17 := by omega
    simpa [B,h] using count ⟨j,h⟩
  · intro i j ne a ha b hb u hu v hv ba vu eq
    exact ne (unique ha hb hu hv ba vu eq).1

end ExplicitBlocks

namespace ResidueSupport
open Finset
open scoped BigOperators

theorem raw_residue_support (S : Finset ℕ) (q D : ℕ) (hq : 0<q)
    (sid : IsSidon (S : Set ℕ)) (bound : ∀ v∈S, v≤D) :
    S.card^2 ≤ (S.image (fun v => v%q)).card*(S.card+2*(D/q)) := by
  classical
  let R := S.image (fun x => x%q)
  let T (r : ℕ) := S.filter (fun x => x%q=r)
  let pairs := (S ×ˢ S).filter (fun p => p.1%q=p.2%q)
  let onDiag := pairs.filter (fun p => p.1=p.2)
  let off := pairs.filter (fun p => p.1≠p.2)
  have total : S.card=∑ r∈R,(T r).card := card_eq_sum_card_image (fun x => x%q) S
  have squares : pairs.card=∑ r∈R,(T r).card^2 := by
    have maps : (pairs : Set (ℕ×ℕ)).MapsTo (fun p => p.1%q) R :=
      fun _ mem => mem_image_of_mem _ (mem_product.mp (mem_filter.mp mem).1).1
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro r _
    have eq : pairs.filter (fun p => p.1%q=r) = T r ×ˢ T r := by
      ext p
      simp only [pairs,T,mem_filter,mem_product]
      aesop
    rw [eq,card_product,pow_two]
  have diagBound : onDiag.card≤S.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ h => (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    · intro a ha b hb eq
      have fa := (mem_filter.mp ha).2
      have fb := (mem_filter.mp hb).2
      exact Prod.ext eq (fa.symm.trans (eq.trans fb))
  let code (p : ℕ×ℕ) := (decide (p.1<p.2),if p.1<p.2 then (p.2-p.1)/q else (p.1-p.2)/q)
  have pairData {x y : ℕ} (mem : (x,y)∈off) : x∈S ∧ y∈S ∧ x%q=y%q ∧ x≠y := by
    obtain ⟨inner,neq⟩ := mem_filter.mp mem
    obtain ⟨points,eq⟩ := mem_filter.mp inner
    exact ⟨(mem_product.mp points).1,(mem_product.mp points).2,eq,neq⟩
  have div {a b : ℕ} (lt : a<b) (same : a%q=b%q) : q∣b-a :=
    (Nat.modEq_iff_dvd' lt.le).mp same
  have codeRange {a b : ℕ} (lt : a<b) (hb : b∈S) (same : a%q=b%q) : (b-a)/q∈Icc 1 (D/q) := by
    refine mem_Icc.mpr ⟨?_,Nat.div_le_div_right (show b-a≤D by have := bound b hb; omega)⟩
    apply (Nat.le_div_iff_mul_le hq).mpr
    simpa using Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (div lt same)
  have unique {a b c d : ℕ} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
      (ab : a<b) (cd : c<d) (ac : a%q=b%q) (cc : c%q=d%q) (equal : (b-a)/q=(d-c)/q) :
      a=c ∧ b=d := by
    have value := congrArg (·*q) equal
    rw [Nat.div_mul_cancel (div ab ac),Nat.div_mul_cancel (div cd cc)] at value
    have eq : b+c=d+a := by omega
    rcases sid b hb d hd c hc a ha eq with matchPair|other
    · exact ⟨matchPair.2.symm,matchPair.1⟩
    · omega
  have offBound : off.card≤2*(D/q) := by
    have sz : ((univ : Finset Bool) ×ˢ Icc 1 (D/q)).card=2*(D/q) := by simp [Nat.card_Icc]
    rw [←sz]
    apply card_le_card_of_injOn code
    · rintro ⟨x,y⟩ hx
      obtain ⟨sx,sy,sm,ne⟩ := pairData hx
      apply mem_product.mpr
      refine ⟨mem_univ _,?_⟩
      by_cases lt : x<y
      · simpa [code,lt] using codeRange lt sy sm
      · simpa [code,lt] using codeRange (show y<x by omega) sx sm.symm
    · rintro ⟨a,b⟩ h1 ⟨c,d⟩ h2 eq
      obtain ⟨ha,hb,ab,ne⟩ := pairData h1
      obtain ⟨hc,hd,cd,nn⟩ := pairData h2
      have dirs : decide (a<b)=decide (c<d) := congrArg Prod.fst eq
      have vals := congrArg Prod.snd eq
      have same : (a<b) ↔ (c<d) := by simpa using dirs
      by_cases forward : a<b
      · have next := same.mp forward
        have e := unique ha hb hc hd forward next ab cd (by simpa [code,forward,next] using vals)
        exact Prod.ext e.1 e.2
      · have back : ¬c<d := fun lt => forward (same.mpr lt)
        have e := unique hb ha hd hc (by omega) (by omega) ab.symm cd.symm (by simpa [code,forward,back] using vals)
        exact Prod.ext e.2 e.1
  have cut : pairs ⊆ onDiag∪off := by
    intro p hp
    by_cases eq : p.1=p.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,eq⟩)
  have pairBound := (card_le_card cut).trans ((card_union_le onDiag off).trans (Nat.add_le_add diagBound offBound))
  rw [total]
  calc (∑ r∈R,(T r).card)^2 ≤ R.card * ∑ r∈R,(T r).card^2 := sq_sum_le_card_mul_sum_sq
       _ ≤ _ := Nat.mul_le_mul_left R.card (by rw [←squares,←total]; exact pairBound)

/-- A residue cover of every positive difference of a Sidon set must satisfy
this lower bound. Filtering all lower differences before checking equality
therefore has an unavoidable cost even in a single lower packet. -/
theorem raw_gap_cover (S F : Finset ℕ) (q D : ℕ) (hq : 0<q)
    (sid : IsSidon (S : Set ℕ)) (bound : ∀ v∈S, v≤D)
    (cover : ∀ x∈S, ∀ y∈S, y<x → (x-y)%q∈F) :
    S.card^2 ≤ (F.card+1)*(S.card+2*(D/q)) := by
  classical
  by_cases hs : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  let a := S.min' hs
  have ha : a∈S := Finset.min'_mem _ _
  let lifted := F.image (fun t => (a+t)%q)
  have sub : S.image (fun x => x%q) ⊆ insert (a%q) lifted := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    have below : a≤x := S.min'_le x hx
    rcases eq_or_lt_of_le below with eq|lt
    · rw [eq]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      apply mem_image.mpr
      refine ⟨(x-a)%q,cover x hx a ha lt,?_⟩
      rw [Nat.add_mod_mod,show a+(x-a)=x by omega]
  have size := (card_le_card sub).trans (Finset.card_insert_le _ _)
  have image : lifted.card≤F.card := Finset.card_image_le
  exact (raw_residue_support S q D hq sid bound).trans (Nat.mul_le_mul_right _ (by omega))

theorem stage_42_gap_cover (S F : Finset ℕ) (size : S.card=247151)
    (sid : IsSidon (S : Set ℕ)) (bound : ∀ v∈S, v≤733002413006)
    (cover : ∀ x∈S, ∀ y∈S, y<x → (x-y)%11863279∈F) :
    164768≤F.card := by
  have h := raw_gap_cover S F 11863279 733002413006 (by decide) sid bound cover
  rw [size] at h
  norm_num at h
  omega

end ResidueSupport

namespace FiniteBenchmark
private def mark (p x : ℕ) := 2*p*x+(x*x)%p

private def earlier (h : ℕ) : Bool :=
  let d := mark 11863279 1482909-mark 11863279 (1482909-h)
  let step := (d+1482907)/(2*1482907)
  let a := (2*step)%1482907
  let inv := (Nat.gcdA a 1482907 % (1482907 : ℤ)).toNat
  let top := (((d%1482907)+(step*step)%1482907)*inv)%1482907
  let bottom := top-step
  decide (0<h ∧ h≤1482909 ∧ 0<step ∧ step≤top ∧
    top/247151=bottom/247151 ∧ top/247151<6 ∧
    mark 1482907 top-mark 1482907 bottom=d)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
theorem at_scale_48 :
    ((Finset.Icc 1 4318).filter (fun h => earlier h=true)).card=2305 := by
  decide +kernel

end FiniteBenchmark

namespace ParameterCounts
open Finset
open scoped BigOperators Classical

private def residue {p : ℕ} (t : ZMod p × ZMod p) (x : ZMod p) := x^2+t.1*x+t.2
private def marked {p : ℕ} (t : ZMod p × ZMod p) (x : ℕ) := 2*p*x+(residue t x).val

private noncomputable def evalPair {p : ℕ} [Fact p.Prime] (x y : ZMod p) (ne : x≠y) :
    (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun t := (residue t x,residue t y)
  invFun z :=
    let slope := (z.1-z.2-x^2+y^2)/(x-y)
    (slope,z.1-x^2-slope*x)
  left_inv t := by
    obtain ⟨m,b⟩ := t
    have back : (residue (m,b) x-residue (m,b) y-x^2+y^2)/(x-y)=m := by
      apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
      dsimp [residue]; ring
    simp only [back]
    dsimp [residue]
    congr 1; ring
  right_inv z := by
    obtain ⟨u,v⟩ := z
    apply Prod.ext
    · dsimp [residue]; ring
    · dsimp [residue]
      field_simp [sub_ne_zero.mpr ne]; ring

private noncomputable def gapFibre {p : ℕ} [NeZero p] (r : ℕ) :
    {z : ZMod p × ZMod p // z.1.val=z.2.val+r} ≃ Fin (p-r) where
  toFun z := ⟨z.val.2.val,by have h := z.property; have bound := ZMod.val_lt z.val.1; omega⟩
  invFun m := ⟨((m.val+r : ℕ),m.val),by
    have lo := m.isLt
    have top : m.val+r<p := by omega
    rw [ZMod.val_natCast_of_lt top,ZMod.val_natCast_of_lt (by omega : m.val<p)]⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change (((z.val.2.val+r : ℕ) : ZMod p))=z.val.1
      rw [←z.property,ZMod.natCast_zmod_val]
    · exact ZMod.natCast_zmod_val _
  right_inv m := by
    apply Fin.ext
    change ((m.val : ZMod p)).val=m.val
    exact ZMod.val_natCast_of_lt (by have := m.isLt; omega)

/-- For two fixed indices the number of parameter pairs giving any specified
integer gap is exactly the triangular weight centred on twice p times the index
distance, including the zero count beyond the band. -/
theorem parameter_gap_count {p x y : ℕ} [Fact p.Prime] (below : y<x) (xp : x<p) (d : ℕ) :
    (univ.filter (fun t : ZMod p × ZMod p => marked t x-marked t y=d)).card =
      p - Nat.dist d (2*p*(x-y)) := by
  classical
  let b := 2*p*(x-y)
  have prime : Nat.Prime p := Fact.out
  have neq : (x:ZMod p)≠(y:ZMod p) := by
    intro same
    have val := congrArg ZMod.val same
    rw [ZMod.val_natCast_of_lt xp,ZMod.val_natCast_of_lt (by omega : y<p)] at val
    omega
  let e := evalPair (x:ZMod p) (y:ZMod p) neq
  have scale : 2*p*x = 2*p*y+b := by
    dsimp [b]; rw [←Nat.mul_add,show y+(x-y)=x by omega]
  have big : p ≤ b := by
    have h := Nat.mul_le_mul_left (2*p) (show 1≤x-y by omega)
    change p ≤ 2*p*(x-y)
    omega
  have test (t : ZMod p × ZMod p) : marked t x-marked t y=d ↔ (e t).1.val+b=(e t).2.val+d := by
    change 2*p*x+(residue t x).val-(2*p*y+(residue t y).val)=d ↔
      (residue t x).val+b=(residue t y).val+d
    have yr := ZMod.val_lt (residue t (y:ZMod p))
    omega
  let A := {t : ZMod p × ZMod p // marked t x-marked t y=d}
  have cnt : (univ.filter (fun t : ZMod p × ZMod p => marked t x-marked t y=d)).card = Fintype.card A := by
    simp [A,Fintype.card_subtype]
  rw [cnt]
  change Fintype.card A=p-Nat.dist d b
  by_cases order : b≤d
  · let iso : A ≃ {z : ZMod p × ZMod p // z.1.val=z.2.val+(d-b)} :=
      e.subtypeEquiv (fun t => (test t).trans (by omega))
    have eq := Fintype.card_congr (iso.trans (gapFibre (d-b)))
    simpa only [Fintype.card_fin,Nat.dist_eq_sub_of_le_right order] using eq
  · let swap := e.trans (Equiv.prodComm (ZMod p) (ZMod p))
    let iso : A ≃ {z : ZMod p × ZMod p // z.1.val=z.2.val+(b-d)} :=
      swap.subtypeEquiv (fun t => (test t).trans (by
        change _ ↔ (e t).2.val=(e t).1.val+(b-d)
        omega))
    have eq := Fintype.card_congr (iso.trans (gapFibre (b-d)))
    simpa only [Fintype.card_fin,Nat.dist_eq_sub_of_le (by omega : d≤b)] using eq

/-- A prescribed integer gap fixes the slope modulo p. The triangular mass for
that gap is concentrated at this slope, with the vertical shift still free. -/
theorem slope_gap_count {p x y : ℕ} [Fact p.Prime] (below : y<x) (xp : x<p)
    (m : ZMod p) (d : ℕ) :
    (univ.filter (fun b : ZMod p => marked (m,b) x-marked (m,b) y=d)).card =
      if (d : ZMod p)=((x:ZMod p)-y)*(x+y+m) then p-Nat.dist d (2*p*(x-y)) else 0 := by
  classical
  have ne : (x:ZMod p)≠(y:ZMod p) := by
    intro eq
    have hv := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt xp,ZMod.val_natCast_of_lt (by omega : y<p)] at hv
    omega
  have modular (t : ZMod p × ZMod p) (gap : marked t x-marked t y=d) :
      (d : ZMod p)=((x:ZMod p)-y)*(x+y+t.1) := by
    have stride := Nat.mul_le_mul_left (2*p) (show y+1≤x by omega)
    rw [Nat.mul_add,Nat.mul_one] at stride
    have cap := ZMod.val_lt (residue t (y:ZMod p))
    have asc : marked t y ≤ marked t x := by unfold marked; omega
    rw [←gap,Nat.cast_sub asc]
    simp only [marked,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self,
      mul_zero,zero_mul,zero_add,ZMod.natCast_zmod_val,residue]
    ring
  split_ifs with hit
  · let B := univ.filter (fun b : ZMod p => marked (m,b) x-marked (m,b) y=d)
    have img : B.image (fun b => (m,b)) =
        univ.filter (fun t : ZMod p × ZMod p => marked t x-marked t y=d) := by
      ext t
      constructor
      · intro h
        obtain ⟨b,hb,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
      · intro h
        obtain ⟨n,b⟩ := t
        have gap := (mem_filter.mp h).2
        have modEq := modular (n,b) gap
        have same : n=m := by
          have zero : ((x:ZMod p)-y)*(n-m)=0 := by linear_combination hit-modEq
          exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ne))
        subst n
        exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,gap⟩,rfl⟩
    have count := congrArg Finset.card img
    rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),parameter_gap_count below xp d] at count
    exact count
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact hit (modular (m,b) (mem_filter.mp hb).2)

/-- Every choice of slope and vertical residue shift preserves the Sidon
property on arbitrary subsets of the index interval from zero to p-1. -/
theorem shifted_packet_sidon {p : ℕ} [Fact p.Prime] (odd : 2<p) (t : ZMod p × ZMod p)
    (I : Finset ℕ) (inside : ∀ x∈I, x<p) : IsSidon ((I.image (marked t)) : Set ℕ) := by
  classical
  intro a ha c hc b hb e he same
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  have eq : 2*p*(x+y)+((residue t x).val+(residue t y).val)=
      2*p*(u+v)+((residue t u).val+(residue t v).val) := by
    dsimp [marked] at same
    rw [Nat.mul_add,Nat.mul_add]; omega
  have bounded (x y : ℕ) : (residue t (x:ZMod p)).val+(residue t (y:ZMod p)).val<2*p := by
    have hx := ZMod.val_lt (residue t (x:ZMod p))
    have hy := ZMod.val_lt (residue t (y:ZMod p))
    omega
  have indices : x+y=u+v := by
    have sep {a b : ℕ} (h : a<b) : 2*p*a+2*p≤2*p*b := by
      simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left (2*p) (show a+1≤b by omega)
    rcases lt_trichotomy (x+y) (u+v) with lt | yes | gt
    · have pos := sep lt
      have limit := bounded x y
      omega
    · exact yes
    · have pos := sep gt
      have limit := bounded u v
      omega
  have values : (residue t x).val+(residue t y).val=(residue t u).val+(residue t v).val := by
    rw [indices] at eq
    omega
  have pairs : (x:ZMod p)+(y:ZMod p)=(u:ZMod p)+(v:ZMod p) := by
    rw [←Nat.cast_add,←Nat.cast_add,indices]
  have squared : (x:ZMod p)^2+(y:ZMod p)^2=(u:ZMod p)^2+(v:ZMod p)^2 := by
    have rs := congrArg (fun z : ℕ => (z:ZMod p)) values
    simp only [Nat.cast_add,ZMod.natCast_zmod_val,residue] at rs
    linear_combination rs-t.1*pairs
  have subs : (y:ZMod p)=(u:ZMod p)+(v:ZMod p)-(x:ZMod p) := by linear_combination pairs
  rw [subs] at squared
  have product : (2:ZMod p)*(((x:ZMod p)-(u:ZMod p))*((x:ZMod p)-(v:ZMod p)))=0 := by
    linear_combination squared
  have two : (2:ZMod p)≠0 := by
    intro zero
    have cast : ((2:ℕ):ZMod p)=0 := by simpa using zero
    have val := congrArg ZMod.val cast
    rw [ZMod.val_natCast_of_lt odd,ZMod.val_zero] at val
    omega
  have unwrap {z : ℕ} (hz : z∈I) (h : (x:ZMod p)=(z:ZMod p)) : x=z := by
    have eqv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (inside x hx), ZMod.val_natCast_of_lt (inside z hz)] using eqv
  rcases mul_eq_zero.mp ((mul_eq_zero.mp product).resolve_left two) with left|right
  · have sameX := unwrap hu (sub_eq_zero.mp left)
    have sameY : y=v := by omega
    exact Or.inl ⟨congrArg _ sameX,congrArg _ sameY⟩
  · have sameX := unwrap hv (sub_eq_zero.mp right)
    have sameY : y=u := by omega
    exact Or.inr ⟨congrArg _ sameX,congrArg _ sameY⟩

/-- Each ordered pair of indices may have its own forbidden gap set, so a
single parameter choice can handle an entire packet of consecutive scales. -/
theorem total_conflicts {p : ℕ} [Fact p.Prime] (E : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Finset ℕ)
    (indices : ∀ z∈E, z.2<z.1 ∧ z.1<p) :
    ∑ t : ZMod p × ZMod p, (E.filter (fun z => marked t z.1-marked t z.2 ∈ F z)).card =
      ∑ z∈E, ∑ d∈F z, (p-Nat.dist d (2*p*(z.1-z.2))) := by
  classical
  let gap (z : ℕ × ℕ) (t : ZMod p × ZMod p) := marked t z.1-marked t z.2
  have fibre (z : ℕ × ℕ) (hz : z∈E) :
      (univ.filter (fun t => gap z t∈F z)).card=∑ d∈F z,(p-Nat.dist d (2*p*(z.1-z.2))) := by
    have maps : ((univ.filter (fun t => gap z t∈F z)) : Set (ZMod p × ZMod p)).MapsTo (gap z) (F z) :=
      fun _ h => (mem_filter.mp h).2
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro d hd
    have single : (univ.filter (fun t => gap z t∈F z)).filter (fun t => gap z t=d) =
        univ.filter (fun t => gap z t=d) := by
      ext t
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun e => ⟨e ▸ hd,e⟩⟩
    rw [single]
    exact parameter_gap_count (indices z hz).1 (indices z hz).2 d
  calc ∑ t : ZMod p × ZMod p, (E.filter (fun z => marked t z.1-marked t z.2∈F z)).card
      = ∑ t : ZMod p × ZMod p, ∑ z∈E, (if gap z t∈F z then 1 else 0 : ℕ) := by simp [gap]
    _ = ∑ z∈E, ∑ t : ZMod p × ZMod p, (if gap z t∈F z then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro z hz
      simpa using fibre z hz

/-- Choose one slope and one residue shift with at most the mean number of
conflicts. This incurs no loss in the number of marks in the packet. -/
theorem choose_parameters {p : ℕ} [Fact p.Prime] (E : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Finset ℕ)
    (indices : ∀ z∈E, z.2<z.1 ∧ z.1<p) :
    ∃ t : ZMod p × ZMod p,
      p^2*(E.filter (fun z => marked t z.1-marked t z.2∈F z)).card ≤
        ∑ z∈E, ∑ d∈F z, (p-Nat.dist d (2*p*(z.1-z.2))) := by
  let bad (t : ZMod p × ZMod p) := (E.filter (fun z => marked t z.1-marked t z.2∈F z)).card
  obtain ⟨t,_,small⟩ := Finset.exists_min_image (univ : Finset (ZMod p × ZMod p)) bad univ_nonempty
  refine ⟨t,?_⟩
  rw [←total_conflicts E F indices]
  calc p^2*bad t = ∑ _u : ZMod p × ZMod p, bad t := by simp [Fintype.card_prod,ZMod.card,pow_two]
       _ ≤ ∑ u : ZMod p × ZMod p, bad u := sum_le_sum (fun u hu => small u hu)

/-- Fixing the slope gives an explicit integer score. Some residue shift
achieves at most this score divided by p, even when the average over slopes is large. -/
theorem choose_shift {p : ℕ} [Fact p.Prime] (m : ZMod p) (E : Finset (ℕ × ℕ))
    (F : ℕ × ℕ → Finset ℕ) (indices : ∀ z∈E, z.2<z.1 ∧ z.1<p) :
    ∃ b : ZMod p, p*(E.filter (fun z => marked (m,b) z.1-marked (m,b) z.2∈F z)).card ≤
      ∑ z∈E, ∑ d∈F z, if (d:ZMod p)=((z.1:ZMod p)-z.2)*(z.1+z.2+m)
        then p-Nat.dist d (2*p*(z.1-z.2)) else 0 := by
  classical
  let gap (z : ℕ × ℕ) (b : ZMod p) := marked (m,b) z.1-marked (m,b) z.2
  let bad (b : ZMod p) := (E.filter (fun z => gap z b∈F z)).card
  obtain ⟨b,_,small⟩ := univ.exists_min_image bad univ_nonempty
  refine ⟨b,?_⟩
  calc p*bad b = ∑ _c : ZMod p, bad b := by simp [ZMod.card]
       _ ≤ ∑ c : ZMod p, bad c := sum_le_sum small
       _ = ∑ c : ZMod p, ∑ z∈E, (if gap z c∈F z then 1 else 0 : ℕ) := by simp [bad]
       _ = ∑ z∈E, ∑ c : ZMod p, (if gap z c∈F z then 1 else 0 : ℕ) := sum_comm
       _ = _ := by
         apply sum_congr rfl
         intro z hz
         have maps : ((univ.filter (fun c => gap z c∈F z)) : Set (ZMod p)).MapsTo (gap z) (F z) :=
           fun _ hc => (mem_filter.mp hc).2
         simp only [sum_boole]
         rw [card_eq_sum_card_fiberwise maps]
         apply sum_congr rfl
         intro d hd
         have single : (univ.filter (fun c => gap z c∈F z)).filter (fun c => gap z c=d) =
             univ.filter (fun c => gap z c=d) := by
           ext c
           simp only [mem_filter,mem_univ,true_and]
           exact ⟨And.right,fun e => ⟨e ▸ hd,e⟩⟩
         rw [single]
         exact slope_gap_count (indices z hz).1 (indices z hz).2 m d

private def ordered (a w : ℕ) := ((Ico a (a+w)) ×ˢ (Ico a (a+w))).filter (fun z => z.2<z.1)
private def goodGaps (p w : ℕ) (F : Finset ℕ) := F.filter (fun d =>
  ((Icc 1 (w/2)).filter (fun h => Nat.dist d (2*p*h)≤p/2)).Nonempty)

private theorem mem_goodGaps {p w d : ℕ} {F : Finset ℕ} : d∈goodGaps p w F ↔
    d∈F ∧ ∃ h∈Icc 1 (w/2), Nat.dist d (2*p*h)≤p/2 := by
  simp [goodGaps,Finset.filter_nonempty_iff]

/-- Every forbidden gap close to an active band centre makes a definite
contribution to the exact average on consecutive upper indices. -/
theorem good_gaps_cost {p : ℕ} [Fact p.Prime] (a w : ℕ) (top : a+w≤p) (F : Finset ℕ) :
    (goodGaps p w F).card*(w/2*(p/2)) ≤
      ∑ t : ZMod p × ZMod p, ((ordered a w).filter
        (fun z => marked t z.1-marked t z.2∈F)).card := by
  let E := ordered a w
  let cost (d : ℕ) := ∑ z∈E, (p-Nat.dist d (2*p*(z.1-z.2)))
  have lower (d : ℕ) (mem : d∈goodGaps p w F) : w/2*(p/2) ≤ cost d := by
    obtain ⟨_,h,hin,near⟩ := mem_goodGaps.mp mem
    obtain ⟨pos,sm⟩ := mem_Icc.mp hin
    let pair (i : ℕ) : ℕ × ℕ := (a+w/2+i,a+w/2+i-h)
    let subset := (range (w/2)).image pair
    have dense : subset ⊆ E := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have below := mem_range.mp hi
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨by dsimp [pair]; omega, by dsimp [pair]; omega⟩,
        mem_Ico.mpr ⟨by dsimp [pair]; omega,by dsimp [pair]; omega⟩⟩, by dsimp [pair]; omega⟩
    have count : subset.card=w/2 := by
      have inj : Function.Injective pair := by
        intro i j eq
        have val := congrArg Prod.fst eq
        dsimp [pair] at val
        omega
      simp [subset,card_image_of_injective _ inj]
    calc w/2*(p/2) = ∑ _z∈subset, p/2 := by simp [count]
         _ ≤ ∑ z∈subset, (p-Nat.dist d (2*p*(z.1-z.2))) := by
              apply sum_le_sum
              intro z hz
              obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
              have ex : (pair i).1-(pair i).2=h := by dsimp [pair]; omega
              rw [ex]
              omega
         _ ≤ cost d := sum_le_sum_of_subset_of_nonneg dense (by intros; omega)
  have indices (z : ℕ × ℕ) (hz : z∈E) : z.2<z.1 ∧ z.1<p := by
    obtain ⟨inI,lt⟩ := mem_filter.mp hz
    have hi := (mem_Ico.mp (mem_product.mp inI).1).2
    exact ⟨lt,by omega⟩
  have totals := total_conflicts E (fun _ => F) indices
  rw [Finset.sum_comm] at totals
  calc (goodGaps p w F).card*(w/2*(p/2)) = ∑ _d∈goodGaps p w F, (w/2*(p/2)) := by simp
       _ ≤ ∑ d∈goodGaps p w F, cost d := sum_le_sum lower
       _ ≤ ∑ d∈F, cost d := sum_le_sum_of_subset_of_nonneg (fun _ hm => (mem_goodGaps.mp hm).1) (by intros; omega)
       _ = _ := totals.symm

/-- A quarter of the residues modulo 2p contains many lower marks. Two
marks in that quarter have a gap close to a multiple of 2p. Sidon uniqueness
makes the resulting positive integer gaps distinct. -/
theorem lower_block_bands (p w : ℕ) (hp : 0<p) (S F : Finset ℕ)
    (sid : IsSidon (S : Set ℕ)) (width : ∀ u∈S, ∀ v∈S, v<u → u-v+p≤p*w)
    (cover : ∀ u∈S, ∀ v∈S, v<u → u-v∈F) :
    S.card^2 ≤ 16*S.card+32*((goodGaps p w F).card+p) := by
  classical
  let k := p/2+1
  have kp : 0<k := by dsimp [k]; omega
  have dp : 0<2*p := by omega
  let box (x : ℕ) : Fin 4 := ⟨(x%(2*p))/k,(Nat.div_lt_iff_lt_mul kp).mpr
    (by have := Nat.mod_lt x dp; dsimp [k]; omega)⟩
  let part (c : Fin 4) := S.filter (fun x => box x=c)
  obtain ⟨c,_,maximal⟩ := univ.exists_max_image (fun i => (part i).card) univ_nonempty
  let T := part c
  have size : S.card≤4*T.card := by
    calc S.card = ∑ i : Fin 4, (part i).card := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
         _ ≤ ∑ _i : Fin 4, T.card := sum_le_sum maximal
         _ = _ := by simp
  have sub : T ⊆ S := filter_subset _ _
  let G := goodGaps p w F
  have band {x y : ℕ} (hx : x∈T) (hy : y∈T) (lt : y<x) : x-y ∈ G ∪ Icc 1 p := by
    by_cases short : x-y≤p
    · exact mem_union_right _ (mem_Icc.mpr ⟨by omega,short⟩)
    have boxes := congrArg Fin.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    change (x%(2*p))/k=(y%(2*p))/k at boxes
    have rx := Nat.mod_add_div (x%(2*p)) k
    have ry := Nat.mod_add_div (y%(2*p)) k
    rw [boxes] at rx
    have xt := Nat.mod_lt (x%(2*p)) kp
    have yt := Nat.mod_lt (y%(2*p)) kp
    let h := x/(2*p)-y/(2*p)
    have ord : y/(2*p)≤x/(2*p) := Nat.div_le_div_right lt.le
    have scaled : (2*p)*(x/(2*p))=(2*p)*(y/(2*p))+(2*p)*h := by
      rw [←Nat.mul_add]
      congr 1
      dsimp [h]; omega
    have xx := Nat.mod_add_div x (2*p)
    have yy := Nat.mod_add_div y (2*p)
    rw [scaled] at xx
    have dist : Nat.dist (x-y) (2*p*h)≤p/2 := by
      dsimp [k] at rx ry xt yt
      unfold Nat.dist
      omega
    have nonzero : 0<h := by
      by_contra! small
      have zero : h=0 := by omega
      rw [zero,Nat.mul_zero] at dist
      simp [Nat.dist] at dist
      omega
    have wide := width x (sub hx) y (sub hy) lt
    have limit : p*(2*h)≤p*w := by
      have enough : (2*p)*h≤(x-y)+p/2 := by unfold Nat.dist at dist; omega
      rw [show p*(2*h)=2*p*h by ring]
      omega
    have half : h≤w/2 := by
      have le := Nat.le_of_mul_le_mul_left limit hp
      omega
    exact mem_union_left _ (mem_goodGaps.mpr ⟨cover x (sub hx) y (sub hy) lt,h,mem_Icc.mpr ⟨nonzero,half⟩,dist⟩)
  let gaps := G ∪ Icc 1 p
  let code (z : ℕ × ℕ) := (decide (z.1<z.2), if z.1<z.2 then z.2-z.1 else z.1-z.2)
  have unique {a b u v : ℕ} (ha : a∈T) (hb : b∈T) (hu : u∈T) (hv : v∈T)
      (ab : a<b) (uv : u<v) (eq : b-a=v-u) : a=u ∧ b=v := by
    rcases sid b (sub hb) v (sub hv) u (sub hu) a (sub ha) (by omega) with yes|no
    · exact ⟨yes.2.symm,yes.1⟩
    · omega
  have edges : T.offDiag.card ≤ ((univ : Finset Bool) ×ˢ gaps).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨x,y⟩ mem
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp mem
      apply mem_product.mpr
      refine ⟨mem_univ _,?_⟩
      by_cases lt : x<y
      · simpa [code,lt,gaps] using band hy hx lt
      · simpa [code,lt,gaps] using band hx hy (show y<x by omega)
    · rintro ⟨a,b⟩ mp ⟨u,v⟩ mq eq
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp mp
      obtain ⟨hu,hv,nn⟩ := mem_offDiag.mp mq
      have direction : (a<b) ↔ (u<v) := by simpa [code] using congrArg Prod.fst eq
      have lengths := congrArg Prod.snd eq
      by_cases lt : a<b
      · have next := direction.mp lt
        have same := unique ha hb hu hv lt next (by simpa [code,lt,next] using lengths)
        exact Prod.ext same.1 same.2
      · have back : ¬u<v := fun h => lt (direction.mpr h)
        have same := unique hb ha hv hu (by omega) (by omega) (by simpa [code,lt,back] using lengths)
        exact Prod.ext same.2 same.1
  have count : gaps.card≤G.card+p := by simpa [Nat.card_Icc] using card_union_le G (Icc 1 p)
  simp only [offDiag_card,card_product,card_univ,Fintype.card_bool] at edges
  have tbound : T.card*T.card ≤ T.card+2*(G.card+p) := by omega
  have incl := card_le_card sub
  have sq := Nat.pow_le_pow_left size 2
  change S.card^2≤16*S.card+32*(G.card+p)
  calc S.card^2 ≤ (4*T.card)^2 := sq
       _ = 16*(T.card*T.card) := by ring
       _ ≤ 16*(T.card+2*(G.card+p)) := Nat.mul_le_mul_left 16 tbound
       _ ≤ _ := by omega

/-- The total over all p^2 slope/shift choices must already be large if the
forbidden gaps contain all positive differences of a dense lower Sidon block.
This is a limit on using a small first moment to glue two unthinned blocks. -/
theorem mean_barrier {p : ℕ} [Fact p.Prime] (a w : ℕ) (top : a+w≤p) (S F : Finset ℕ)
    (sid : IsSidon (S : Set ℕ)) (width : ∀ u∈S, ∀ v∈S, v<u → u-v+p≤p*w)
    (cover : ∀ u∈S, ∀ v∈S, v<u → u-v∈F) :
    S.card^2*(w/2*(p/2)) ≤ (16*S.card+32*p)*(w/2*(p/2))+
      32*(∑ t : ZMod p × ZMod p, ((ordered a w).filter
        (fun z => marked t z.1-marked t z.2∈F)).card) := by
  let A := w/2*(p/2)
  let G := goodGaps p w F
  have count := lower_block_bands p w (Fact.out : Nat.Prime p).pos S F sid width cover
  have cost := good_gaps_cost a w top F
  calc S.card^2*A ≤ (16*S.card+32*(G.card+p))*A := Nat.mul_le_mul_right A count
       _ = (16*S.card+32*p)*A+32*(G.card*A) := by ring
       _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 32 cost) _

set_option maxRecDepth 30000 in
/-- At the concrete scales 42 and 48, some parameter choice gives at least
79,036,454 colliding upper pairs even with a single lower block. The more
general mean_barrier gives the same lower estimate on the average. -/
theorem stage_48_first_moment (a : ℕ) (top : a+1977213≤11863279) (S F : Finset ℕ)
    (size : S.card=247151) (sid : IsSidon (S : Set ℕ))
    (width : ∀ u∈S, ∀ v∈S, v<u → u-v≤733002413006)
    (cover : ∀ u∈S, ∀ v∈S, v<u → u-v∈F) :
    ∃ t : ZMod 11863279 × ZMod 11863279, 79036454 ≤ ((ordered a 1977213).filter
      (fun z => marked t z.1-marked t z.2∈F)).card := by
  let : Fact (Nat.Prime 11863279) := ⟨by norm_num1⟩
  let bad (t : ZMod 11863279 × ZMod 11863279) :=
    ((ordered a 1977213).filter (fun z => marked t z.1-marked t z.2∈F)).card
  have lb := mean_barrier (p:=11863279) a 1977213 top S F sid (fun u hu v hv vu =>
    (Nat.add_le_add_right (width u hu v hv vu) _).trans (by decide)) cover
  rw [size] at lb
  change 247151^2*(1977213/2*(11863279/2)) ≤
    (16*247151+32*11863279)*(1977213/2*(11863279/2))+32*(∑ t, bad t) at lb
  obtain ⟨t,_,maximal⟩ := univ.exists_max_image bad univ_nonempty
  have cap : ∑ t, bad t ≤ 11863279^2*bad t := by
    calc ∑ u, bad u ≤ ∑ _u : ZMod 11863279 × ZMod 11863279, bad t := sum_le_sum maximal
         _ = _ := by simp [Fintype.card_prod,ZMod.card,pow_two]
  refine ⟨t,?_⟩
  change 79036454≤bad t
  norm_num at lb cap
  omega

end ParameterCounts

end OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R3
