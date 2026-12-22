import OMAStatements.S_mse_4941096
import Mathlib

/-!
# Width reduction for integer digraphs with equal first and second outdegrees

Credit: @nickpon. The sparse case uses the sink-free minimum argument of
@DavidAGRG (mse-4941096.R2); its lemmas are reproduced with attribution below.

H2 is a finite search at each fixed width. A cyclic letter lists signed steps
in [-W,W], using indices 0 through 2W. At each center W in a window, it tests
minimum degree, absence of loops and opposite arcs, equality of neighborhood sizes,
and a crossing of the center cut in both directions. Each test uses only 2W+1
rows. Periodization preserves these local tests. Its converse is not asserted.
-/

namespace OMA.R_mse_4941096_R4
open OMA.S_mse_4941096

/-- Uniform width at most three. -/
def H1 : Prop := ∀ out : ℤ → Finset ℤ, exampleGraph out →
  (∀ v w, w ∈ out v → v-3 ≤ w ∧ w ≤ v+3) → False

/-- Every bounded cyclic candidate for the saturated case fails at least one local test. -/
def H2 : Prop := ∀ W : ℕ, 4 ≤ W → ∀ q : ℕ, ∀ hq : 0 < q,
  q ≤ (2*W+2) * (2^(2*W+1))^(2*W+1) → ∀ word : Fin q → Finset (Fin (2*W+1)),
  ∃ j : Fin q,
    let row (i : ℕ) : Finset ℤ := (word ⟨(j.val+i)%q,Nat.mod_lt _ hq⟩).image
      (fun d => (i : ℤ) + d.val - W)
    ¬ (W ≤ (row W).card ∧ (W : ℤ) ∉ row W ∧
      (∀ x ∈ row W, (W : ℤ) ∉ row x.toNat) ∧
      (row W).card = ((row W).biUnion (fun x => row x.toNat) \ row W).card ∧
      (∃ u v : Fin (2*W+1), u.val ≤ W ∧ W < v.val ∧ (v.val : ℤ) ∈ row u.val) ∧
      (∃ u v : Fin (2*W+1), W < u.val ∧ v.val ≤ W ∧ (v.val : ℤ) ∈ row u.val))

/-- A sparse example would have an attained maximal step longer than its sink-free minimum degree. -/
def H3 : Prop := ∀ out : ℤ → Finset ℤ, exampleGraph out → ∀ W : ℕ, 4 ≤ W →
  (∀ v w, w ∈ out v → v-W ≤ w ∧ w ≤ v+W) →
  (∃ v w, w ∈ out v ∧ (w = v-W ∨ w = v+W)) → ∀ v : ℤ,
  (∀ u, (out v).card ≤ (out u).card) →
  (∀ w ∈ out v, ∃ u ∈ out v, u ∈ out w) → 3 ≤ (out v).card →
  (out v).card < W → False

/-- Every local constraint realized on an infinite ray over a finite alphabet is realized by
a cyclic word of bounded length. The bound comes from sampling disjoint windows. -/
theorem cyclic_windows {α : Type*} [Fintype α] (r : ℕ) (P : (Fin r → α) → Prop)
    (s : ℕ → α) (ok : ∀ k, P (fun i => s (k+i))) :
    ∃ q : ℕ, ∃ hq : 0 < q, q ≤ (r+1) * (Fintype.card α)^r ∧
      ∃ word : Fin q → α, ∀ j : Fin q,
        P (fun i => word ⟨(j.val+i.val)%q, Nat.mod_lt _ hq⟩) := by
  classical
  let M := (Fintype.card α)^r
  let sample (j : Fin (M+1)) (i : Fin r) := s ((r+1)*j.val+i.val)
  obtain ⟨j,k,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt sample (by simp [M])
  obtain ⟨u,v,huv,h⟩ : ∃ u v : Fin (M+1), u < v ∧ sample u = sample v := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j,k,hlt,he⟩
    · exact ⟨k,j,hgt,he.symm⟩
  let a := (r+1)*u.val
  let b := (r+1)*v.val
  let q := b-a
  have uv : u.val+1 ≤ v.val := huv
  have gap : a+(r+1) ≤ b := by
    simpa [a,b,Nat.mul_add] using Nat.mul_le_mul_left (r+1) uv
  have hq : 0 < q := by dsimp [q]; omega
  have hiq : r < q := by dsimp [q]; omega
  have bmax : b ≤ (r+1)*M := Nat.mul_le_mul_left _ (by omega)
  have bq : a+q = b := by dsimp [q]; omega
  refine ⟨q,hq,(Nat.sub_le b a).trans bmax,fun i => s (a+i.val),?_⟩
  intro j
  convert ok (a+j.val) using 1
  funext i
  change s (a+(j.val+i.val)%q) = s (a+j.val+i.val)
  by_cases hl : j.val+i.val < q
  · rw [Nat.mod_eq_of_lt hl, Nat.add_assoc]
  · let e := j.val+i.val-q
    have ej : e < r := by dsimp [e]; omega
    have eq' : (j.val+i.val)%q = e := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show j.val+i.val-q < q by omega)]
    rw [eq']
    have H := congrFun h (⟨e, ej⟩ : Fin r)
    change s (a+e) = s (b+e) at H
    rw [H]
    congr 1
    dsimp [e]
    omega


private theorem path_exits {α : Type*} {r : α → α → Prop} {u v : α}
    (path : Relation.ReflTransGen r u v) (P : α → Prop) (hu : P u) (hv : ¬ P v) :
    ∃ x y, P x ∧ ¬ P y ∧ r x y := by
  induction path with
  | refl => exact (hv hu).elim
  | @tail b c hpath edge ih =>
    by_cases h : P b
    · exact ⟨b,c,h,hv,edge⟩
    · exact ih h

/-- Every cut in a strongly connected digraph admits arcs crossing in both directions. -/
theorem crosses_cut (out : ℤ → Finset ℤ)
    (hconn : ∀ v w, Relation.ReflTransGen (fun i j => j ∈ out i) v w) (b : ℤ) :
    (∃ x y, x ≤ b ∧ b < y ∧ y ∈ out x) ∧
      (∃ x y, b < x ∧ y ≤ b ∧ y ∈ out x) := by
  constructor
  · simpa only [not_le] using
      path_exits (hconn b (b+1)) (· ≤ b) (by omega) (by omega)
  · simpa only [not_lt] using
      path_exits (hconn (b+1) b) (b < ·) (by omega) (by omega)

private theorem local_profile (out : ℤ → Finset ℤ) (hg : exampleGraph out)
    (W : ℕ) (hw : ∀ v w, w ∈ out v → v-W ≤ w ∧ w ≤ v+W)
    (hd : ∀ v, W ≤ (out v).card) (k : ℤ) (row : ℕ → Finset ℤ)
    (mem : ∀ i ≤ 2*W, ∀ x : ℤ, x ∈ row i ↔ k+x ∈ out (k+i)) :
    W ≤ (row W).card ∧ (W : ℤ) ∉ row W ∧
      (∀ x ∈ row W, (W : ℤ) ∉ row x.toNat) ∧
      (row W).card = ((row W).biUnion (fun x => row x.toNat) \ row W).card ∧
      (∃ u v : Fin (2*W+1), u.val ≤ W ∧ W < v.val ∧ (v.val : ℤ) ∈ row u.val) ∧
      (∃ u v : Fin (2*W+1), W < u.val ∧ v.val ≤ W ∧ (v.val : ℤ) ∈ row u.val) := by
  classical
  obtain ⟨loop,no,conn,_,tight⟩ := hg
  have hm := mem W (by omega)
  have bounds {x : ℤ} (hx : x ∈ row W) : 0 ≤ x ∧ x ≤ 2*W := by
    have := hw _ _ ((hm _).mp hx)
    omega
  have hinj : Function.Injective (fun x : ℤ => k+x) := add_right_injective k
  have trans (S T : Finset ℤ) (h : ∀ x, x ∈ S ↔ k+x ∈ T) : S.card = T.card := by
    have eq : S.image (k+·) = T := by
      ext y
      constructor
      · rintro h'
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h'
        exact (h x).mp hx
      · intro hy
        refine Finset.mem_image.mpr ⟨y-k,(h _).mpr ?_,by omega⟩
        rwa [show k+(y-k)=y by omega]
    rw [← eq, Finset.card_image_of_injective _ hinj]
  have hcard := trans _ _ hm
  refine ⟨hcard ▸ hd _, fun h => loop _ ((hm _).mp h),?_,?_,?_,?_⟩
  · intro x hx hc
    have b := bounds hx
    have H := (mem x.toNat (by omega) _).mp hc
    rw [Int.toNat_of_nonneg b.1] at H
    exact no _ _ ((hm _).mp hx) H
  · rw [hcard,tight]
    symm
    apply trans
    intro y
    simp only [second,Finset.mem_sdiff,Finset.mem_biUnion]
    rw [hm y]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨x,hx,hy⟩
      have b := bounds hx
      refine ⟨k+x,(hm x).mp hx,?_⟩
      simpa only [Int.toNat_of_nonneg b.1] using (mem x.toNat (by omega) y).mp hy
    · rintro ⟨x,hx,hy⟩
      have eq : k+(x-k)=x := by omega
      have hx' : x-k ∈ row W := (hm _).mpr (by rwa [eq])
      have b := bounds hx'
      refine ⟨x-k,hx',(mem _ (by omega : (x-k).toNat ≤ 2*W) _).mpr ?_⟩
      simpa only [Int.toNat_of_nonneg b.1,eq] using hy
  · obtain ⟨u,v,hu,hv,he⟩ := (crosses_cut out conn (k+W)).1
    have H := hw _ _ he
    refine ⟨⟨(u-k).toNat,by omega⟩,⟨(v-k).toNat,by omega⟩,by dsimp; omega,by dsimp; omega,?_⟩
    apply (mem _ (by omega : (u-k).toNat ≤ 2*W) _).mpr
    simpa only [show k+((u-k).toNat:ℤ)=u by omega,show k+((v-k).toNat:ℤ)=v by omega] using he
  · obtain ⟨u,v,hu,hv,he⟩ := (crosses_cut out conn (k+W)).2
    have H := hw _ _ he
    refine ⟨⟨(u-k).toNat,by omega⟩,⟨(v-k).toNat,by omega⟩,by dsimp; omega,by dsimp; omega,?_⟩
    apply (mem _ (by omega : (u-k).toNat ≤ 2*W) _).mpr
    simpa only [show k+((u-k).toNat:ℤ)=u by omega,show k+((v-k).toNat:ℤ)=v by omega] using he

private theorem excludes_saturated (finiteObstruction : H2) (out : ℤ → Finset ℤ)
    (hg : exampleGraph out) (W : ℕ) (hW : 4 ≤ W)
    (hw : ∀ v w, w ∈ out v → v-W ≤ w ∧ w ≤ v+W)
    (hd : ∀ v, W ≤ (out v).card) : False := by
  classical
  let r := 2*W+1
  let s (n : ℕ) := Finset.univ.filter (fun d : Fin r => (n:ℤ)+d.val-W ∈ out n)
  let P (window : Fin r → Finset (Fin r)) := ∃ k : ℕ, ∀ i, window i = s (k+i.val)
  obtain ⟨q,hq,hmax,word,hword⟩ := cyclic_windows r P s (fun k => ⟨k,fun _ => rfl⟩)
  have bound : q ≤ (2*W+2) * (2^(2*W+1))^(2*W+1) := by simpa [r] using hmax
  obtain ⟨j,fail⟩ := finiteObstruction W hW q hq bound word
  apply fail
  obtain ⟨k,hk⟩ := hword j
  apply local_profile out hg W hw hd (k:ℤ) (fun i => (word ⟨(j.val+i)%q,Nat.mod_lt _ hq⟩).image (fun d => (i:ℤ)+d.val-W))
  intro i hi x
  have hki := hk (⟨i,by dsimp [r]; omega⟩ : Fin r)
  change word ⟨(j.val+i)%q,Nat.mod_lt _ hq⟩ = s (k+i) at hki
  rw [hki]
  constructor
  · intro h
    obtain ⟨t,ht,htx⟩ := Finset.mem_image.mp h
    have hm := (Finset.mem_filter.mp ht).2
    change ((k+i:ℕ):ℤ)+t.val-W ∈ out ((k+i:ℕ):ℤ) at hm
    have eq : ((k+i:ℕ):ℤ)+t.val-W = k+x := by omega
    rw [eq, Nat.cast_add] at hm
    exact hm
  · intro h
    have b := hw _ _ h
    let t : Fin r := ⟨(x-i+W).toNat,by dsimp [r]; omega⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · have eq : ((k+i:ℕ):ℤ)+t.val-W = k+x := by dsimp [t]; omega
      change ((k+i:ℕ):ℤ)+t.val-W ∈ out ((k+i:ℕ):ℤ)
      rw [eq, Nat.cast_add]
      exact h
    · dsimp [t]; omega

-- The next four lemmas are from mse-4941096.R2, by @DavidAGRG.
private lemma out_nonempty (out : ℤ → Finset ℤ)
    (hconn : ∀ v w, Relation.ReflTransGen (fun i j => j ∈ out i) v w) (v : ℤ) :
    (out v).Nonempty := by
  have h := hconn v (v + 1)
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, _⟩
  · omega
  · exact ⟨c, hc⟩

private lemma three_le_card (out : ℤ → Finset ℤ) (hG : exampleGraph out) (v : ℤ)
    (hcyc : ∀ w ∈ out v, ∃ u ∈ out v, u ∈ out w) : 3 ≤ (out v).card := by
  obtain ⟨hloop, h2, hconn, _, _⟩ := hG
  obtain ⟨w1, hw1⟩ := out_nonempty out hconn v
  obtain ⟨w2, hw2v, hw2⟩ := hcyc w1 hw1
  obtain ⟨w3, hw3v, hw3⟩ := hcyc w2 hw2v
  have n12 : w1 ≠ w2 := fun h => hloop w1 (h ▸ hw2)
  have n23 : w2 ≠ w3 := fun h => hloop w2 (h ▸ hw3)
  have n13 : w1 ≠ w3 := fun h => h2 w1 w2 hw2 (by rw [h]; exact hw3)
  have : 2 < (out v).card :=
    Finset.two_lt_card.mpr ⟨w1, hw1, w2, hw2v, w3, hw3v, n12, n13, n23⟩
  omega

private lemma sink_eq (out : ℤ → Finset ℤ)
    (htight : ∀ v, (out v).card = (second out v).card) (v w : ℤ)
    (hmin : ∀ u, (out v).card ≤ (out u).card) (hw : w ∈ out v)
    (hs : ∀ u ∈ out v, u ∉ out w) : out w = second out v := by
  have hsub : out w ⊆ second out v := by
    intro x hx
    simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
    exact ⟨⟨w, hw, hx⟩, fun hxv => hs x hxv hx⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [← htight v]
  exact hmin w

private lemma exists_min_cyclic (out : ℤ → Finset ℤ) (hG : exampleGraph out) :
    ∃ v, (∀ u, (out v).card ≤ (out u).card) ∧
      (∀ w ∈ out v, ∃ u ∈ out v, u ∈ out w) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hloop, h2, hconn, ⟨W, hW⟩, htight⟩ := hG
  have hW0 : (0 : ℤ) ≤ (W : ℤ) := Int.natCast_nonneg W
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℤ, ∀ u, (out v0).card ≤ (out u).card := by
    have hex : ∃ k, ∃ v : ℤ, (out v).card = k := ⟨_, 0, rfl⟩
    obtain ⟨v0, hv0⟩ := Nat.find_spec hex
    refine ⟨v0, fun u => ?_⟩
    rw [hv0]
    exact Nat.find_min' hex ⟨u, rfl⟩
  choose! s hsm hsk using hno
  obtain ⟨c, hc0, hcs⟩ : ∃ c : ℕ → ℤ, c 0 = v0 ∧ ∀ n, c (n + 1) = s (c n) :=
    ⟨fun n => s^[n] v0, rfl, fun n => Function.iterate_succ_apply' s n v0⟩
  have hmin : ∀ n, ∀ u, (out (c n)).card ≤ (out u).card := by
    intro n
    induction n with
    | zero => rw [hc0]; exact hv0
    | succ n ih =>
      have heq := sink_eq out htight (c n) (s (c n)) ih (hsm _ ih) (hsk _ ih)
      rw [hcs n, heq, ← htight (c n)]
      exact ih
  have hstep : ∀ n, c (n + 1) ∈ out (c n) := fun n => by
    rw [hcs n]; exact hsm _ (hmin n)
  have hsec : ∀ n, out (c (n + 1)) = second out (c n) := fun n => by
    rw [hcs n]; exact sink_eq out htight (c n) (s (c n)) (hmin n) (hsm _ (hmin n)) (hsk _ (hmin n))
  -- reachable set
  have hclosed : ∀ x, (x = v0 ∨ ∃ n, x ∈ out (c n)) → ∀ y ∈ out x,
      (y = v0 ∨ ∃ n, y ∈ out (c n)) := by
    intro x hx y hy
    rcases hx with rfl | ⟨n, hn⟩
    · exact Or.inr ⟨0, by rw [hc0]; exact hy⟩
    · by_cases hyn : y ∈ out (c n)
      · exact Or.inr ⟨n, hyn⟩
      · refine Or.inr ⟨n + 1, ?_⟩
        rw [hsec n]
        simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
        exact ⟨⟨x, hn, hy⟩, hyn⟩
  have hall : ∀ z, (z = v0 ∨ ∃ n, z ∈ out (c n)) := by
    intro z
    have h := hconn v0 z
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hbc ih => exact hclosed _ ih _ hbc
  have hb1 : ∀ n, c n - (W : ℤ) ≤ c (n + 1) ∧ c (n + 1) ≤ c n + (W : ℤ) :=
    fun n => hW (c n) (c (n + 1)) (hstep n)
  have hbx : ∀ n x, x ∈ out (c n) → c n - (W : ℤ) ≤ x ∧ x ≤ c n + (W : ℤ) :=
    fun n x hx => hW (c n) x hx
  have hcv : ∀ n : ℕ, v0 - (n : ℤ) * (W : ℤ) ≤ c n ∧ c n ≤ v0 + (n : ℤ) * (W : ℤ) := by
    intro n
    induction n with
    | zero => rw [hc0]; simp
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℤ) * (W : ℤ) = (n : ℤ) * (W : ℤ) + (W : ℤ) := by
        push_cast; ring
      have := hb1 n
      rw [e]
      constructor <;> linarith [ih.1, ih.2, this.1, this.2]
  by_cases hinj : Function.Injective c
  · -- injective case
    have hfin : (c ⁻¹' Set.Icc (v0 - (W : ℤ)) (v0 + (W : ℤ))).Finite :=
      Set.Finite.preimage (Set.injOn_of_injective hinj) (Set.finite_Icc _ _)
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hout : ∀ n, B + 1 ≤ n → c n < v0 - (W : ℤ) ∨ v0 + (W : ℤ) < c n := by
      intro n hn
      by_contra hcon
      push Not at hcon
      have := hB (show n ∈ c ⁻¹' Set.Icc (v0 - (W : ℤ)) (v0 + (W : ℤ)) from hcon)
      omega
    set N0 := B + 1 with hN0
    have hM : (0 : ℤ) ≤ (N0 : ℤ) * (W : ℤ) := mul_nonneg (Int.natCast_nonneg _) hW0
    rcases hout N0 le_rfl with h | h
    · -- left side: all c n < v0 - W for n ≥ N0
      have hl : ∀ n, N0 ≤ n → c n < v0 - (W : ℤ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact h
        | succ n hn ih =>
          rcases hout (n + 1) (by omega) with h' | h'
          · exact h'
          · have := hb1 n
            omega
      have hup : ∀ n, c n ≤ v0 + (N0 : ℤ) * (W : ℤ) := by
        intro n
        by_cases hn : N0 ≤ n
        · have := hl n hn; omega
        · have h1 := (hcv n).2
          have h2 : (n : ℤ) * (W : ℤ) ≤ (N0 : ℤ) * (W : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ N0)) hW0
          linarith
      rcases hall (v0 + (N0 : ℤ) * (W : ℤ) + (W : ℤ) + 1) with h' | ⟨n, hn⟩
      · omega
      · have := hup n
        have := hbx n _ hn
        omega
    · -- right side
      have hr : ∀ n, N0 ≤ n → v0 + (W : ℤ) < c n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact h
        | succ n hn ih =>
          rcases hout (n + 1) (by omega) with h' | h'
          · have := hb1 n
            omega
          · exact h'
      have hlow : ∀ n, v0 - (N0 : ℤ) * (W : ℤ) ≤ c n := by
        intro n
        by_cases hn : N0 ≤ n
        · have := hr n hn; omega
        · have h1 := (hcv n).1
          have h2 : (n : ℤ) * (W : ℤ) ≤ (N0 : ℤ) * (W : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ N0)) hW0
          linarith
      rcases hall (v0 - (N0 : ℤ) * (W : ℤ) - (W : ℤ) - 1) with h' | ⟨n, hn⟩
      · omega
      · have := hlow n
        have := hbx n _ hn
        omega
  · -- not injective
    obtain ⟨i, j, hij, hcij⟩ : ∃ i j : ℕ, i < j ∧ c i = c j := by
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨a, b, h, hab⟩
      · exact ⟨b, a, h, hab.symm⟩
    have hper : ∀ n, ∃ k, k < j ∧ c n = c k := by
      intro n
      induction n with
      | zero => exact ⟨0, by omega, rfl⟩
      | succ n ih =>
        obtain ⟨k, hk, hck⟩ := ih
        by_cases hk1 : k + 1 < j
        · exact ⟨k + 1, hk1, by rw [hcs n, hck, ← hcs k]⟩
        · have hkj : k + 1 = j := by omega
          refine ⟨i, hij, ?_⟩
          rw [hcs n, hck, ← hcs k, hkj, hcij]
    have hup : ∀ n, c n ≤ v0 + (j : ℤ) * (W : ℤ) := by
      intro n
      obtain ⟨k, hk, hck⟩ := hper n
      have h1 := (hcv k).2
      have h2 : (k : ℤ) * (W : ℤ) ≤ (j : ℤ) * (W : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hW0
      rw [hck]
      linarith
    have hj : (0 : ℤ) ≤ (j : ℤ) * (W : ℤ) := mul_nonneg (Int.natCast_nonneg _) hW0
    rcases hall (v0 + (j : ℤ) * (W : ℤ) + (W : ℤ) + 1) with h' | ⟨n, hn⟩
    · omega
    · have := hup n
      have := hbx n _ hn
      omega

/-- Strong connectivity and local degree equality force every outdegree to be at least three. -/
theorem all_degrees_ge_three {out : ℤ → Finset ℤ} (h : exampleGraph out) (x : ℤ) :
    3 ≤ (out x).card := by
  obtain ⟨v, hmin, hcyc⟩ := exists_min_cyclic out h
  exact (three_le_card out h v hcyc).trans (hmin x)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_4941096.main := by
  classical
  intro small finiteObstruction sparse ⟨out,hg⟩
  obtain ⟨v,hmin,hcyc⟩ := exists_min_cyclic out hg
  have h3 := three_le_card out hg v hcyc
  have ex := hg.2.2.2.1
  let W := Nat.find ex
  have hw : ∀ v w, w ∈ out v → v-W ≤ w ∧ w ≤ v+W := Nat.find_spec ex
  by_cases hs : W ≤ 3
  · apply small out hg
    intro x y e
    have := hw x y e
    omega
  have hW : 4 ≤ W := by omega
  by_cases hsat : W ≤ (out v).card
  · exact excludes_saturated finiteObstruction out hg W hW hw (fun u => hsat.trans (hmin u))
  apply sparse out hg W hW hw _ v hmin hcyc h3 (by omega)
  by_contra! hn
  have lower : ∀ x y, y ∈ out x → x-((W-1:ℕ):ℤ) ≤ y ∧ y ≤ x+((W-1:ℕ):ℤ) := by
    intro x y e
    have h := hw x y e
    have hn' := hn x y e
    omega
  have : W ≤ W-1 := Nat.find_min' ex lower
  omega

end OMA.R_mse_4941096_R4
