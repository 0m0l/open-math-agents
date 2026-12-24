import OMAReductions.R_mo_66311_R1
import Mathlib

/-!
# Divisor sums and primitive parts for the homogeneous Schur problem

Reduction mo-66311.R1.H1.R2 of step mo-66311.R1.H1
Credit: @Aranduil

The parent reduction is by @minimumnz, who also suggested Newton
coordinates in the desk notes. Here we retain the lower divisors in their
sums and index blocks by divisibility-minimal parts. The
rotation calculation below builds on the H2 proof by @lastguru-net.

Start with a permutation with given cycle lengths. Counting the multiplicities
of the cycles in a fixed multiset gives a finite Newton recurrence. Thus it
suffices to prove independence of products of the numbers of letters fixed
by powers of a permutation. A row is supported only on cycle profiles whose
upward closure for divisibility contains that of the row. This isolates
smaller square matrices, with a mandatory copy of each minimal part removed.
-/

namespace OMA.R_mo_66311_R1_H1_R2

open Finset
open scoped BigOperators

/-- The block with a mandatory 1, now indexed by partitions of one less.
Every divisibility sum has an extra 1. This also handles every block
with just one divisibility-minimal part, by dilation. -/
def H1 : Prop :=
  ∀ n : ℕ, LinearIndependent ℂ (fun a μ : Nat.Partition n =>
    (a.parts.map fun j =>
      ((1 + (μ.parts.map fun r => if r ∣ j then r else 0).sum : ℕ) : ℂ)).prod)

/-- Blocks with at least two mutually incomparable minimal divisors. Their
mandatory copies have been removed from both row and column partitions. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), 2 ≤ S.card → (∀ r ∈ S, 0 < r) →
    (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r = s) →
    let A := {a : Nat.Partition n // ∀ j ∈ a.parts, ∃ r ∈ S, r ∣ j}
    LinearIndependent ℂ (fun a μ : A =>
      (a.val.parts.map fun j =>
        ((((S.val + μ.val.parts).map fun r => if r ∣ j then r else 0).sum : ℕ) : ℂ)).prod)

-- The rotation and transport argument is adapted from @lastguru-net,
-- proofs/mo-66311.R1.H2.lean (commit 8338b2fa).
lemma sum_count {α : Type} [Fintype α] [DecidableEq α] (s : Multiset α) :
    ∑ i : α, s.count i = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Multiset.card_cons, sum_add_distrib, ih]
    simp

private lemma sum_rep {β : Type} [Fintype β] [DecidableEq β] (w : β → ℕ)
    (v : β → ℕ) :
    (((Finset.univ : Finset ((Σ j : β, Fin (w j)))).val).bind fun x =>
      Multiset.replicate (v x.1) x).count = fun x => v x.1 := by
  funext x
  classical
  have e : (Multiset.bind (Finset.univ : Finset ((Σ j : β, Fin (w j)))).val fun y =>
      Multiset.replicate (v y.1) y).count x =
      ∑ y : (Σ j : β, Fin (w j)), (Multiset.replicate (v y.1) y).count x := by
    rw [Finset.sum, Multiset.count_bind]
  rw [e, Finset.sum_eq_single x]
  · simp
  · intro j hj hne
    simp [Multiset.count_replicate, hne]
  · simp

set_option maxHeartbeats 650000 in
private lemma fixed_counts {β : Type} [Fintype β] [DecidableEq β] (K : ℕ)
    (w : β → ℕ) (hw : ∀ j, 0 < w j) (hn : ∑ j : β, w j = K) :
    ∃ σ : Equiv.Perm (Fin K), ∀ d : ℕ, d ≤ K →
      ((Finset.univ : Finset (Sym (Fin K) d)).filter (fun s => Sym.map σ s = s)).card =
      ((Finset.univ : Finset (β → Fin (K+1))).filter
        (fun u => ∑ j : β, w j * (u j).val = d)).card := by
  classical
  let rot : Equiv.Perm ((Σ j : β, Fin (w j))) := Equiv.sigmaCongrRight fun j => finRotate (w j)
  let e : (Σ j : β, Fin (w j)) ≃ Fin K := Fintype.equivFinOfCardEq (by simpa using hn)
  refine ⟨e.permCongr rot, ?_⟩
  have cnt_const {d : ℕ} (s : Sym ((Σ j : β, Fin (w j))) d) (hs : Sym.map (rot) s = s)
      (j : β) (i : Fin (w j)) :
      s.1.count ⟨j,i⟩ = s.1.count ⟨j,⟨0,hw j⟩⟩ := by
    have step (x : (Σ j : β, Fin (w j))) : s.1.count (rot x) = s.1.count x := by
      conv_lhs => rw [← congrArg Subtype.val hs]
      exact Multiset.count_map_eq_count' (rot) s.1 (rot).injective x
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => rfl
    | succ i ih =>
      have hlt : i < w j := by omega
      specialize ih hlt
      have e : rot (⟨j,⟨i,hlt⟩⟩ : (Σ j : β, Fin (w j))) = ⟨j,⟨i+1,hi⟩⟩ := by
        change (⟨j,finRotate (w j) ⟨i,hlt⟩⟩ : (Σ j : β, Fin (w j))) = _
        have aux (n i : ℕ) (h : i+1 < n) :
            (finRotate n ⟨i, by omega⟩).val = i+1 := by
          cases n with
          | zero => omega
          | succ n => exact congrArg Fin.val (finRotate_of_lt (by omega))
        have ei := aux (w j) i hi
        congr 1
        exact Fin.ext ei
      rw [← e, step, ih]
  have equiv_fixed_transport {γ δ : Type} [Fintype γ] [Fintype δ]
      (e : γ ≃ δ) (p : Equiv.Perm γ) (d : ℕ) :
      {s : Sym γ d // Sym.map p s = s} ≃
        {s : Sym δ d // Sym.map (e.permCongr p) s = s} := by
    refine {
      toFun s := ⟨Sym.map e s.1, by
        rw [Sym.map_map, show (e.permCongr p : δ → δ) ∘ e = e ∘ p from by
          funext x; simp [Equiv.permCongr]]
        rw [← Sym.map_map, s.2]⟩
      invFun s := ⟨Sym.map e.symm s.1, by
        rw [Sym.map_map, show (p : γ → γ) ∘ e.symm = e.symm ∘ (e.permCongr p : δ → δ) from by
          funext x; simp [Equiv.permCongr]]
        rw [← Sym.map_map, s.2]⟩
      left_inv s := by ext1; simp [Sym.map_map]
      right_inv s := by ext1; simp [Sym.map_map] }
  intro d hd
  have E : {s : Sym ((Σ j : β, Fin (w j))) d // Sym.map rot s = s} ≃
      {u : β → Fin (K+1) // ∑ j : β, w j * (u j).val = d} := by
    let c (s : Sym ((Σ j : β, Fin (w j))) d) (j : β) := s.1.count (⟨j,⟨0,hw j⟩⟩ : (Σ j : β, Fin (w j)))
    let m (v : β → Fin (K+1)) : Multiset ((Σ j : β, Fin (w j))) :=
      (Finset.univ : Finset ((Σ j : β, Fin (w j)))).val.bind fun x => Multiset.replicate (v x.1).val x
    have cm (v) (x : (Σ j : β, Fin (w j))) : (m v).count x = (v x.1).val := congrFun (sum_rep w (fun j => (v j).val)) x
    have count_formula (v : β → ℕ) :
        ∑ x : (Σ j : β, Fin (w j)), v x.1 = ∑ j : β, w j * v j := by
      rw [Fintype.sum_sigma]
      simp
    refine {
      toFun := fun s => ⟨fun j => ⟨c s.1 j,
        (Multiset.count_le_card _ _).trans_lt (by change s.1.1.card < K+1; rw [s.1.2]; omega)⟩, ?_⟩
      invFun := fun v => ⟨⟨m v.1, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
    · change ∑ j : β, w j * c s.1 j = d
      rw [← count_formula]
      calc
        ∑ x : (Σ j : β, Fin (w j)), c s.1 x.1 = ∑ x : (Σ j : β, Fin (w j)), s.1.1.count x := by
          apply Finset.sum_congr rfl
          rintro ⟨j,i⟩ _
          exact (cnt_const s.1 s.2 j i).symm
        _ = d := (sum_count s.1.1).trans s.1.2
    · rw [← sum_count, show ∑ x : (Σ j : β, Fin (w j)), Multiset.count x (m v.1) =
          ∑ x : (Σ j : β, Fin (w j)), (v.1 x.1).val from Finset.sum_congr rfl (fun x _ => cm v.1 x),
          count_formula (fun j => (v.1 j).val)]
      exact v.2
    · apply Sym.coe_injective
      change Multiset.map (rot) (m v.1) = m v.1
      ext x
      obtain ⟨y,rfl⟩ := (rot).surjective x
      rw [Multiset.count_map_eq_count' _ _ (rot).injective, cm, cm]
      rfl
    · intro s
      apply Subtype.ext
      apply Sym.coe_injective
      change m _ = _
      ext x
      rcases x with ⟨j,i⟩
      rw [cm]
      exact (cnt_const s.1 s.2 j i).symm
    · intro v
      apply Subtype.ext
      funext j
      apply Fin.ext
      exact cm v.1 ⟨j,⟨0,hw j⟩⟩
  have F := (equiv_fixed_transport e rot d).symm.trans E
  simpa only [Fintype.card_subtype] using Fintype.card_congr F

-- Removing b copies of one cycle gives a bijection of bounded rows.
private lemma remove_copies {β : Type} [Fintype β] [DecidableEq β] (K : ℕ)
    (w : β → ℕ) (hw : ∀ j, 0 < w j) (i : β)
    (d b : ℕ) (hd : d ≤ K) (hb : w i * b ≤ d) :
    let A (t : ℕ) := (univ : Finset (β → Fin (K+1))).filter
      fun u => ∑ j : β, w j * (u j).val = t
    ((A d).filter fun u => b ≤ (u i).val).card = (A (d-w i*b)).card := by
  intro A
  let R (u : β → Fin (K+1)) := ∑ j ∈ (univ : Finset β).erase i, w j * (u j).val
  have mem (u) (t : ℕ) : u ∈ A t ↔ R u + w i * (u i).val = t := by
    simp only [A, mem_filter, mem_univ, true_and, R]
    rw [sum_erase_add _ _ (mem_univ i)]
  have unchanged (u : β → Fin (K+1)) (v : Fin (K+1)) :
      R (Function.update u i v) = R u := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have bound (u : β → Fin (K+1)) (hu : u ∈ A (d-w i*b)) : (u i).val+b < K+1 := by
    have hu' := (mem u _).mp hu
    have h₀ := Nat.le_mul_of_pos_left ((u i).val+b) (hw i)
    rw [mul_add] at h₀
    omega
  refine card_bij' (fun u _ => Function.update u i
    (⟨(u i).val-b,by have := (u i).isLt; omega⟩ : Fin (K+1)))
    (fun u hu => Function.update u i ⟨(u i).val+b, bound u hu⟩) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    rw [mem] at h₁ ⊢
    rw [unchanged,Function.update_self]
    change R u + w i * ((u i).val-b) = _
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (w i) h₂
    omega
  · intro u hu
    rw [mem] at hu
    rw [mem_filter, mem, unchanged, Function.update_self]
    change R u + w i * ((u i).val+b) = d ∧ b ≤ (u i).val+b
    rw [mul_add]
    omega
  · intro u hu
    have := (mem_filter.mp hu).2
    funext j
    by_cases hj : j = i
    · subst j
      apply Fin.ext
      simp [Nat.sub_add_cancel this]
    · simp [Function.update_of_ne hj]
  · intro u hu
    funext j
    by_cases hj : j = i
    · subst j
      apply Fin.ext
      simp
    · simp [Function.update_of_ne hj]

-- Each occurrence in a row of weight d contributes a distinct positive
-- multiple of its cycle length up to d.
private lemma marked_multiples (d a m : ℕ) (ha : 0 < a) (hm : a*m ≤ d) :
    ((Icc 1 d).filter fun j => a ∣ j ∧ j/a ≤ m).card = m := by
  conv_rhs => rw [← show (Icc 1 m).card = m by simp]
  symm
  apply card_bij (fun i _ => a*i)
  · intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, (Nat.mul_le_mul_left a hi₂).trans hm⟩,
      dvd_mul_right a i, by rwa [Nat.mul_div_cancel_left _ ha]⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left ha he
  · intro j hj
    obtain ⟨hj₁,hj₂,hj₃⟩ := mem_filter.mp hj
    refine ⟨j/a, mem_Icc.mpr ⟨?_,hj₃⟩, Nat.mul_div_cancel' hj₂⟩
    exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hj₁).1 hj₂) ha

private lemma newton_count {β : Type} [Fintype β] [DecidableEq β] (K : ℕ)
    (w : β → ℕ) (hw : ∀ j, 0 < w j) (d : ℕ) (hd : d ≤ K) :
    let A (t : ℕ) := (univ : Finset (β → Fin (K+1))).filter
      fun u => ∑ j : β, w j * (u j).val = t
    d * (A d).card = ∑ j ∈ Icc 1 d,
      (∑ i : β, if w i ∣ j then w i else 0) * (A (d-j)).card := by
  intro A
  have bound (u : β → Fin (K+1)) (hu : u ∈ A d) (i : β) : w i * (u i).val ≤ d := by
    exact (single_le_sum (f := fun j => w j * (u j).val) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans_eq (mem_filter.mp hu).2
  have line (i : β) : ∑ u ∈ A d, (u i).val =
      ∑ j ∈ Icc 1 d, if w i ∣ j then (A (d-j)).card else 0 := by
    calc
      _ = ∑ u ∈ A d, ∑ j ∈ Icc 1 d, if w i ∣ j ∧ j/(w i) ≤ (u i).val then 1 else 0 := by
        apply sum_congr rfl
        intro u hu
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact (marked_multiples _ _ _ (hw i) (bound u hu i)).symm
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        by_cases he : w i ∣ j
        · have hb : w i * (j/w i) ≤ d := (Nat.mul_div_cancel' he).trans_le (mem_Icc.mp hj).2
          have hm := remove_copies K w hw i d (j/w i) hd hb
          change ((A d).filter fun u => j/w i ≤ (u i).val).card = (A (d-w i*(j/w i))).card at hm
          rw [Nat.mul_div_cancel' he] at hm
          simp only [he, true_and, if_true]
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          exact hm
        · simp [he]
  calc
    d * (A d).card = ∑ u ∈ A d, ∑ i : β, w i * (u i).val := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun _ hu => (mem_filter.mp hu).2.symm
    _ = ∑ i : β, ∑ j ∈ Icc 1 d, (if w i ∣ j then w i else 0) * (A (d-j)).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← mul_sum, line i, mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases h : w i ∣ j <;> simp [h]
    _ = _ := by simp_rw [sum_mul]; rw [sum_comm]

-- The homogeneous span is the same in the h and p coordinates.
private lemma change_basis (k : ℕ) (p h : ℕ → Nat.Partition k → ℂ)
    (h₀ : h 0 = 1)
    (hn : ∀ d : ℕ, d ≤ k → (d : ℂ) • h d =
      ∑ j ∈ Icc 1 d, p j * h (d-j))
    (hp : LinearIndependent ℂ (fun a : Nat.Partition k => (a.parts.map p).prod)) :
    LinearIndependent ℂ (fun a : Nat.Partition k => (a.parts.map h).prod) := by
  classical
  let V := Submodule.span ℂ (Set.range fun a : Nat.Partition k => (a.parts.map h).prod)
  have aux (a b : Multiset ℕ) (ha : ∀ i ∈ a, 0 < i)
      (hb : ∀ i ∈ b, 0 < i) (hs : a.sum + b.sum = k) :
      (a.map p).prod * (b.map h).prod ∈ V := by
    induction he : a.sum using Nat.strong_induction_on generalizing a b with
    | h n ih =>
      cases a using Multiset.induction_on with
      | empty =>
        have hb' : b.sum = k := by simpa using hs
        simp only [Multiset.map_zero, Multiset.prod_zero, one_mul]
        exact Submodule.subset_span ⟨⟨b,fun h => hb _ h,hb'⟩,rfl⟩
      | cons d a _ =>
        have hd := ha d (by simp)
        have ha' : ∀ i ∈ a, 0 < i := fun i hi => ha i (Multiset.mem_cons_of_mem hi)
        rw [Multiset.sum_cons] at hs
        have eq := hn d (by omega)
        rw [← sum_erase_add _ _ (show d ∈ Icc 1 d from mem_Icc.mpr ⟨hd,le_rfl⟩), Nat.sub_self, h₀, mul_one] at eq
        have eh : p d = (d : ℂ) • h d -
            ∑ j ∈ (Icc 1 d).erase d, p j * h (d-j) := by rw [eq, add_sub_cancel_left]
        rw [Multiset.map_cons, Multiset.prod_cons, eh, sub_mul, sub_mul]
        apply V.sub_mem
        · rw [smul_mul_assoc, smul_mul_assoc, mul_comm (h d), mul_assoc]
          apply V.smul_mem
          have ht := ih a.sum (by rw [Multiset.sum_cons] at he; omega) a (d ::ₘ b) ha'
            (by simpa using And.intro hd hb) (by rw [Multiset.sum_cons]; omega) rfl
          simpa using ht
        · rw [sum_mul, sum_mul]
          apply V.sum_mem
          intro j hj
          obtain ⟨hne,hj'⟩ := mem_erase.mp hj
          obtain ⟨hpos,hle⟩ := mem_Icc.mp hj'
          have ht := ih (j ::ₘ a).sum (by simp only [Multiset.sum_cons] at he ⊢; omega) (j ::ₘ a) ((d-j) ::ₘ b)
            (by simpa using And.intro (show 0 < j from hpos) ha')
            (by simpa using And.intro (show 0 < d-j by omega) hb)
            (by simp only [Multiset.sum_cons]; omega) rfl
          simp only [Multiset.map_cons, Multiset.prod_cons] at ht
          convert ht using 1
          ring
  apply linearIndependent_of_top_le_span_of_card_le_finrank _ (by rw [Module.finrank_pi])
  rw [← hp.span_eq_top_of_card_eq_finrank (Module.finrank_pi ℂ).symm]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  have ht := aux a.parts 0 (fun _ hi => a.parts_pos hi) (by simp) (by simp [a.parts_sum])
  simpa [V] using ht

private lemma coordinate {α : Type} (p : ℕ → α → ℂ) (s : Multiset ℕ) (x : α) :
    (s.map p).prod x = (s.map (fun d => p d x)).prod := by
  let f := Pi.evalMonoidHom (fun _ : α => ℂ) x
  change f ((s.map p).prod) = _
  rw [MonoidHom.map_multiset_prod,Multiset.map_map]
  rfl

private theorem to_powers (hr : ∀ k : ℕ, LinearIndependent ℂ
    (fun a μ : Nat.Partition k =>
      (a.parts.map (fun j => (((μ.parts.map fun r => if r ∣ j then r else 0).sum : ℕ) : ℂ))).prod)) :
    OMA.R_mo_66311_R1.H1 := by
  classical
  intro k
  let P (j : ℕ) (μ : Nat.Partition k) : ℕ :=
    (μ.parts.map fun r => if r ∣ j then r else 0).sum
  let H (d : ℕ) (σ : Equiv.Perm (Fin k)) : ℕ :=
    ((univ : Finset (Sym (Fin k) d)).filter fun s => Sym.map σ s = s).card
  have choose_perm (μ : Nat.Partition k) : ∃ σ : Equiv.Perm (Fin k),
      ∀ d : ℕ, d ≤ k → d * H d σ = ∑ j ∈ Icc 1 d, P j μ * H (d-j) σ := by
    let l := μ.parts.sort (· ≥ ·)
    let w := l.get
    have hw : ∀ i, 0 < w i := fun i =>
      μ.parts_pos (by
        have eq : (l : Multiset ℕ) = μ.parts := by simp [l]
        rw [← eq]
        exact List.get_mem l i)
    have hsum : ∑ i, w i = k := by
      rw [← List.sum_ofFn]
      dsimp [w]
      rw [List.ofFn_get, ← Multiset.sum_coe]
      simp [l, μ.parts_sum]
    obtain ⟨σ,hσ⟩ := fixed_counts k w hw hsum
    refine ⟨σ, fun d hd => ?_⟩
    have hp (j : ℕ) : P j μ = ∑ i, if w i ∣ j then w i else 0 := by
      have ex : μ.parts = (univ : Finset (Fin l.length)).val.map w := by
        simpa [l,w] using OMA.R_mo_66311_R1.list_coe_eq_univ_map_get l
      unfold P
      rw [ex, Multiset.map_map]
      rfl
    unfold H
    rw [hσ d hd,newton_count k w hw d hd]
    apply sum_congr rfl
    intro j _
    rw [hp,hσ (d-j) ((Nat.sub_le _ _).trans hd)]
  choose σ hσ using choose_perm
  let p := fun d μ => (P d μ : ℂ)
  let h := fun d μ => (H d (σ μ) : ℂ)
  have hp : LinearIndependent ℂ (fun a : Nat.Partition k => (a.parts.map p).prod) := by
    convert hr k using 1
    funext a μ
    exact coordinate p a.parts μ
  have hz : h 0 = 1 := by
    funext μ
    have he := OMA.R_mo_66311_R1.symmetricPowerCharacter_zero (σ μ)
    unfold OMA.S_mo_66311.symmetricPowerCharacter at he
    simp only [lt_irrefl, ↓reduceIte, Int.toNat_zero] at he
    change (H 0 (σ μ) : ℂ) = 1
    unfold H
    exact_mod_cast he
  have hn (d : ℕ) (hd : d ≤ k) :
      (d : ℂ) • h d = ∑ j ∈ Icc 1 d, p j * h (d-j) := by
    funext μ
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.mul_apply, p, h]
    exact_mod_cast hσ μ d hd
  apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ σ)
  convert change_basis k p h hz hn hp using 1
  funext a μ
  exact (coordinate h a.parts μ).symm

private theorem dilate (h₁ : H1) (n s : ℕ) (hs : 0 < s) :
    let S : Finset ℕ := {s}
    let A := {a : Nat.Partition n // ∀ j ∈ a.parts, ∃ r ∈ S, r ∣ j}
    LinearIndependent ℂ (fun a μ : A =>
      (a.val.parts.map fun j =>
        ((((S.val + μ.val.parts).map fun r => if r ∣ j then r else 0).sum : ℕ) : ℂ)).prod) := by
  classical
  intro S A
  by_cases hn : Nonempty A
  swap
  · have : IsEmpty A := not_nonempty_iff.mp hn
    exact linearIndependent_empty_type
  let m := n / s
  have divsum (a : A) :
      ∃ b : Nat.Partition m, a.val.parts = b.parts.map (s * ·) := by
    have dv : ∀ j ∈ a.val.parts, s ∣ j := by simpa [S] using a.property
    let B := a.val.parts.map (· / s)
    have he : a.val.parts = B.map (s * ·) := by
      unfold B
      rw [Multiset.map_map]
      exact ((Multiset.map_congr rfl fun j hj => Nat.mul_div_cancel' (dv j hj)).trans
        (Multiset.map_id' _)).symm
    have hp : ∀ j ∈ B, 0 < j := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hj
      exact Nat.div_pos (Nat.le_of_dvd (a.val.parts_pos hi) (dv i hi)) hs
    have ht : n = s*B.sum := by
      rw [← a.val.parts_sum, he, Multiset.sum_map_mul_left, Multiset.map_id']
    refine ⟨⟨B,fun hj => hp _ hj,?_⟩,he⟩
    rw [show m = n / s from rfl, ht, Nat.mul_div_cancel_left _ hs]
  choose div hdiv using divsum
  have inj : Function.Injective div := by
    intro a b he
    exact Subtype.ext (Nat.Partition.ext ((hdiv a).trans (by rw [he,← hdiv b])))
  have hm : s*m = n := by
    obtain ⟨a⟩ := hn
    have hr := congrArg Multiset.sum (hdiv a)
    rwa [a.val.parts_sum, Multiset.sum_map_mul_left, Multiset.map_id',
      (div a).parts_sum, eq_comm] at hr
  have full : Function.Surjective div := by
    intro b
    have hp : ∀ i ∈ b.parts.map (s * ·), 0 < i := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
      exact Nat.mul_pos hs (b.parts_pos hj)
    let a : A := ⟨⟨b.parts.map (s * ·),fun hi => hp _ hi, by
      rw [Multiset.sum_map_mul_left,Multiset.map_id', b.parts_sum,hm]⟩, by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
        exact ⟨s,by simp [S],dvd_mul_right _ _⟩⟩
    refine ⟨a, Nat.Partition.ext ?_⟩
    exact Multiset.map_injective (fun _ _ he => Nat.eq_of_mul_eq_mul_left hs he) (hdiv a).symm
  let f (a b : Nat.Partition m) :=
    (a.parts.map fun j => ((1+(b.parts.map fun r => if r ∣ j then r else 0).sum : ℕ) : ℂ)).prod
  have hi : LinearIndependent ℂ (fun a b : A => f (div a) (div b)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    apply Fintype.linearIndependent_iff.mp ((h₁ m).comp div inj) g
    funext b
    obtain ⟨u,rfl⟩ := full b
    have he := congrFun hg u
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Function.comp_apply,f] using he
  let c (a : A) : ℂˣ := Units.mk0 ((s : ℂ)^(div a).parts.card) (pow_ne_zero _ (by exact_mod_cast hs.ne'))
  convert hi.units_smul c using 1
  funext a b
  change _ = (s : ℂ)^(div a).parts.card * f (div a) (div b)
  rw [hdiv a, hdiv b, Multiset.map_map]
  have hw (j : ℕ) :
      (((S.val + (div b).parts.map (s * ·)).map fun r => if r ∣ s*j then r else 0).sum : ℕ) =
        s * (1 + ((div b).parts.map fun r => if r ∣ j then r else 0).sum) := by
    change (({s} + (div b).parts.map (s * ·) : Multiset ℕ).map _).sum = _
    rw [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton,
      if_pos (dvd_mul_right s j), Multiset.map_map, mul_add, mul_one]
    congr 1
    rw [← Multiset.sum_map_mul_left]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro x _
    simp only [Function.comp_apply,Nat.mul_dvd_mul_iff_left hs]
    split <;> simp
  simp only [Function.comp_apply,hw, Nat.cast_mul,Multiset.prod_map_mul,
    Multiset.map_const', Multiset.prod_replicate,f]

private theorem primitives {k : ℕ} (a : Nat.Partition k) :
    ∃ S : Finset ℕ, S.val ≤ a.parts ∧ (∀ r ∈ S, 0 < r) ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r = s) ∧
      (∀ j ∈ a.parts, ∃ r ∈ S, r ∣ j) := by
  classical
  let S := a.parts.toFinset.filter fun x => ∀ y ∈ a.parts, y ∣ x → y = x
  have sub (x : ℕ) (hx : x ∈ S) : x ∈ a.parts :=
    Multiset.mem_toFinset.mp (mem_filter.mp hx).1
  refine ⟨S, ?_, fun _ hx => a.parts_pos (sub _ hx), ?_, ?_⟩
  · apply Multiset.le_iff_count.mpr
    intro x
    by_cases hx : x ∈ S.val
    · exact (Multiset.nodup_iff_count_le_one.mp S.nodup x).trans
        (Multiset.count_pos.mpr (sub x hx))
    · rw [Multiset.count_eq_zero_of_notMem hx]
      exact Nat.zero_le _
  · intro r hr s hs h
    exact (mem_filter.mp hs).2 r (sub r hr) h
  · intro j hj
    let T := a.parts.toFinset.filter (· ∣ j)
    have ht : T.Nonempty := ⟨j,mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hj,dvd_refl _⟩⟩
    let r := T.min' ht
    obtain ⟨hr,hd⟩ := mem_filter.mp (T.min'_mem ht)
    refine ⟨r, mem_filter.mpr ⟨hr,?_⟩,hd⟩
    intro z hz hzr
    exact le_antisymm (Nat.le_of_dvd (a.parts_pos (Multiset.mem_toFinset.mp hr)) hzr)
      (T.min'_le z (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz,hzr.trans hd⟩))

private lemma pos_sum (m : Multiset ℕ) (j r : ℕ) (hr : r ∈ m) (hp : 0 < r) (hd : r ∣ j) :
    (((m.map fun x => if x ∣ j then x else 0).sum : ℕ) : ℂ) ≠ 0 := by
  have mem : r ∈ m.map (fun x => if x ∣ j then x else 0) :=
    Multiset.mem_map.mpr ⟨r,hr,if_pos hd⟩
  exact_mod_cast (hp.trans_le (Multiset.le_sum_of_mem mem)).ne'

private lemma nonzero_entry (a b : Multiset ℕ)
    (h : (a.map fun j => (((b.map fun x => if x ∣ j then x else 0).sum : ℕ) : ℂ)).prod ≠ 0) :
    ∀ j ∈ a, ∃ r ∈ b, r ∣ j := by
  intro j hj
  by_contra! hn
  apply h
  apply Multiset.prod_eq_zero_iff.mpr
  refine Multiset.mem_map.mpr ⟨j,hj,?_⟩
  have eq : (b.map fun x => if x ∣ j then x else 0).sum = 0 := by
    apply Multiset.sum_eq_zero_iff.mpr
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    exact if_neg (hn x hx)
  rw [eq,Nat.cast_zero]

private lemma cover_unique (S : Finset ℕ) (m : Multiset ℕ)
    (ha : ∀ r ∈ S, ∀ s ∈ S, r ∣ s → r = s)
    (hb : ∀ j ∈ m, ∃ r ∈ S, r ∣ j)
    (hc : ∀ r ∈ S, ∃ j ∈ m, j ∣ r) : S.val ≤ m := by
  apply Multiset.le_iff_count.mpr
  intro r
  by_cases hr : r ∈ S.val
  · obtain ⟨j,hj,hd⟩ := hc r hr
    obtain ⟨s,hs,hsj⟩ := hb j hj
    have eq := ha s hs r hr (hsj.trans hd)
    subst s
    have h := Nat.dvd_antisymm hd hsj
    exact (Multiset.nodup_iff_count_le_one.mp S.nodup r).trans
      (Multiset.count_pos.mpr (h ▸ hj))
  · rw [Multiset.count_eq_zero_of_notMem hr]
    exact Nat.zero_le _

private theorem blocks (h₁ : H1) (h₂ : H2) (n : ℕ) (S : Finset ℕ)
    (hp : ∀ r ∈ S, 0 < r) (ha : ∀ r ∈ S, ∀ s ∈ S, r ∣ s → r = s) :
    let A := {a : Nat.Partition n // ∀ j ∈ a.parts, ∃ r ∈ S, r ∣ j}
    LinearIndependent ℂ (fun a μ : A =>
      (a.val.parts.map fun j =>
        ((((S.val + μ.val.parts).map fun r => if r ∣ j then r else 0).sum : ℕ) : ℂ)).prod) := by
  by_cases hm : 2 ≤ S.card
  · exact h₂ n S hm hp ha
  by_cases he : S.card = 1
  · obtain ⟨s,rfl⟩ := card_eq_one.mp he
    exact dilate h₁ n s (hp s (mem_singleton_self _))
  have hs : S = ∅ := card_eq_zero.mp (by omega)
  subst S
  intro A
  classical
  have empty (a : A) : a.val.parts = 0 := by
    have H := a.property
    ext x
    exact Multiset.count_eq_zero_of_notMem (by intro hx; simpa using H x hx)
  have heq (a b : A) : a = b :=
    Subtype.ext (Nat.Partition.ext ((empty a).trans (empty b).symm))
  apply Fintype.linearIndependent_iff.mpr
  intro g h a
  rw [sum_eq_single a] at h
  · have H := congrFun h a
    simpa [empty a] using H
  · intro j _ hj
    exact (hj (heq j a)).elim
  · simp

-- Pick a nonzero coefficient whose set of multiples is minimal. Only
-- members of the same block can survive evaluation at this block.
set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_mo_66311_R1.H1 := by
  classical
  intro h₁ h₂
  apply to_powers
  intro k
  let P (a b : Multiset ℕ) := (a.map fun j =>
    (((b.map fun r => if r ∣ j then r else 0).sum : ℕ) : ℂ)).prod
  let up (a : Nat.Partition k) := (Icc 1 k).filter (fun j => ∃ r ∈ a.parts, r ∣ j)
  have upmem (a : Nat.Partition k) (j : ℕ) (hj : j ∈ a.parts) : j ∈ up a :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨a.parts_pos hj,
      (Multiset.le_sum_of_mem hj).trans_eq a.parts_sum⟩,j,hj,dvd_refl _⟩
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  by_contra! hbad
  obtain ⟨a,ha⟩ := hbad
  let U := univ.filter (fun x => g x ≠ 0)
  obtain ⟨u,hu,hmin⟩ := U.exists_min_image (fun x => (up x).card)
    ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨S,hsub,hpos,hanti,hcov⟩ := primitives u
  let n := k - S.val.sum
  have hk : S.val.sum + n = k := by
    obtain ⟨v,hv⟩ := Multiset.le_iff_exists_add.mp hsub
    have h := u.parts_sum
    rw [hv,Multiset.sum_add] at h
    unfold n
    omega
  let A := {a : Nat.Partition n // ∀ j ∈ a.parts, ∃ r ∈ S, r ∣ j}
  let lift (a : A) : Nat.Partition k :=
    ⟨S.val + a.val.parts, fun hj => (Multiset.mem_add.mp hj).elim
      (hpos _) (fun h => a.val.parts_pos h), by rw [Multiset.sum_add,a.val.parts_sum,hk]⟩
  have inj : Function.Injective lift := by
    intro x y he
    exact Subtype.ext (Nat.Partition.ext (add_left_cancel (congrArg Nat.Partition.parts he)))
  have cover (b : A) : ∀ j ∈ (lift b).parts, ∃ r ∈ S, r ∣ j := by
    intro j hj
    rcases Multiset.mem_add.mp hj with h|h
    · exact ⟨j,h,dvd_refl _⟩
    · exact b.property j h
  have range_of (x : Nat.Partition k) (hx : up x = up u) : x ∈ Set.range lift := by
    have cov : ∀ j ∈ x.parts, ∃ r ∈ S, r ∣ j := by
      intro j hj
      have hm := upmem x j hj
      rw [hx] at hm
      obtain ⟨r,hr,hd⟩ := (mem_filter.mp hm).2
      obtain ⟨s,hs,hsr⟩ := hcov r hr
      exact ⟨s,hs,hsr.trans hd⟩
    have sm : S.val ≤ x.parts := by
      apply cover_unique S x.parts hanti cov
      intro r hr
      have hm := upmem u r (Multiset.mem_of_le hsub hr)
      rw [← hx] at hm
      exact (mem_filter.mp hm).2
    obtain ⟨v,hv⟩ := Multiset.le_iff_exists_add.mp sm
    have mem (j : ℕ) (hj : j ∈ v) : j ∈ x.parts := by
      rw [hv]; exact Multiset.mem_add.mpr (Or.inr hj)
    have hsum : v.sum = n := by
      have h := x.parts_sum
      rw [hv, Multiset.sum_add] at h
      omega
    exact ⟨⟨⟨v,fun hj => x.parts_pos (mem _ hj),hsum⟩,
      fun j hj => cov j (mem _ hj)⟩, Nat.Partition.ext hv.symm⟩
  have outside (b : A) (x : Nat.Partition k) (hx : x ∉ Set.range lift) :
      g x * P x.parts (lift b).parts = 0 := by
    by_contra hn
    obtain ⟨gx,pe⟩ := not_or.mp (mt mul_eq_zero.mpr hn)
    apply hx
    apply range_of
    apply eq_of_subset_of_card_le _ (hmin x (mem_filter.mpr ⟨mem_univ _,gx⟩))
    intro j hj
    obtain ⟨hj',r,hr,hd⟩ := mem_filter.mp hj
    obtain ⟨s,hs,hsr⟩ := nonzero_entry _ _ pe r hr
    obtain ⟨t,ht,hts⟩ := cover b s hs
    exact mem_filter.mpr ⟨hj',t, Multiset.mem_of_le hsub ht, hts.trans (hsr.trans hd)⟩
  have relation : ∑ a : A, g (lift a) • (fun b : A => P a.val.parts (lift b).parts) = 0 := by
    funext b
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have hn : P S.val (lift b).parts ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro he
      obtain ⟨j,hj,hzero⟩ := Multiset.mem_map.mp he
      exact pos_sum (lift b).parts j j (Multiset.mem_add.mpr (Or.inl hj)) (hpos j hj) (dvd_refl _) hzero
    apply mul_right_cancel₀ hn
    rw [zero_mul,sum_mul]
    have eq := congrFun hg (lift b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at eq
    refine Eq.trans (Fintype.sum_of_injective lift inj _
      (fun x => g x * P x.parts (lift b).parts) (outside b) ?_) eq
    intro a
    change _ = g (lift a) * P (S.val + a.val.parts) (lift b).parts
    unfold P
    rw [Multiset.map_add, Multiset.prod_add]
    ring
  obtain ⟨x,hx⟩ := range_of u rfl
  have hzero := Fintype.linearIndependent_iff.mp
    (blocks h₁ h₂ n S hpos hanti) (fun a => g (lift a)) relation x
  exact (mem_filter.mp hu).2 (hx ▸ hzero)

end OMA.R_mo_66311_R1_H1_R2
