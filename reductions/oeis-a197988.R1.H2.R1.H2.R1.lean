import OMAReductions.R_oeis_a197988_R1_H2_R1
import Mathlib
/-!
# A197988, step `R1.H2.R1.H2`: the reflection count from the one-pentagon classification and two symmetric counts

`OMA.R_oeis_a197988_R1_H2_R1.H2` is the generating function of `count n (swap 0 1)`, the number of marked
three-pentagon patches with boundary `boundary n` fixed by a reflection. This reduction proves it from:

* `H1`: a rooted patch with one pentagon and sides `[a, b, c, d, e]` exists iff
  `c + d ≥ a`, `d + e ≥ b`, `e + a ≥ c`, `a + b ≥ d`, `b + c ≥ e`, and it is then unique;
* `H3`: the flat (pentagon-free) count: one rooted patch with sides `[a..f]` iff `a + b = d + e` and
  `b + c = e + f`, none otherwise (proved in the merged-pending reduction of `R1.H1.R1.H2`; kept as a
  hypothesis here only to respect the 512 KiB limit);
* `H2`: the reflection-symmetric rooted two-pentagon patches number `b / 2 + [3 ∤ b]` for sides `[b, b, 0, b]`
  (reflection `refl0`, axis through the side of length 0) and `2a` for sides `[a, a, 2a, 2a]` (`refl1`).

Proved here: the identification of `count n (swap 0 1)` with the reflection-fixed rooted
rim-pentagon patches (orbit description from the `R1.H3` proof), how the reflection moves rim positions,
that promotion at a position on the mirror axis commutes with the reflection, inclusion–exclusion over the
mirror orbits of rim positions (a set of two or three rim positions determines at most one patch, which is then
symmetric), the closed form `n - [3 ∣ n] + [2 ∣ n](n - 1)` and the power series identity.
The hypotheses were checked by an independent brute-force enumeration of patches.

Source of the reused machinery: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean
(credit @GusEllerm), with declarations not needed here removed.
-/
-- Problem: oeis-a197988.R1.H3
-- Credit: @GusEllerm
namespace NanoPatch
open Equiv
private structure MapData where
  size : ℕ
  flip : Equiv.Perm (Fin size)
  turn : Equiv.Perm (Fin size)
  root : Fin size
private def orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (r.SameCycle d)
private def orbits {k : ℕ} (r : Equiv.Perm (Fin k)) : Finset (Finset (Fin k)) :=
  Finset.univ.image (orbit r)
private def face (M : MapData) := M.turn * M.flip
private def outside (M : MapData) := orbit (face M) M.root
private def inside (M : MapData) := (orbits (face M)).erase (outside M)
private def degree (M : MapData) (d : Fin M.size) := (orbit M.turn d).card
private def adjacent (M : MapData) (d e : Fin M.size) : Prop :=
  M.turn.SameCycle d e ∨ M.flip d = e
private def avoiding (M : MapData) (v d e : Fin M.size) : Prop :=
  ¬ M.turn.SameCycle v d ∧ ¬ M.turn.SameCycle v e ∧ adjacent M d e
private def side (s : ℕ) : List ℕ := 2 :: (List.replicate s [2, 3]).flatten
private def boundaryWord (M : MapData) (d : Fin M.size) : List ℕ :=
  (List.range (outside M).card).map fun j => degree M (((face M) ^ j) d)
private def IsPatch (word : List ℕ) (M : MapData) : Prop :=
  (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
  (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
  (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
  (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
  3 ≤ (orbits M.turn).card ∧
  (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
    Relation.ReflTransGen (avoiding M v) d e) ∧
  (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
  (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
  (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
  (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
  ((inside M).filter (fun F => F.card = 5)).card = 3 ∧
  (∃ d ∈ outside M, ∃ F ∈ inside M, F.card = 5 ∧ M.flip d ∈ F) ∧
  (∃ d ∈ outside M, boundaryWord M d = word ∨ boundaryWord M d = word.reverse)
private def _z54 (M N : MapData) : Prop :=
  ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d) = N.flip (h d)) ∧
    (((∀ d, h (M.turn d) = N.turn (h d)) ∧ (face N).SameCycle (h M.root) N.root) ∨
     ((∀ d, h (M.turn d) = N.turn.symm (h d)) ∧
       (face N).SameCycle (N.flip (h M.root)) N.root))
private def Classes (word : List ℕ) := Quot (fun P Q : {M : MapData // IsPatch word M} =>
  _z54 P.val Q.val)
private def _z0 (sides : List ℕ) : List ℕ :=
  (sides.map side).flatten
private def HasRimPent (M : MapData) : Prop :=
  ∃ d ∈ outside M, ∃ F ∈ inside M, F.card = 5 ∧ M.flip d ∈ F
private def MarkedIso (M N : MapData) : Prop :=
  ∃ h : Fin M.size ≃ Fin N.size,
    (∀ d, h (M.flip d) = N.flip (h d)) ∧
    (∀ d, h (M.turn d) = N.turn (h d)) ∧
    h M.root = N.root
section Orbits
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
private noncomputable def porbit (r : Equiv.Perm α) (d : α) : Finset α := by
  classical exact Finset.univ.filter (r.SameCycle d)
private noncomputable def porbits (r : Equiv.Perm α) : Finset (Finset α) := by
  classical exact Finset.univ.image (porbit r)
@[simp] lemma mem_porbit {r : Equiv.Perm α} {d x : α} :
    x ∈ porbit r d ↔ r.SameCycle d x := by
  classical simp [porbit]
lemma _z11 (r : Equiv.Perm α) (d : α) : d ∈ porbit r d := by
  simp [Equiv.Perm.SameCycle.rfl]
lemma _z242 (r : Equiv.Perm α) (d : α) : (porbit r d).Nonempty :=
  ⟨d, _z11 r d⟩
lemma _z89 (r : Equiv.Perm α) (d : α) : 0 < (porbit r d).card :=
  Finset.card_pos.mpr (_z242 r d)
lemma _z21 (r : Equiv.Perm α) (d : α) : porbit r d ∈ porbits r := by
  classical exact Finset.mem_image_of_mem _ (Finset.mem_univ d)
lemma _z6 {r : Equiv.Perm α} {d e : α} (h : r.SameCycle d e) :
    porbit r d = porbit r e := by
  ext x
  simp only [mem_porbit]
  exact ⟨h.symm.trans, h.trans⟩
lemma porbit_eq_iff {r : Equiv.Perm α} {d e : α} :
    porbit r d = porbit r e ↔ r.SameCycle d e := by
  constructor
  · intro h
    have he : e ∈ porbit r d := h ▸ _z11 r e
    exact mem_porbit.mp he
  · exact _z6
lemma _z174 (r : Equiv.Perm α) (d e : α) :
    porbit r d = porbit r e ∨ Disjoint (porbit r d) (porbit r e) := by
  by_cases h : r.SameCycle d e
  · exact Or.inl (_z6 h)
  · right
    rw [Finset.disjoint_left]
    intro x hxd hxe
    exact h ((mem_porbit.mp hxd).trans (mem_porbit.mp hxe).symm)
lemma _z98 (r : Equiv.Perm α) :
    (porbits r : Set (Finset α)).PairwiseDisjoint id := by
  classical
  intro s hs t ht hne
  rcases Finset.mem_image.mp hs with ⟨d, _, rfl⟩
  rcases Finset.mem_image.mp ht with ⟨e, _, rfl⟩
  exact (_z174 r d e).resolve_left hne
lemma _z110 (r : Equiv.Perm α) :
    ∑ O ∈ porbits r, O.card = Fintype.card α := by
  classical
  have hbi : (porbits r).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨porbit r x, _z21 r x, _z11 r x⟩
  have h := Finset.card_biUnion (_z98 r)
  rw [hbi, Finset.card_univ] at h
  exact h.symm
lemma _z46 (r : Equiv.Perm α) (d : α) : porbit r (r d) = porbit r d := by
  ext x
  simp
lemma _z142 (r : Equiv.Perm α) (d : α) : porbit r⁻¹ d = porbit r d := by
  ext x
  simp
lemma _z259 (r : Equiv.Perm α) : porbits r⁻¹ = porbits r := by
  classical
  ext s
  simp [porbits, _z142]
lemma _z42 (r : Equiv.Perm α) (d : α) :
    r.IsCycleOn (porbit r d : Set α) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, mem_porbit] at hx ⊢
    simpa using hx
  · intro x _ y _ hxy
    exact r.injective hxy
  · intro y hy
    simp only [Finset.mem_coe, mem_porbit] at hy
    refine ⟨r⁻¹ y, ?_, by simp⟩
    simp only [Finset.mem_coe, mem_porbit]
    simpa [Equiv.Perm.coe_inv] using hy
  · intro x hx y hy
    simp only [Finset.mem_coe, mem_porbit] at hx hy
    exact hx.symm.trans hy
lemma _z13 (r : Equiv.Perm α) (d : α) :
    (r ^ (porbit r d).card) d = d :=
  (_z42 r d).pow_card_apply (_z11 r d)
lemma _z8 (r : Equiv.Perm α) (d : α) {m n : ℕ} :
    (r ^ m) d = (r ^ n) d ↔ m ≡ n [MOD (porbit r d).card] :=
  (_z42 r d).pow_apply_eq_pow_apply (_z11 r d)
lemma _z40 (r : Equiv.Perm α) (d : α) {n : ℕ} :
    (r ^ n) d = d ↔ (porbit r d).card ∣ n :=
  (_z42 r d).pow_apply_eq (_z11 r d)
lemma _z22 (r : Equiv.Perm α) {d e : α} (h : r.SameCycle d e) :
    ∃ n < (porbit r d).card, (r ^ n) d = e :=
  (_z42 r d).exists_pow_eq (_z11 r d) (mem_porbit.mpr h)
lemma _z200 {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    porbit r d = orbit r d := by
  ext x
  simp [orbit]
lemma _z220 {k : ℕ} (r : Equiv.Perm (Fin k)) :
    porbits r = orbits r := by
  classical
  ext s
  simp [porbits, orbits, _z200]
end Orbits
section MapComm
variable {α β : Type*}
lemma _z30 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) : ∀ n : ℕ, ∀ d, e ((r ^ n) d) = (s ^ n) (e d) := by
  intro n
  induction n with
  | zero => intro d; simp
  | succ n ih =>
    intro d
    rw [pow_succ', Equiv.Perm.mul_apply, h, ih, pow_succ', Equiv.Perm.mul_apply]
lemma _z201 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (d : α) : e (r⁻¹ d) = s⁻¹ (e d) := by
  apply s.injective
  rw [← h, Equiv.Perm.coe_inv, Equiv.Perm.coe_inv, r.apply_symm_apply, s.apply_symm_apply]
lemma _z144 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (n : ℤ) (d : α) : e ((r ^ n) d) = (s ^ n) (e d) := by
  cases n with
  | ofNat m =>
    simpa using _z30 e r s h m d
  | negSucc m =>
    simp only [zpow_negSucc]
    have hinv : ∀ x, e (r⁻¹ x) = s⁻¹ (e x) := _z201 e r s h
    simpa [inv_pow] using _z30 e r⁻¹ s⁻¹ hinv (m + 1) d
lemma _z23 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (x y : α) :
    r.SameCycle x y ↔ s.SameCycle (e x) (e y) := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, (_z144 e r s h n x).symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, e.injective ?_⟩
    rw [_z144 e r s h n x, hn]
end MapComm
section OrbitsMap
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
lemma _z124 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (d : α) :
    (porbit r d).map e.toEmbedding = porbit s (e d) := by
  ext y
  simp only [Finset.mem_map, mem_porbit, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (_z23 e r s h d x).mp hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    exact (_z23 e r s h d (e.symm y)).mpr (by simpa using hy)
lemma _z64 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (d : α) :
    (porbit r d).card = (porbit s (e d)).card := by
  rw [← _z124 e r s h d, Finset.card_map]
lemma _z94 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) :
    (porbits r).card = (porbits s).card := by
  classical
  have himg : (porbits r).image (fun O => O.map e.toEmbedding) = porbits s := by
    ext T
    simp only [Finset.mem_image, porbits, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨e d, (_z124 e r s h d).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨porbit r (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
      rw [_z124 e r s h (e.symm y), e.apply_symm_apply]
  rw [← himg]
  symm
  apply Finset.card_image_of_injective
  intro A B hAB
  ext x
  have hx := Finset.ext_iff.mp hAB (e x)
  simpa using hx
lemma _z273 {f : Equiv.Perm α} (hf : ∀ d, f (f d) = d ∧ f d ≠ d) (d : α) :
    porbit f d = {d, f d} := by
  have hsq : f * f = 1 := by
    ext x
    exact (hf x).1
  have hinv : f⁻¹ = f := inv_eq_of_mul_eq_one_right hsq
  ext x
  simp only [mem_porbit, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
    have hpow : ∀ k : ℕ, (f ^ k) d = d ∨ (f ^ k) d = f d := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with hk | hk
        · right; rw [hk]
        · left; rw [hk, (hf d).1]
    exact hpow n
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.rfl
    · exact ⟨1, by simp⟩
lemma _z239 {f : Equiv.Perm α} (hf : ∀ d, f (f d) = d ∧ f d ≠ d) (d : α) :
    (porbit f d).card = 2 := by
  rw [_z273 hf d, Finset.card_pair (hf d).2.symm]
lemma _z166 {f : Equiv.Perm α} (hf : ∀ d, f (f d) = d ∧ f d ≠ d) :
    2 * (porbits f).card = Fintype.card α := by
  have hsum := _z110 f
  have hconst : ∀ O ∈ porbits f, O.card = 2 := by
    classical
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨d, _, rfl⟩
    exact _z239 hf d
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum
lemma _z114 {f : Equiv.Perm α} (hf : ∀ d, f (f d) = d ∧ f d ≠ d) :
    2 * (Fintype.card α / 2) = Fintype.card α := by
  have h := _z166 hf
  omega
end OrbitsMap
private structure PMap (α : Type*) where
  flip : Equiv.Perm α
  turn : Equiv.Perm α
  root : α
namespace PMap
section Defs
variable {α : Type*} [Fintype α] [DecidableEq α]
private def face (P : PMap α) : Equiv.Perm α := P.turn * P.flip
private noncomputable def outside (P : PMap α) : Finset α := porbit P.face P.root
private noncomputable def inside (P : PMap α) : Finset (Finset α) :=
  (porbits P.face).erase P.outside
private noncomputable def deg (P : PMap α) (d : α) : ℕ := (porbit P.turn d).card
private def adj (P : PMap α) (d e : α) : Prop :=
  P.turn.SameCycle d e ∨ P.flip d = e
private def avoid (P : PMap α) (v d e : α) : Prop :=
  ¬ P.turn.SameCycle v d ∧ ¬ P.turn.SameCycle v e ∧ P.adj d e
private noncomputable def bdyWord (P : PMap α) (d : α) : List ℕ :=
  (List.range P.outside.card).map fun j => P.deg (((P.face) ^ j) d)
private def IsBasePatch (P : PMap α) : Prop :=
  (∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) ∧
  (∀ d, ¬ P.turn.SameCycle d (P.flip d)) ∧
  (∀ d e, P.turn.SameCycle d e → P.turn.SameCycle (P.flip d) (P.flip e) → d = e) ∧
  (∀ d e, Relation.ReflTransGen P.adj d e) ∧
  3 ≤ (porbits P.turn).card ∧
  (∀ v d e, ¬ P.turn.SameCycle v d → ¬ P.turn.SameCycle v e →
    Relation.ReflTransGen (P.avoid v) d e) ∧
  (porbits P.turn).card + (porbits P.face).card = Fintype.card α / 2 + 2 ∧
  (∀ d e, P.face.SameCycle d e → P.turn.SameCycle d e → d = e) ∧
  (∀ d, P.deg d = 3 ∨ (P.deg d = 2 ∧ ∃ e ∈ P.outside, P.turn.SameCycle d e)) ∧
  (∀ F ∈ P.inside, F.card = 5 ∨ F.card = 6)
private def IsKPatch (sides : List ℕ) (P : PMap α) : Prop :=
  P.IsBasePatch ∧ P.bdyWord P.root = _z0 sides
private def HasRimPent (P : PMap α) : Prop :=
  ∃ d ∈ P.outside, ∃ F ∈ P.inside, F.card = 5 ∧ P.flip d ∈ F
private noncomputable def pentCount (P : PMap α) : ℕ := by
  classical exact (P.inside.filter (fun F => F.card = 5)).card
end Defs
private def Iso {α β : Type*} (P : PMap α) (Q : PMap β) : Prop :=
  ∃ h : α ≃ β,
    (∀ d, h (P.flip d) = Q.flip (h d)) ∧
    (∀ d, h (P.turn d) = Q.turn (h d)) ∧
    h P.root = Q.root
private def toPMap (M : MapData) : PMap (Fin M.size) :=
  ⟨M.flip, M.turn, M.root⟩
private noncomputable def toMapData {α : Type*} [Fintype α] (P : PMap α) : MapData :=
  let e := Fintype.equivFin α
  { size := Fintype.card α
    flip := e.symm.trans (P.flip.trans e)
    turn := e.symm.trans (P.turn.trans e)
    root := e P.root }
lemma _z38 {α : Type*} [Fintype α] (P : PMap α) :
    P.Iso (toPMap P.toMapData) := by
  refine ⟨Fintype.equivFin α, ?_, ?_, rfl⟩
  · intro d
    change Fintype.equivFin α (P.flip d) =
      Fintype.equivFin α (P.flip ((Fintype.equivFin α).symm (Fintype.equivFin α d)))
    simp
  · intro d
    change Fintype.equivFin α (P.turn d) =
      Fintype.equivFin α (P.turn ((Fintype.equivFin α).symm (Fintype.equivFin α d)))
    simp
lemma _z41 (M N : MapData) :
    (toPMap M).Iso (toPMap N) ↔ MarkedIso M N := Iff.rfl
lemma _z255 (M : MapData) : (toPMap M).face = NanoPatch.face M := rfl
lemma _z31 (M : MapData) : (toPMap M).outside = NanoPatch.outside M := by
  exact _z200 (NanoPatch.face M) M.root
lemma _z227 (M : MapData) : (toPMap M).inside = NanoPatch.inside M := by
  simp only [inside, NanoPatch.inside, _z255, _z220, _z31]
lemma _z295 (M : MapData) (d : Fin M.size) : (toPMap M).deg d = degree M d := by
  simp only [deg, degree, toPMap, _z200]
lemma _z215 (M : MapData) (d : Fin M.size) :
    (toPMap M).bdyWord d = boundaryWord M d := by
  simp only [bdyWord, boundaryWord, _z31, _z255, _z295]
lemma _z315 (M : MapData) : (toPMap M).adj = adjacent M := rfl
lemma _z301 (M : MapData) : (toPMap M).avoid = avoiding M := rfl
lemma _z29 (M : MapData) :
    (toPMap M).HasRimPent ↔ NanoPatch.HasRimPent M := by
  simp only [HasRimPent, NanoPatch.HasRimPent, _z31, _z227]
  rfl
lemma _z91 (word : List ℕ) (M : MapData) :
    IsPatch word M ↔
      (toPMap M).IsBasePatch ∧
      (toPMap M).pentCount = 3 ∧
      (toPMap M).HasRimPent ∧
      (∃ d ∈ (toPMap M).outside,
        (toPMap M).bdyWord d = word ∨ (toPMap M).bdyWord d = word.reverse) := by
  classical
  simp only [IsPatch, IsBasePatch, pentCount, _z29, NanoPatch.HasRimPent,
    _z255, _z31, _z227, _z295, _z215,
    _z315, _z301, _z220, Fintype.card_fin, and_assoc]
  rfl
section PureProps
variable {α β : Type*}
lemma _z65 (P : PMap α) (d : α) : P.face d = P.turn (P.flip d) := rfl
lemma iso_refl (P : PMap α) : P.Iso P :=
  ⟨Equiv.refl α, fun _ => rfl, fun _ => rfl, rfl⟩
lemma iso_symm {P : PMap α} {Q : PMap β} (h : P.Iso Q) : Q.Iso P := by
  rcases h with ⟨e, hf, ht, hr⟩
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · intro d
    apply e.injective
    rw [e.apply_symm_apply, hf, e.apply_symm_apply]
  · intro d
    apply e.injective
    rw [e.apply_symm_apply, ht, e.apply_symm_apply]
  · rw [← hr, e.symm_apply_apply]
lemma iso_trans {γ : Type*} {P : PMap α} {Q : PMap β} {R : PMap γ}
    (h1 : P.Iso Q) (h2 : Q.Iso R) : P.Iso R := by
  rcases h1 with ⟨e1, hf1, ht1, hr1⟩
  rcases h2 with ⟨e2, hf2, ht2, hr2⟩
  refine ⟨e1.trans e2, ?_, ?_, ?_⟩
  · intro d; simp [hf1, hf2]
  · intro d; simp [ht1, ht2]
  · simp [hr1, hr2]
lemma _z71 {P : PMap α} {Q : PMap β} {e : α ≃ β}
    (hf : ∀ d, e (P.flip d) = Q.flip (e d))
    (ht : ∀ d, e (P.turn d) = Q.turn (e d)) (d : α) :
    e (P.face d) = Q.face (e d) := by
  simp [_z65, hf, ht]
end PureProps
section BaseProps
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
lemma flip_flip {P : PMap α} (hP : P.IsBasePatch) (d : α) : P.flip (P.flip d) = d :=
  (hP.1 d).1
lemma flip_inv {P : PMap α} (hP : P.IsBasePatch) : P.flip⁻¹ = P.flip := by
  apply inv_eq_of_mul_eq_one_right
  ext d
  exact (hP.1 d).1
lemma _z288 {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    P.face⁻¹ d = P.flip (P.turn⁻¹ d) := by
  change (P.turn * P.flip)⁻¹ d = P.flip (P.turn⁻¹ d)
  rw [mul_inv_rev, flip_inv hP, Equiv.Perm.mul_apply]
lemma _z199 {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    P.flip (P.face⁻¹ d) = P.turn⁻¹ d := by
  rw [_z288 hP, flip_flip hP]
lemma _z88 {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    P.face (P.flip d) = P.turn d := by
  rw [_z65, flip_flip hP]
lemma _z62 {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    P.deg d = 2 ∨ P.deg d = 3 := by
  rcases hP.2.2.2.2.2.2.2.2.1 d with h3 | ⟨h2, _⟩
  · exact Or.inr h3
  · exact Or.inl h2
lemma _z75 {P : PMap α} (hP : P.IsBasePatch) (d : α) : P.turn d ≠ d := by
  intro hfix
  have h1 : (porbit P.turn d).card = 1 := by
    have heq : porbit P.turn d = {d} := by
      ext x
      simp only [mem_porbit, Finset.mem_singleton]
      exact ⟨fun hx => (hx.eq_of_left hfix).symm, fun hx => hx ▸ Equiv.Perm.SameCycle.rfl⟩
    rw [heq, Finset.card_singleton]
  rcases _z62 hP d with h2 | h3
  · rw [deg] at h2; omega
  · rw [deg] at h3; omega
lemma _z72 {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    ¬ P.face.SameCycle d (P.flip d) := by
  intro h
  have hf : P.face.SameCycle (P.face d) (P.flip d) := by simpa using h
  have ht : P.turn.SameCycle (P.face d) (P.flip d) := by
    rw [_z65]
    exact (Equiv.Perm.sameCycle_apply_left).mpr Equiv.Perm.SameCycle.rfl
  have heq : P.face d = P.flip d := hP.2.2.2.2.2.2.2.1 _ _ hf ht
  exact _z75 hP (P.flip d) heq
lemma _z104 {P : PMap α} (hP : P.IsBasePatch) {d : α} (hd : d ∈ P.outside) :
    porbit P.face (P.flip d) ∈ P.inside := by
  rw [inside, Finset.mem_erase]
  refine ⟨?_, _z21 P.face (P.flip d)⟩
  intro heq
  have h1 : P.face.SameCycle (P.flip d) P.root := porbit_eq_iff.mp heq
  have h2 : P.face.SameCycle P.root d := mem_porbit.mp hd
  exact _z72 hP d (h2.symm.trans h1.symm)
lemma _z45 {P : PMap α} (hP : P.IsBasePatch) {d : α} (hd : d ∈ P.outside) :
    P.flip d ∉ P.outside := by
  intro hfd
  have h1 : P.face.SameCycle P.root d := mem_porbit.mp hd
  have h2 : P.face.SameCycle P.root (P.flip d) := mem_porbit.mp hfd
  exact _z72 hP d (h1.symm.trans h2)
lemma _z206 {P : PMap α} {d : α} (h2 : P.deg d = 2) :
    P.turn (P.turn d) = d := by
  have h := _z13 P.turn d
  rw [show (porbit P.turn d).card = 2 from h2, sq, Equiv.Perm.mul_apply] at h
  exact h
lemma _z59 {P : PMap α} {d : α} (h2 : P.deg d = 2) :
    P.turn⁻¹ d = P.turn d := by
  apply P.turn.injective
  rw [Equiv.Perm.coe_inv, P.turn.apply_symm_apply, _z206 h2]
lemma _z78 {P : PMap α} {d : α} (h3 : P.deg d = 3) :
    P.turn (P.turn (P.turn d)) = d := by
  have h := _z13 P.turn d
  rw [show (porbit P.turn d).card = 3 from h3, pow_succ, pow_succ, pow_one,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
  exact h
lemma _z117 {P : PMap α} {d : α} (h3 : P.deg d = 3) :
    P.turn⁻¹ d = P.turn (P.turn d) := by
  apply P.turn.injective
  rw [Equiv.Perm.coe_inv, P.turn.apply_symm_apply, _z78 h3]
lemma _z126 {P : PMap α} (hP : P.IsBasePatch) {d : α}
    (h2 : P.deg d = 2) : P.face (P.flip d) = P.flip (P.face⁻¹ d) := by
  rw [_z88 hP, _z199 hP, _z59 h2]
lemma _z120 {P : PMap α} (hP : P.IsBasePatch) {d : α} (h2 : P.deg d = 2) :
    porbit P.face (P.flip d) = porbit P.face (P.flip (P.face⁻¹ d)) := by
  rw [← _z126 hP h2, _z46]
lemma _z132 {P : PMap α} {Q : PMap β} (hiso : P.Iso Q)
    (hP : P.IsBasePatch) : Q.IsBasePatch := by
  rcases hiso with ⟨e, hf, ht, hr⟩
  have hfc : ∀ d, e (P.face d) = Q.face (e d) := _z71 hf ht
  have hout : P.outside.map e.toEmbedding = Q.outside := by
    rw [outside, outside, ← hr]
    exact _z124 e P.face Q.face hfc P.root
  have hdeg : ∀ d, P.deg d = Q.deg (e d) := fun d => _z64 e P.turn Q.turn ht d
  have hsc_t : ∀ x y, P.turn.SameCycle x y ↔ Q.turn.SameCycle (e x) (e y) :=
    _z23 e P.turn Q.turn ht
  have hsc_f : ∀ x y, P.face.SameCycle x y ↔ Q.face.SameCycle (e x) (e y) :=
    _z23 e P.face Q.face hfc
  have hadj : ∀ x y, P.adj x y → Q.adj (e x) (e y) := by
    intro x y hxy
    rcases hxy with h | rfl
    · exact Or.inl ((hsc_t x y).mp h)
    · exact Or.inr (hf x).symm
  have havoid : ∀ v x y, P.avoid v x y → Q.avoid (e v) (e x) (e y) := by
    intro v x y ⟨h1, h2, h3⟩
    exact ⟨fun h => h1 ((hsc_t v x).mpr h), fun h => h2 ((hsc_t v y).mpr h), hadj x y h3⟩
  have hrtg_adj : ∀ x y, Relation.ReflTransGen P.adj x y → Relation.ReflTransGen Q.adj (e x) (e y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (hadj _ _ hstep)
  have hrtg_avoid : ∀ v x y, Relation.ReflTransGen (P.avoid v) x y →
      Relation.ReflTransGen (Q.avoid (e v)) (e x) (e y) := by
    intro v x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (havoid v _ _ hstep)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    have := hP.1 (e.symm y)
    constructor
    · calc Q.flip (Q.flip y) = Q.flip (Q.flip (e (e.symm y))) := by simp
        _ = e (P.flip (P.flip (e.symm y))) := by rw [hf, hf]
        _ = y := by rw [this.1, e.apply_symm_apply]
    · intro heq
      apply this.2
      apply e.injective
      rw [hf, e.apply_symm_apply]
      exact heq
  · intro y hy
    apply hP.2.1 (e.symm y)
    rw [hsc_t, hf, e.apply_symm_apply]
    exact hy
  · intro y z h1 h2
    have h1' : P.turn.SameCycle (e.symm y) (e.symm z) := by
      rw [hsc_t, e.apply_symm_apply, e.apply_symm_apply]; exact h1
    have h2' : P.turn.SameCycle (P.flip (e.symm y)) (P.flip (e.symm z)) := by
      rw [hsc_t, hf, hf, e.apply_symm_apply, e.apply_symm_apply]; exact h2
    have heq := hP.2.2.1 _ _ h1' h2'
    exact e.symm.injective heq
  · intro y z
    simpa using hrtg_adj (e.symm y) (e.symm z) (hP.2.2.2.1 (e.symm y) (e.symm z))
  · rw [← _z94 e P.turn Q.turn ht]
    exact hP.2.2.2.2.1
  · intro v y z hvy hvz
    have hvy' : ¬ P.turn.SameCycle (e.symm v) (e.symm y) := by
      rw [hsc_t, e.apply_symm_apply, e.apply_symm_apply]; exact hvy
    have hvz' : ¬ P.turn.SameCycle (e.symm v) (e.symm z) := by
      rw [hsc_t, e.apply_symm_apply, e.apply_symm_apply]; exact hvz
    simpa using hrtg_avoid (e.symm v) (e.symm y) (e.symm z) (hP.2.2.2.2.2.1 _ _ _ hvy' hvz')
  · rw [← _z94 e P.turn Q.turn ht, ← _z94 e P.face Q.face hfc,
      ← Fintype.card_congr e]
    exact hP.2.2.2.2.2.2.1
  · intro y z h1 h2
    have h1' : P.face.SameCycle (e.symm y) (e.symm z) := by
      rw [hsc_f, e.apply_symm_apply, e.apply_symm_apply]; exact h1
    have h2' : P.turn.SameCycle (e.symm y) (e.symm z) := by
      rw [hsc_t, e.apply_symm_apply, e.apply_symm_apply]; exact h2
    exact e.symm.injective (hP.2.2.2.2.2.2.2.1 _ _ h1' h2')
  · intro y
    have hy := hP.2.2.2.2.2.2.2.2.1 (e.symm y)
    rw [hdeg, e.apply_symm_apply] at hy
    rcases hy with h3 | ⟨h2, x, hx, hsc⟩
    · exact Or.inl h3
    · right
      refine ⟨h2, e x, ?_, ?_⟩
      · rw [← hout]; exact Finset.mem_map_of_mem _ hx
      · have := (hsc_t (e.symm y) x).mp hsc
        simpa using this
  · classical
    intro F hF
    rw [inside, Finset.mem_erase] at hF
    rcases Finset.mem_image.mp hF.2 with ⟨y, _, rfl⟩
    let F0 := porbit P.face (e.symm y)
    have hF0eq : F0.map e.toEmbedding = porbit Q.face y := by
      simpa [F0] using _z124 e P.face Q.face hfc (e.symm y)
    have hF0in : F0 ∈ P.inside := by
      rw [inside, Finset.mem_erase]
      refine ⟨?_, _z21 P.face (e.symm y)⟩
      intro heq
      apply hF.1
      rw [← hF0eq, heq, hout]
    have hcard : (porbit Q.face y).card = F0.card := by
      rw [← hF0eq, Finset.card_map]
    rw [hcard]
    exact hP.2.2.2.2.2.2.2.2.2 F0 hF0in
lemma _z283 {P : PMap α} {Q : PMap β} (hiso : P.Iso Q) :
    P.bdyWord P.root = Q.bdyWord Q.root := by
  rcases hiso with ⟨e, hf, ht, hr⟩
  have hfc : ∀ d, e (P.face d) = Q.face (e d) := _z71 hf ht
  have hout : P.outside.card = Q.outside.card := by
    rw [outside, outside, ← hr]
    exact _z64 e P.face Q.face hfc P.root
  simp only [bdyWord, hout, deg]
  apply List.map_congr_left
  intro j _
  rw [_z64 e P.turn Q.turn ht, _z30 e P.face Q.face hfc j P.root, hr]
lemma _z55 {P : PMap α} {Q : PMap β} {sides : List ℕ}
    (hiso : P.Iso Q) (hP : P.IsKPatch sides) : Q.IsKPatch sides :=
  ⟨_z132 hiso hP.1, by rw [← _z283 hiso, hP.2]⟩
lemma _z145 {P : PMap α} {Q : PMap β} (hiso : P.Iso Q)
    (hP : P.HasRimPent) : Q.HasRimPent := by
  rcases hiso with ⟨e, hf, ht, hr⟩
  have hfc : ∀ d, e (P.face d) = Q.face (e d) := _z71 hf ht
  have hout : P.outside.map e.toEmbedding = Q.outside := by
    rw [outside, outside, ← hr]
    exact _z124 e P.face Q.face hfc P.root
  rcases hP with ⟨d, hd, F, hFin, hF5, hfd⟩
  refine ⟨e d, ?_, F.map e.toEmbedding, ?_, by simpa using hF5, ?_⟩
  · rw [← hout]; exact Finset.mem_map_of_mem _ hd
  · classical
    rw [inside, Finset.mem_erase] at hFin ⊢
    rcases Finset.mem_image.mp hFin.2 with ⟨x, _, rfl⟩
    refine ⟨?_, ?_⟩
    · intro heq
      apply hFin.1
      rw [← hout] at heq
      ext z
      have hz := Finset.ext_iff.mp heq (e z)
      simpa using hz
    · rw [_z124 e P.face Q.face hfc x]
      exact _z21 Q.face (e x)
  · rw [← hf]
    exact Finset.mem_map_of_mem _ hfd
lemma _z19 (s : ℕ) : (side s).length = 2 * s + 1 := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.length_cons,
      List.length_append, List.length_nil] at ih ⊢
    omega
lemma _z285 (s : ℕ) : (side s).count 2 = s + 1 := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.count_cons,
      List.count_append, List.count_nil, beq_self_eq_true, Nat.reduceBEq,
      ite_true, Bool.false_eq_true, ite_false] at ih ⊢
    omega
lemma _z270 (s : ℕ) : (side s).count 3 = s := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.count_cons,
      List.count_append, List.count_nil, beq_self_eq_true, Nat.reduceBEq,
      ite_true, Bool.false_eq_true, ite_false] at ih ⊢
    omega
lemma _z10 (sides : List ℕ) :
    (_z0 sides).length = 2 * sides.sum + sides.length := by
  induction sides with
  | nil => simp [_z0]
  | cons s ss ih =>
    simp only [_z0, List.map_cons, List.flatten_cons, List.length_append,
      List.sum_cons, List.length_cons] at ih ⊢
    rw [_z19, ih]
    omega
lemma _z108 (sides : List ℕ) :
    (_z0 sides).count 2 = sides.sum + sides.length := by
  induction sides with
  | nil => simp [_z0]
  | cons s ss ih =>
    simp only [_z0, List.map_cons, List.flatten_cons, List.count_append,
      List.sum_cons, List.length_cons] at ih ⊢
    rw [_z285, ih]
    omega
lemma _z164 (sides : List ℕ) :
    (_z0 sides).count 3 = sides.sum := by
  induction sides with
  | nil => simp [_z0]
  | cons s ss ih =>
    simp only [_z0, List.map_cons, List.flatten_cons, List.count_append,
      List.sum_cons] at ih ⊢
    rw [_z270, ih]
lemma _z266 {P : PMap α} (hP : P.IsBasePatch) :
    2 * ((porbits P.turn).filter (fun v => v.card = 2)).card + P.pentCount =
      P.outside.card + 6 := by
  classical
  let V2 := (porbits P.turn).filter (fun v => v.card = 2)
  let V3 := (porbits P.turn).filter (fun v => v.card = 3)
  let F5 := P.inside.filter (fun F => F.card = 5)
  let F6 := P.inside.filter (fun F => F.card = 6)
  have hE : 2 * (Fintype.card α / 2) = Fintype.card α := _z114 hP.1
  have hV_disj : Disjoint V2 V3 := by
    rw [Finset.disjoint_left]
    intro v hv2 hv3
    have h2 := (Finset.mem_filter.mp hv2).2
    have h3 := (Finset.mem_filter.mp hv3).2
    omega
  have hV_union : V2 ∪ V3 = porbits P.turn := by
    ext v
    simp only [V2, V3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨d, _, rfl⟩
      rcases _z62 hP d with h2 | h3
      · exact Or.inl ⟨hv, h2⟩
      · exact Or.inr ⟨hv, h3⟩
  have hV_card : V2.card + V3.card = (porbits P.turn).card := by
    rw [← Finset.card_union_of_disjoint hV_disj, hV_union]
  have hV_sum : 2 * V2.card + 3 * V3.card = Fintype.card α := by
    have h := _z110 P.turn
    rw [← hV_union, Finset.sum_union hV_disj] at h
    have h2 : ∑ v ∈ V2, v.card = 2 * V2.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ v ∈ V3, v.card = 3 * V3.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h2, h3] at h
    exact h
  have hF_disj : Disjoint F5 F6 := by
    rw [Finset.disjoint_left]
    intro F hF5 hF6
    have h5 := (Finset.mem_filter.mp hF5).2
    have h6 := (Finset.mem_filter.mp hF6).2
    omega
  have hF_union : F5 ∪ F6 = P.inside := by
    ext F
    simp only [F5, F6, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hF, _⟩ | ⟨hF, _⟩) <;> exact hF
    · intro hF
      rcases hP.2.2.2.2.2.2.2.2.2 F hF with h5 | h6
      · exact Or.inl ⟨hF, h5⟩
      · exact Or.inr ⟨hF, h6⟩
  have hout_mem : P.outside ∈ porbits P.face := _z21 P.face P.root
  have hF_card : 1 + F5.card + F6.card = (porbits P.face).card := by
    have hin : F5.card + F6.card = P.inside.card := by
      rw [← Finset.card_union_of_disjoint hF_disj, hF_union]
    have herase : P.inside.card + 1 = (porbits P.face).card := by
      rw [inside, Finset.card_erase_of_mem hout_mem]
      have hpos : 0 < (porbits P.face).card := Finset.card_pos.mpr ⟨P.outside, hout_mem⟩
      omega
    omega
  have hF_sum : P.outside.card + 5 * F5.card + 6 * F6.card = Fintype.card α := by
    have h := _z110 P.face
    have hsplit : ∑ F ∈ porbits P.face, F.card = P.outside.card + ∑ F ∈ P.inside, F.card := by
      rw [inside, ← Finset.add_sum_erase _ _ hout_mem]
    rw [hsplit, ← hF_union, Finset.sum_union hF_disj] at h
    have h5 : ∑ F ∈ F5, F.card = 5 * F5.card := by
      rw [Finset.sum_congr rfl (fun F hF => (Finset.mem_filter.mp hF).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
    have h6 : ∑ F ∈ F6, F.card = 6 * F6.card := by
      rw [Finset.sum_congr rfl (fun F hF => (Finset.mem_filter.mp hF).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h5, h6] at h
    omega
  have heuler := hP.2.2.2.2.2.2.1
  change 2 * V2.card + F5.card = P.outside.card + 6
  omega
lemma _z136 {P : PMap α} (hP : P.IsBasePatch) :
    ((porbits P.turn).filter (fun v => v.card = 2)).card = (P.bdyWord P.root).count 2 := by
  classical
  let V2 := (porbits P.turn).filter (fun v => v.card = 2)
  let B2 := P.outside.filter (fun d => P.deg d = 2)
  have h1 : V2.card = B2.card := by
    have himg : B2.image (porbit P.turn) = V2 := by
      ext v
      simp only [Finset.mem_image, B2, V2, Finset.mem_filter]
      constructor
      · rintro ⟨d, ⟨_, hd2⟩, rfl⟩
        exact ⟨_z21 P.turn d, hd2⟩
      · rintro ⟨hv, hv2⟩
        rcases Finset.mem_image.mp hv with ⟨d, _, rfl⟩
        rcases hP.2.2.2.2.2.2.2.2.1 d with h3 | ⟨_, e, he, hsc⟩
        · change (porbit P.turn d).card = 3 at h3; omega
        · refine ⟨e, ⟨he, ?_⟩, _z6 hsc.symm⟩
          rw [deg, ← _z6 hsc]; exact hv2
    rw [← himg]
    apply Finset.card_image_of_injOn
    intro d hd e he hde
    have hdt : P.turn.SameCycle d e := porbit_eq_iff.mp hde
    have hdf : P.face.SameCycle d e :=
      (mem_porbit.mp (Finset.mem_filter.mp hd).1).symm.trans
        (mem_porbit.mp (Finset.mem_filter.mp he).1)
    exact hP.2.2.2.2.2.2.2.1 d e hdf hdt
  have h2 : B2.card = (P.bdyWord P.root).count 2 := by
    let L := P.outside.card
    have hbij : (Finset.range L).image (fun j => (P.face ^ j) P.root) = P.outside := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, outside, mem_porbit]
      constructor
      · rintro ⟨j, _, rfl⟩
        exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
      · intro hx
        obtain ⟨j, hj, rfl⟩ := _z22 P.face hx
        exact ⟨j, hj, rfl⟩
    have hinj : Set.InjOn (fun j => (P.face ^ j) P.root) (Finset.range L : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have hmod : i ≡ j [MOD L] := (_z8 P.face P.root).mp hij
      rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
      exact hmod
    have hfilt : ((Finset.range L).filter (fun j => P.deg ((P.face ^ j) P.root) = 2)).image
        (fun j => (P.face ^ j) P.root) = B2 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, B2]
      constructor
      · rintro ⟨j, ⟨hj, hdj⟩, rfl⟩
        refine ⟨?_, hdj⟩
        rw [← hbij]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
      · rintro ⟨hx, hdx⟩
        rw [← hbij] at hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact ⟨j, ⟨Finset.mem_range.mp hj, hdx⟩, rfl⟩
    rw [← hfilt, Finset.card_image_of_injOn (hinj.mono (by
      intro j hj; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1))]
    have hcount_map : ∀ (l : List ℕ) (f : ℕ → ℕ),
        (l.map f).count 2 = l.countP (fun j => f j == 2) := by
      intro l f
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.count_cons, List.countP_cons, ih]
    rw [bdyWord, hcount_map]
    have hnd : (List.range L).Nodup := List.nodup_range
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext j
    simp [beq_iff_eq]
  exact h1.trans h2
theorem _z107 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides) :
    P.pentCount + sides.length = 6 := by
  have hgb := _z266 hP.1
  rw [_z136 hP.1, hP.2] at hgb
  have hL : P.outside.card = (_z0 sides).length := by
    have := congrArg List.length hP.2
    simpa [bdyWord] using this
  rw [hL, _z108, _z10] at hgb
  omega
lemma _z119 (s : ℕ) {x : ℕ} (hx : x ∈ side s) : x = 2 ∨ x = 3 := by
  induction s with
  | zero =>
    simp only [side, List.replicate_zero, List.flatten_nil, List.mem_singleton] at hx
    exact Or.inl hx
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h23 | hrest
    · exact Or.inl rfl
    · simp only [List.not_mem_nil, or_false] at h23
      exact h23
    · exact ih (List.mem_cons_of_mem 2 hrest)
lemma _z105 {sides : List ℕ} (hne : sides ≠ []) :
    (_z0 sides)[0]'(by
      rw [_z10]
      cases sides with
      | nil => contradiction
      | cons _ _ => simp) = 2 := by
  cases sides with
  | nil => contradiction
  | cons s ss =>
    simp [_z0, side]
private def _z3 (sides : List ℕ) : List ℕ :=
  (List.range (_z0 sides).length).filter fun j =>
    (_z0 sides)[j]?.getD 0 == 3
lemma _z2 (sides : List ℕ) :
    (_z3 sides).length = sides.sum := by
  let w := _z0 sides
  have hcount : (_z3 sides).length = w.count 3 := by
    rw [_z3, ← List.countP_eq_length_filter]
    have hgen : ∀ (l : List ℕ),
        (List.range l.length).countP (fun j => l[j]?.getD 0 == 3) = l.count 3 := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
        have hcomp : ((fun j => (a :: t)[j]?.getD 0 == 3) ∘ Nat.succ) =
            (fun j => t[j]?.getD 0 == 3) := by
          funext j
          simp
        rw [hcomp, ih, List.count_cons]
        by_cases ha : a = 3
        · subst ha; simp
        · have h1 : (a == 3) = false := beq_false_of_ne ha
          simp only [List.getElem?_cons_zero, Option.getD_some, h1,
            Bool.false_eq_true, ite_false, add_zero]
    exact hgen w
  rw [hcount, _z164]
lemma mem_threePositions_iff {sides : List ℕ} {j : ℕ} :
    j ∈ _z3 sides ↔
      ∃ hj : j < (_z0 sides).length, (_z0 sides)[j] = 3 := by
  simp only [_z3, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hj, h3⟩
    refine ⟨hj, ?_⟩
    simpa [List.getElem?_eq_getElem hj] using h3
  · rintro ⟨hj, h3⟩
    exact ⟨hj, by simp [List.getElem?_eq_getElem hj, h3]⟩
lemma _z39 (sides : List ℕ) :
    (_z3 sides).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range
private noncomputable def bdyDart (P : PMap α) (sides : List ℕ) (p : Fin sides.sum) : α :=
  match hp : p.val with
  | 0 => P.root
  | k + 1 =>
    (P.face ^ ((_z3 sides)[k]'(by
      rw [_z2]; have := p.isLt; omega))) P.root
private noncomputable def bdyFace (P : PMap α) (sides : List ℕ) (p : Fin sides.sum) : Finset α :=
  porbit P.face (P.flip (bdyDart P sides p))
lemma _z63 (P : PMap α) (sides : List ℕ) (p : Fin sides.sum) :
    bdyDart P sides p ∈ P.outside := by
  unfold bdyDart
  split
  · exact _z11 P.face P.root
  · simp only [outside, mem_porbit]
    exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
lemma _z156 {P : PMap α} {sides : List ℕ} (hP : P.IsBasePatch) (p : Fin sides.sum) :
    bdyFace P sides p ∈ P.inside :=
  _z104 hP (_z63 P sides p)
lemma _z154 {P : PMap α} {sides : List ℕ}
    (hP : P.IsKPatch sides) (hs : 0 < sides.sum) {d : α} (hd : d ∈ P.outside) :
    ∃ p : Fin sides.sum, porbit P.face (P.flip d) = bdyFace P sides p := by
  have hL : (porbit P.face P.root).card = (_z0 sides).length := by
    have := congrArg List.length hP.2
    simpa [bdyWord, outside] using this
  obtain ⟨j, hj, rfl⟩ := _z22 P.face (mem_porbit.mp hd)
  have hdeg_at : ∀ m (hm : m < (_z0 sides).length),
      P.deg ((P.face ^ m) P.root) = (_z0 sides)[m] := by
    intro m hm
    have hget := congrArg (fun l => l[m]?) hP.2
    rw [List.getElem?_eq_getElem hm] at hget
    have hm' : m < P.outside.card := by change m < (porbit P.face P.root).card; omega
    simp only [bdyWord, List.getElem?_map, List.getElem?_range hm', Option.map_some] at hget
    exact Option.some.inj hget
  clear hd
  revert hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero =>
      refine ⟨⟨0, hs⟩, ?_⟩
      simp [bdyFace, bdyDart]
    | succ m =>
      have hm1 : m + 1 < (_z0 sides).length := by omega
      have hdeg := hdeg_at (m + 1) hm1
      by_cases h3 : (_z0 sides)[m + 1] = 3
      ·
        have hmem : m + 1 ∈ _z3 sides := mem_threePositions_iff.mpr ⟨hm1, h3⟩
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
        have hklt : k < sides.sum := by rwa [_z2] at hk
        by_cases hlast : k + 1 < sides.sum
        · refine ⟨⟨k + 1, hlast⟩, ?_⟩
          simp [bdyFace, bdyDart, hkeq]
        ·
          have hno3 : ∀ t (ht2 : t < (_z0 sides).length), m + 1 < t →
              (_z0 sides)[t] ≠ 3 := by
            intro t ht2 ht1 ht3
            have htmem : t ∈ _z3 sides := mem_threePositions_iff.mpr ⟨ht2, ht3⟩
            obtain ⟨k', hk', hk'eq⟩ := List.getElem_of_mem htmem
            have hk'lt : k' < sides.sum := by rwa [_z2] at hk'
            have hle : k' ≤ k := by omega
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · omega
            · have hgt := List.pairwise_iff_getElem.mp (_z39 sides) k' k hk' hk hlt
              omega
          have hwalk_fwd : ∀ t (ht : t ≤ (_z0 sides).length), m + 1 ≤ t →
              porbit P.face (P.flip ((P.face ^ (m + 1)) P.root)) =
                porbit P.face (P.flip ((P.face ^ t) P.root)) := by
            intro t
            induction t with
            | zero => intro _ hle; omega
            | succ t iht =>
              intro ht hle
              by_cases heq : m + 1 = t + 1
              · rw [heq]
              · have hstep := iht (by omega) (by omega)
                rw [hstep]
                have hd_deg : P.deg ((P.face ^ (t + 1)) P.root) = 2 := by
                  by_cases htL : t + 1 < (_z0 sides).length
                  · rw [hdeg_at (t + 1) htL]
                    have hne3 := hno3 (t + 1) htL (by omega)
                    have h23 := _z62 hP.1 ((P.face ^ (t + 1)) P.root)
                    rw [hdeg_at (t + 1) htL] at h23
                    omega
                  · have htEq : t + 1 = (porbit P.face P.root).card := by omega
                    rw [htEq, _z13]
                    have hne : sides ≠ [] := by
                      intro hnil; subst hnil; simp at hs
                    have h0 := hdeg_at 0 (by rw [← hL]; exact _z89 P.face P.root)
                    rw [pow_zero, Equiv.Perm.one_apply, _z105 hne] at h0
                    exact h0
                have hsame := _z120 hP.1 hd_deg
                have hprev : P.face⁻¹ ((P.face ^ (t + 1)) P.root) = (P.face ^ t) P.root := by
                  rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, P.face.symm_apply_apply]
                rw [hprev] at hsame
                exact hsame.symm
          refine ⟨⟨0, hs⟩, ?_⟩
          have hfin := hwalk_fwd (_z0 sides).length le_rfl (by omega)
          rw [← hL, _z13] at hfin
          simpa [bdyFace, bdyDart] using hfin
      ·
        have h2 : P.deg ((P.face ^ (m + 1)) P.root) = 2 := by
          rcases _z62 hP.1 ((P.face ^ (m + 1)) P.root) with h2 | h3'
          · exact h2
          · rw [hdeg] at h3'; exact absurd h3' h3
        have hsame := _z120 hP.1 h2
        have hprev : P.face⁻¹ ((P.face ^ (m + 1)) P.root) = (P.face ^ m) P.root := by
          rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, P.face.symm_apply_apply]
        rw [hprev] at hsame
        rw [hsame]
        exact ih m (by omega) (by omega)
lemma _z178 {P : PMap α} {sides : List ℕ}
    (hP : P.IsKPatch sides) (hs : 0 < sides.sum) :
    P.HasRimPent ↔ ∃ p : Fin sides.sum, (bdyFace P sides p).card = 5 := by
  constructor
  · rintro ⟨d, hd, F, hFin, hF5, hfd⟩
    obtain ⟨p, hp⟩ := _z154 hP hs hd
    have hFeq : F = porbit P.face (P.flip d) := by
      classical
      rw [inside, Finset.mem_erase] at hFin
      rcases Finset.mem_image.mp hFin.2 with ⟨x, _, rfl⟩
      exact _z6 (mem_porbit.mp hfd)
    exact ⟨p, by rw [← hp, ← hFeq, hF5]⟩
  · rintro ⟨p, hp5⟩
    exact ⟨bdyDart P sides p, _z63 P sides p,
      bdyFace P sides p, _z156 hP.1 p, hp5, _z11 P.face _⟩
end BaseProps
end PMap
lemma _z113 (word : List ℕ) :
    Equivalence (fun P Q : {M : MapData // IsPatch word M} => _z54 P.val Q.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P
    exact ⟨Equiv.refl _, fun _ => rfl, Or.inl ⟨fun _ => rfl, Equiv.Perm.SameCycle.rfl⟩⟩
  · rintro ⟨M, hM⟩ ⟨N, hN⟩ ⟨h, hf, hbranch⟩
    have hMflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
    have hNflip : ∀ d, N.flip (N.flip d) = d := fun d => (hN.1 d).1
    have hMflip_inv : M.flip⁻¹ = M.flip := by
      apply inv_eq_of_mul_eq_one_right; ext d; simp [Equiv.Perm.mul_apply, hMflip]
    have hfsym : ∀ d, h.symm (N.flip d) = M.flip (h.symm d) := by
      intro d; apply h.injective; rw [h.apply_symm_apply, hf, h.apply_symm_apply]
    refine ⟨h.symm, hfsym, ?_⟩
    rcases hbranch with ⟨ht, hsc⟩ | ⟨ht, hsc⟩
    · left
      have htsym : ∀ d, h.symm (N.turn d) = M.turn (h.symm d) := by
        intro d; apply h.injective; rw [h.apply_symm_apply, ht, h.apply_symm_apply]
      have hfc : ∀ d, h.symm (face N d) = face M (h.symm d) := by
        intro d; simp [face, Equiv.Perm.mul_apply, hfsym, htsym]
      refine ⟨htsym, ?_⟩
      have h1 := (_z23 h.symm (face N) (face M) hfc (h M.root) N.root).mp hsc
      simpa using h1.symm
    · right
      have htsym : ∀ d, h.symm (N.turn d) = M.turn.symm (h.symm d) := by
        intro d
        apply h.injective
        rw [h.apply_symm_apply]
        have := ht (M.turn.symm (h.symm d))
        simpa using (N.turn.symm.injective (by simpa [Equiv.Perm.coe_inv] using this.symm)).symm
      have hfc_rev : ∀ d, M.flip (h.symm (face N d)) = (face M)⁻¹ (M.flip (h.symm d)) := by
        intro d
        change M.flip (h.symm (N.turn (N.flip d))) = (M.turn * M.flip)⁻¹ (M.flip (h.symm d))
        rw [htsym, hfsym, mul_inv_rev, hMflip_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
      refine ⟨htsym, ?_⟩
      let e := h.symm.trans M.flip
      have hec : ∀ d, e (face N d) = (face M)⁻¹ (e d) := hfc_rev
      have h1 := (_z23 e (face N) (face M)⁻¹ hec (N.flip (h M.root)) N.root).mp hsc
      have heval : e (N.flip (h M.root)) = M.root := by
        simp [e, hfsym, hMflip]
      rw [heval, Equiv.Perm.sameCycle_inv] at h1
      exact h1.symm
  · rintro ⟨M, hM⟩ ⟨N, hN⟩ ⟨K, hK⟩ ⟨h1, hf1, hb1⟩ ⟨h2, hf2, hb2⟩
    have hKflip : ∀ d, K.flip (K.flip d) = d := fun d => (hK.1 d).1
    have hKflip_inv : K.flip⁻¹ = K.flip := by
      apply inv_eq_of_mul_eq_one_right; ext d; simp [Equiv.Perm.mul_apply, hKflip]
    refine ⟨h1.trans h2, fun d => by simp [hf1, hf2], ?_⟩
    rcases hb1 with ⟨ht1, hsc1⟩ | ⟨ht1, hsc1⟩ <;> rcases hb2 with ⟨ht2, hsc2⟩ | ⟨ht2, hsc2⟩
    · left
      refine ⟨fun d => by simp [ht1, ht2], ?_⟩
      have hfc2 : ∀ d, h2 (face N d) = face K (h2 d) := by
        intro d; simp [face, Equiv.Perm.mul_apply, hf2, ht2]
      have h1' := (_z23 h2 (face N) (face K) hfc2 (h1 M.root) N.root).mp hsc1
      exact h1'.trans hsc2
    · right
      refine ⟨fun d => by simp [ht1, ht2], ?_⟩
      let e := h2.trans K.flip
      have hec : ∀ d, e (face N d) = (face K)⁻¹ (e d) := by
        intro d
        change K.flip (h2 (N.turn (N.flip d))) = (K.turn * K.flip)⁻¹ (K.flip (h2 d))
        rw [ht2, hf2, mul_inv_rev, hKflip_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
      have h1' := (_z23 e (face N) (face K)⁻¹ hec (h1 M.root) N.root).mp hsc1
      rw [Equiv.Perm.sameCycle_inv] at h1'
      exact h1'.trans hsc2
    · right
      refine ⟨fun d => ?_, ?_⟩
      · simp only [Equiv.trans_apply, ht1]
        have := _z201 h2 N.turn K.turn ht2 (h1 d)
        simpa [Equiv.Perm.coe_inv] using this
      · have hfc2 : ∀ d, h2 (face N d) = face K (h2 d) := by
          intro d; simp [face, Equiv.Perm.mul_apply, hf2, ht2]
        have h1' := (_z23 h2 (face N) (face K) hfc2 (N.flip (h1 M.root)) N.root).mp hsc1
        rw [hf2] at h1'
        exact h1'.trans hsc2
    · left
      refine ⟨fun d => ?_, ?_⟩
      · simp only [Equiv.trans_apply, ht1]
        have hinv : ∀ x, h2 (N.turn.symm x) = K.turn (h2 x) := by
          intro x
          have hx := ht2 (N.turn.symm x)
          have := congrArg K.turn hx
          simpa using this.symm
        exact hinv (h1 d)
      · let e := h2.trans K.flip
        have hec : ∀ d, e (face N d) = (face K)⁻¹ (e d) := by
          intro d
          change K.flip (h2 (N.turn (N.flip d))) = (K.turn * K.flip)⁻¹ (K.flip (h2 d))
          rw [ht2, hf2, mul_inv_rev, hKflip_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
        have h1' := (_z23 e (face N) (face K)⁻¹ hec (N.flip (h1 M.root)) N.root).mp hsc1
        rw [Equiv.Perm.sameCycle_inv] at h1'
        have heval : e (N.flip (h1 M.root)) = h2 (h1 M.root) := by
          simp [e, hf2, hKflip]
        rw [heval] at h1'
        exact h1'.trans hsc2
private def IsKPatch (sides : List ℕ) (M : MapData) : Prop :=
  (PMap.toPMap M).IsKPatch sides
private def _z9 (sides : List ℕ) : Setoid {M : MapData // IsKPatch sides M} where
  r P Q := MarkedIso P.val Q.val
  iseqv :=
    ⟨fun P => (PMap._z41 P.val P.val).mp (PMap.iso_refl (PMap.toPMap P.val)),
     fun {P Q} h => (PMap._z41 Q.val P.val).mp (PMap.iso_symm ((PMap._z41 P.val Q.val).mpr h)),
     fun {P Q R} h1 h2 => (PMap._z41 P.val R.val).mp
       (PMap.iso_trans ((PMap._z41 P.val Q.val).mpr h1)
         ((PMap._z41 Q.val R.val).mpr h2))⟩
private def _z18 (sides : List ℕ) : Type :=
  Quotient (_z9 sides)
private def _z66 {sides : List ℕ} (x : _z18 sides) : Prop :=
  Quotient.liftOn x (fun P => HasRimPent P.val) (fun P Q hPQ => propext
    ⟨fun h => (PMap._z29 Q.val).mp
       (PMap._z145 ((PMap._z41 P.val Q.val).mpr hPQ)
         ((PMap._z29 P.val).mpr h)),
     fun h => (PMap._z29 P.val).mp
       (PMap._z145 (PMap.iso_symm ((PMap._z41 P.val Q.val).mpr hPQ))
         ((PMap._z29 Q.val).mpr h))⟩)
end NanoPatch
namespace NanoPatch
private def _z14 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: rest, p =>
    if p = 0 then 0 :: a :: rest
    else if p < a then p :: (a - p) :: rest
    else a :: _z14 rest (p - a)
private def _z56 {s t : List ℕ} (h : s = t) : _z18 s ≃ _z18 t :=
  Equiv.cast (congrArg _z18 h)
lemma PMap.iso_bdyFace_card {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {P : PMap α} {Q : PMap β} (hiso : P.Iso Q) (sides : List ℕ) (p : Fin sides.sum) :
    (PMap.bdyFace P sides p).card = (PMap.bdyFace Q sides p).card := by
  rcases hiso with ⟨e, hf, ht, hr⟩
  have hfc : ∀ d, e (P.face d) = Q.face (e d) := PMap._z71 hf ht
  have hbd : e (PMap.bdyDart P sides p) = PMap.bdyDart Q sides p := by
    unfold PMap.bdyDart
    split
    · exact hr
    · rw [_z30 e P.face Q.face hfc _ P.root, hr]
  unfold PMap.bdyFace
  rw [← hbd, ← hf]
  exact _z64 e P.face Q.face hfc _
private def _z58 {sides : List ℕ} (x : _z18 sides) (p : Fin sides.sum) : Prop :=
  Quotient.liftOn x (fun P => (PMap.bdyFace (PMap.toPMap P.val) sides p).card = 5)
    (fun P Q hPQ => propext (by
      have hcard := PMap.iso_bdyFace_card ((PMap._z41 P.val Q.val).mpr hPQ) sides p
      rw [hcard]))
lemma _z28 (sides : List ℕ) (p : ℕ) (hp : p < sides.sum) :
    (_z14 sides p).sum = sides.sum := by
  induction sides generalizing p with
  | nil => simp at hp
  | cons a rest ih =>
    simp only [_z14]
    split_ifs with h0 hlt
    · simp
    · simp only [List.sum_cons]; omega
    · simp only [List.sum_cons] at hp ⊢
      rw [ih (p - a) (by omega)]
private structure StageB2Ops : Prop where
  deg2_neighbors_not_adj :
    ∀ {α : Type} [Fintype α] [DecidableEq α] (P : PMap α) (hP : P.IsBasePatch)
      (hL4 : 4 ≤ P.outside.card) (w : α), w ∈ P.outside → P.deg w = 2 →
      ¬ ∃ e : α, P.turn.SameCycle e (P.flip w) ∧ P.turn.SameCycle (P.flip e) (P.flip (P.turn w))
namespace PMap
section WeakPatch
variable {α : Type*} [Fintype α] [DecidableEq α]
private def IsWeakPatch (P : PMap α) : Prop :=
  (∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) ∧
  (∀ d, ¬ P.turn.SameCycle d (P.flip d)) ∧
  (∀ d e, P.turn.SameCycle d e → P.turn.SameCycle (P.flip d) (P.flip e) → d = e) ∧
  (∀ d e, Relation.ReflTransGen P.adj d e) ∧
  (porbits P.turn).card + (porbits P.face).card = Fintype.card α / 2 + 2 ∧
  (∀ d e, P.face.SameCycle d e → P.turn.SameCycle d e → d = e) ∧
  (∀ d, P.deg d = 3 ∨ (P.deg d = 2 ∧ ∃ e ∈ P.outside, P.turn.SameCycle d e)) ∧
  (∀ F ∈ P.inside, F.card = 5 ∨ F.card = 6)
lemma _z202 {P : PMap α} (hP : P.IsBasePatch) : P.IsWeakPatch :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1,
   hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2⟩
lemma _z130 {P : PMap α} (hP : P.IsWeakPatch) (d : α) : P.flip (P.flip d) = d :=
  (hP.1 d).1
lemma _z314 {P : PMap α} (hP : P.IsWeakPatch) : P.flip⁻¹ = P.flip := by
  apply inv_eq_of_mul_eq_one_right
  ext d
  simp [Equiv.Perm.mul_apply, _z130 hP]
lemma _z268 {P : PMap α} (hP : P.IsWeakPatch) (d : α) :
    P.face⁻¹ d = P.flip (P.turn⁻¹ d) := by
  change (P.turn * P.flip)⁻¹ d = P.flip (P.turn⁻¹ d)
  rw [mul_inv_rev, _z314 hP, Equiv.Perm.mul_apply]
lemma _z60 {P : PMap α} (hP : P.IsWeakPatch) (d : α) :
    P.flip (P.face⁻¹ d) = P.turn⁻¹ d := by
  rw [_z268 hP, _z130 hP]
lemma _z128 {P : PMap α} (hP : P.IsWeakPatch) (d : α) :
    P.face (P.flip d) = P.turn d := by
  rw [_z65, _z130 hP]
lemma w_deg_eq {P : PMap α} (hP : P.IsWeakPatch) (d : α) : P.deg d = 2 ∨ P.deg d = 3 := by
  rcases hP.2.2.2.2.2.2.1 d with h3 | ⟨h2, _⟩
  · exact Or.inr h3
  · exact Or.inl h2
lemma _z175 {P : PMap α} (hP : P.IsWeakPatch) (d : α) : P.turn d ≠ d := by
  intro hfix
  have h1 : (porbit P.turn d).card = 1 := by
    have heq : porbit P.turn d = {d} := by
      ext x
      simp only [mem_porbit, Finset.mem_singleton]
      exact ⟨fun hx => (hx.eq_of_left hfix).symm, fun hx => hx ▸ Equiv.Perm.SameCycle.rfl⟩
    rw [heq, Finset.card_singleton]
  rcases w_deg_eq hP d with h2 | h3
  · rw [deg] at h2; omega
  · rw [deg] at h3; omega
lemma _z226 {P : PMap α} (hP : P.IsWeakPatch) (d : α) :
    ¬ P.face.SameCycle d (P.flip d) := by
  intro h
  have hf : P.face.SameCycle (P.face d) (P.flip d) := by simpa using h
  have ht : P.turn.SameCycle (P.face d) (P.flip d) := by
    rw [_z65]
    exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
  have heq : P.face d = P.flip d := hP.2.2.2.2.2.1 _ _ hf ht
  exact _z175 hP (P.flip d) heq
lemma _z205 {P : PMap α} (hP : P.IsWeakPatch) {d : α} (hd : d ∈ P.outside) :
    porbit P.face (P.flip d) ∈ P.inside := by
  rw [inside, Finset.mem_erase]
  refine ⟨?_, _z21 P.face (P.flip d)⟩
  intro heq
  have h1 : P.face.SameCycle (P.flip d) P.root := porbit_eq_iff.mp heq
  have h2 : P.face.SameCycle P.root d := mem_porbit.mp hd
  exact _z226 hP d (h2.symm.trans h1.symm)
lemma _z159 {P : PMap α} (hP : P.IsWeakPatch) {d : α} (h2 : P.deg d = 2) :
    P.face (P.flip d) = P.flip (P.face⁻¹ d) := by
  rw [_z128 hP, _z60 hP, _z59 h2]
lemma _z137 {P : PMap α} (hP : P.IsWeakPatch) {d : α} (h2 : P.deg d = 2) :
    porbit P.turn d = {d, P.turn d} := by
  have hsub : {d, P.turn d} ⊆ porbit P.turn d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact _z11 P.turn x
    · rw [mem_porbit]; exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair (_z175 hP d).symm]
  exact le_of_eq h2
lemma _z121 {P : PMap α} (hP : P.IsWeakPatch) {d : α} (h3 : P.deg d = 3) :
    porbit P.turn d = {d, P.turn d, P.turn⁻¹ d} := by
  have hne1 : d ≠ P.turn d := (_z175 hP d).symm
  have hne2 : d ≠ P.turn⁻¹ d := by
    intro h
    have := congrArg P.turn h
    rw [Equiv.Perm.coe_inv, P.turn.apply_symm_apply] at this
    exact _z175 hP d this
  have hne3 : P.turn d ≠ P.turn⁻¹ d := by
    intro h
    have hsq : P.turn (P.turn d) = d := by
      have := congrArg P.turn h
      simpa [Equiv.Perm.coe_inv] using this
    have hdvd : (porbit P.turn d).card ∣ 2 := by
      rw [← _z40]
      simpa [sq, Equiv.Perm.mul_apply] using hsq
    rw [show (porbit P.turn d).card = 3 from h3] at hdvd
    omega
  have hsub : {d, P.turn d, P.turn⁻¹ d} ⊆ porbit P.turn d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact _z11 P.turn x
    · rw [mem_porbit]; exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    · rw [mem_porbit, Equiv.Perm.coe_inv]
      exact Equiv.Perm.sameCycle_symm_apply_right.mpr Equiv.Perm.SameCycle.rfl
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  have hc : ({d, P.turn d, P.turn⁻¹ d} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, hne1, hne2, or_self, not_false_eq_true]),
        Finset.card_pair hne3]
  rw [hc]; exact le_of_eq h3
lemma _z150 {P : PMap α} {d : α} (hd : d ∈ P.outside) :
    P.face d ∈ P.outside := by
  simp only [outside, mem_porbit] at hd ⊢
  exact Equiv.Perm.sameCycle_apply_right.mpr hd
lemma _z77 {P : PMap α} {d : α} (hd : d ∈ P.outside) :
    P.face⁻¹ d ∈ P.outside := by
  simp only [outside, mem_porbit] at hd ⊢
  simpa [Equiv.Perm.coe_inv] using hd
theorem _z213 {P : PMap α} (hP : P.IsWeakPatch)
    (hL4 : 4 ≤ P.outside.card) {w : α} (hw : w ∈ P.outside) (hw2 : P.deg w = 2) :
    ¬ ∃ e : α, P.turn.SameCycle e (P.flip w) ∧ P.turn.SameCycle (P.flip e) (P.flip (P.turn w)) := by
  rintro ⟨e, he1, he2⟩
  have htw : P.turn w = P.flip (P.face⁻¹ w) := by
    rw [← _z59 hw2, _z60 hP]
  have hftw : P.flip (P.turn w) = P.face⁻¹ w := by rw [htw, _z130 hP]
  rw [hftw] at he2
  have hfw_sc : P.turn.SameCycle (P.flip w) (P.face w) := by
    rw [_z65]
    exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
  have he_fw : P.turn.SameCycle e (P.face w) := he1.trans hfw_sc
  have hfw_out : P.face w ∈ P.outside := _z150 hw
  have hpiw_out : P.face⁻¹ w ∈ P.outside := _z77 hw
  by_cases he_out : e ∈ P.outside
  · have heq : e = P.face w :=
      hP.2.2.2.2.2.1 e (P.face w) ((mem_porbit.mp he_out).symm.trans (mem_porbit.mp hfw_out)) he_fw
    subst heq
    have hfe_out : P.face (P.face w) ∈ P.outside := _z150 hfw_out
    have hfe_sc : P.turn.SameCycle (P.face (P.face w)) (P.face⁻¹ w) := by
      have h1 : P.turn.SameCycle (P.face (P.face w)) (P.flip (P.face w)) := by
        rw [_z65]; exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
      exact h1.trans he2
    have hcyc : P.face (P.face w) = P.face⁻¹ w :=
      hP.2.2.2.2.2.1 _ _ ((mem_porbit.mp hfe_out).symm.trans (mem_porbit.mp hpiw_out)) hfe_sc
    have h3 : (P.face ^ 3) w = w := by
      have := congrArg P.face hcyc
      simpa [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv] using this
    have hdvd : (porbit P.face w).card ∣ 3 := (_z40 P.face w).mp h3
    have hle := Nat.le_of_dvd (by decide) hdvd
    rw [_z6 (mem_porbit.mp hw).symm] at hle
    change P.outside.card ≤ 3 at hle
    omega
  · by_cases hfe_out : P.flip e ∈ P.outside
    · have heq : P.flip e = P.face⁻¹ w :=
        hP.2.2.2.2.2.1 _ _ ((mem_porbit.mp hfe_out).symm.trans (mem_porbit.mp hpiw_out)) he2
      have hffe_out : P.face (P.flip e) ∈ P.outside := _z150 hfe_out
      rw [heq, Equiv.Perm.coe_inv, P.face.apply_symm_apply] at hffe_out
      have hsc_w : P.turn.SameCycle w (P.face w) := by
        have h1 : P.turn.SameCycle w e := by
          have : P.face (P.flip e) = P.turn e := _z128 hP e
          rw [heq, Equiv.Perm.coe_inv, P.face.apply_symm_apply] at this
          rw [this]
          exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
        exact h1.trans he_fw
      have hfix : w = P.face w :=
        hP.2.2.2.2.2.1 _ _ ((mem_porbit.mp hw).symm.trans (mem_porbit.mp hfw_out)) hsc_w
      have hdvd : (porbit P.face w).card ∣ 1 := by
        rw [← _z40]; simpa using hfix.symm
      have hle := Nat.le_of_dvd (by decide) hdvd
      rw [_z6 (mem_porbit.mp hw).symm] at hle
      change P.outside.card ≤ 1 at hle
      omega
    ·
      have hfw_deg3 : P.deg (P.face w) = 3 := by
        rcases w_deg_eq hP (P.face w) with h2 | h3
        · have hmem : e ∈ porbit P.turn (P.face w) := mem_porbit.mpr he_fw.symm
          rw [_z137 hP h2, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | heq
          · exact absurd hfw_out he_out
          · have hfw_inv : P.turn (P.face w) = P.flip w := by
              rw [← _z59 h2, ← _z60 hP,
                  Equiv.Perm.coe_inv, P.face.symm_apply_apply]
            rw [hfw_inv] at heq
            have : P.flip e = w := by rw [heq, _z130 hP]
            exact absurd (this ▸ hw) hfe_out
        · exact h3
      have hpiw_deg3 : P.deg (P.face⁻¹ w) = 3 := by
        rcases w_deg_eq hP (P.face⁻¹ w) with h2 | h3
        · have hmem : P.flip e ∈ porbit P.turn (P.face⁻¹ w) := mem_porbit.mpr he2.symm
          rw [_z137 hP h2, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h1
          · exact absurd (h1 ▸ hpiw_out) hfe_out
          · have : P.turn (P.face⁻¹ w) = P.flip (P.face⁻¹ (P.face⁻¹ w)) := by
              rw [← _z59 h2, _z60 hP]
            rw [this] at h1
            have : e = P.face⁻¹ (P.face⁻¹ w) := by
              have := congrArg P.flip h1
              simpa [_z130 hP] using this
            exact absurd (this ▸ _z77 hpiw_out) he_out
        · exact h3
      have he_eq : e = P.turn (P.face w) := by
        have hmem : e ∈ porbit P.turn (P.face w) := mem_porbit.mpr he_fw.symm
        rw [_z121 hP hfw_deg3, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at hmem
        rcases hmem with rfl | h1 | h1
        · exact absurd hfw_out he_out
        · exact h1
        · have hinv : P.turn⁻¹ (P.face w) = P.flip w := by
            rw [← _z60 hP, Equiv.Perm.coe_inv, P.face.symm_apply_apply]
          rw [hinv] at h1
          have : P.flip e = w := by rw [h1, _z130 hP]
          exact absurd (this ▸ hw) hfe_out
      have hfe_eq : P.flip e = P.turn (P.face⁻¹ w) := by
        have hmem : P.flip e ∈ porbit P.turn (P.face⁻¹ w) := mem_porbit.mpr he2.symm
        rw [_z121 hP hpiw_deg3, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact absurd (h1 ▸ hpiw_out) hfe_out
        · exact h1
        · rw [← _z60 hP] at h1
          have : e = P.face⁻¹ (P.face⁻¹ w) := by
            have := congrArg P.flip h1
            simpa [_z130 hP] using this
          exact absurd (this ▸ _z77 hpiw_out) he_out
      have h3cyc : (P.face ^ 3) (P.flip w) = P.flip w := by
        calc (P.face ^ 3) (P.flip w)
            = P.face (P.face (P.face (P.flip w))) := by
                simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
          _ = P.face (P.face (P.flip (P.face⁻¹ w))) := by rw [_z159 hP hw2]
          _ = P.face (P.turn (P.face⁻¹ w)) := by rw [_z128 hP]
          _ = P.face (P.flip e) := by rw [hfe_eq]
          _ = P.turn e := _z128 hP e
          _ = P.turn (P.turn (P.face w)) := by rw [he_eq]
          _ = P.turn⁻¹ (P.face w) := (_z117 hfw_deg3).symm
          _ = P.flip w := by
                rw [← _z60 hP, Equiv.Perm.coe_inv, P.face.symm_apply_apply]
      have hdvd : (porbit P.face (P.flip w)).card ∣ 3 := (_z40 P.face _).mp h3cyc
      have hle : (porbit P.face (P.flip w)).card ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      have hin : porbit P.face (P.flip w) ∈ P.inside := _z205 hP hw
      rcases hP.2.2.2.2.2.2.2 _ hin with h5 | h6 <;> omega
end WeakPatch
end PMap
private lemma _z49 {α : Type*} [Fintype α] [DecidableEq α]
    {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides) :
    P.outside.card = (_z0 sides).length := by
  simpa [PMap.bdyWord] using congrArg List.length hP.2
private lemma _z155 {α : Type*} [Fintype α] [DecidableEq α]
    {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (m : ℕ) (hm : m < (_z0 sides).length) :
    P.deg ((P.face ^ m) P.root) = (_z0 sides)[m] := by
  have hL := _z49 hP
  have hget := congrArg (fun l => l[m]?) hP.2
  rw [List.getElem?_eq_getElem hm] at hget
  have hm' : m < P.outside.card := by omega
  simp only [PMap.bdyWord, List.getElem?_map, List.getElem?_range hm', Option.map_some] at hget
  exact Option.some.inj hget
private lemma _z109 {α : Type*} [Fintype α] [DecidableEq α]
    {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    ∀ m : ℕ, (∀ t, 1 ≤ t → t ≤ m → P.deg ((P.face ^ t) d) = 2) →
      porbit P.face (P.flip ((P.face ^ m) d)) = porbit P.face (P.flip d)
  | 0, _ => by simp
  | m + 1, hdeg => by
    have hsame := PMap._z120 hP (hdeg (m + 1) (by omega) le_rfl)
    have hprev : P.face⁻¹ ((P.face ^ (m + 1)) d) = (P.face ^ m) d := by
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, P.face.symm_apply_apply]
    rw [hprev] at hsame
    exact hsame.trans (_z109 hP d m fun t h1 h2 => hdeg t h1 (by omega))
private lemma side_succ (a : ℕ) : side (a + 1) = side a ++ [2, 3] := by
  simp only [side, List.replicate_succ', List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.cons_append]
private lemma _z92 (a j : ℕ) (hj : j < (side a).length) :
    (side a)[j] = 3 ↔ j % 2 = 0 ∧ 2 ≤ j := by
  induction a generalizing j with
  | zero =>
    have hj0 : j = 0 := by simp [PMap._z19] at hj; omega
    subst hj0; simp [side]
  | succ a ih =>
    rw [PMap._z19] at hj
    by_cases hlt : j < (side a).length
    · have hget : (side (a + 1))[j]'(by rw [PMap._z19]; omega) = (side a)[j] := by
        simp only [side_succ]; exact List.getElem_append_left hlt
      rw [hget]; exact ih j hlt
    · rw [PMap._z19] at hlt
      have hget : (side (a + 1))[j]'(by rw [PMap._z19]; omega) =
          ([2, 3] : List ℕ)[j - (2 * a + 1)]'(by simp; omega) := by
        simp only [side_succ]
        rw [List.getElem_append_right (by rw [PMap._z19]; omega)]
        congr 1; rw [PMap._z19]
      rw [hget]
      have hcases : j = 2 * a + 1 ∨ j = 2 * a + 2 := by omega
      rcases hcases with rfl | rfl
      · have : 2 * a + 1 - (2 * a + 1) = 0 := by omega
        simp only [this, List.getElem_cons_zero]; omega
      · have : 2 * a + 2 - (2 * a + 1) = 1 := by omega
        simp only [this, List.getElem_cons_succ, List.getElem_cons_zero, true_iff]; omega
private lemma _z100 (sides : List ℕ) {x : ℕ}
    (hx : x ∈ _z0 sides) : x = 2 ∨ x = 3 := by
  simp only [_z0, List.mem_flatten, List.mem_map] at hx
  rcases hx with ⟨l, ⟨s, _, rfl⟩, hxl⟩
  exact PMap._z119 s hxl
private lemma mem_threePositions_iff (sides : List ℕ) (j : ℕ) :
    j ∈ PMap._z3 sides ↔
      ∃ hj : j < (_z0 sides).length, (_z0 sides)[j] = 3 := by
  simp only [PMap._z3, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hj, h3⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at h3
    exact ⟨hj, h3⟩
  · rintro ⟨hj, h3⟩
    refine ⟨hj, ?_⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact h3
private lemma _z237 (sides : List ℕ) {i j : ℕ}
    (hi : i < (_z0 sides).length) (hj : j < (_z0 sides).length) :
    (_z0 sides)[i] = (_z0 sides)[j] ↔
      (i ∈ PMap._z3 sides ↔ j ∈ PMap._z3 sides) := by
  have hi23 := _z100 sides (List.getElem_mem hi)
  have hj23 := _z100 sides (List.getElem_mem hj)
  rw [mem_threePositions_iff, mem_threePositions_iff]
  constructor
  · intro heq; constructor <;> rintro ⟨_, h⟩
    · exact ⟨hj, heq ▸ h⟩
    · exact ⟨hi, heq.trans h⟩
  · intro hiff
    rcases hi23 with hi2 | hi3 <;> rcases hj23 with hj2 | hj3
    · rw [hi2, hj2]
    · exfalso; obtain ⟨_, h⟩ := hiff.mpr ⟨hj, hj3⟩; omega
    · exfalso; obtain ⟨_, h⟩ := hiff.mp ⟨hi, hi3⟩; omega
    · rw [hi3, hj3]
private lemma _z115 : PMap._z3 [] = [] := rfl
private lemma _z149 (a : ℕ) (rest : List ℕ) (j : ℕ) :
    j ∈ PMap._z3 (a :: rest) ↔
      (j % 2 = 0 ∧ 2 ≤ j ∧ j ≤ 2 * a) ∨
      (2 * a + 1 ≤ j ∧ j - (2 * a + 1) ∈ PMap._z3 rest) := by
  have hcat : _z0 (a :: rest) = side a ++ _z0 rest := by
    simp [_z0]
  rw [mem_threePositions_iff, mem_threePositions_iff]
  by_cases hlt : j < 2 * a + 1
  · constructor
    · rintro ⟨hj, h3⟩
      left
      have hget : (_z0 (a :: rest))[j] = (side a)[j]'(by rw [PMap._z19]; omega) := by
        simp only [hcat]; exact List.getElem_append_left (by rw [PMap._z19]; omega)
      rw [hget, _z92] at h3
      omega
    · rintro (⟨he, h2, hle⟩ | ⟨hge, _⟩)
      · refine ⟨by rw [hcat, List.length_append, PMap._z19]; omega, ?_⟩
        have hget : (_z0 (a :: rest))[j]'(by rw [hcat, List.length_append, PMap._z19]; omega) =
            (side a)[j]'(by rw [PMap._z19]; omega) := by
          simp only [hcat]; exact List.getElem_append_left (by rw [PMap._z19]; omega)
        rw [hget, _z92]; omega
      · omega
  · constructor
    · rintro ⟨hj, h3⟩
      right
      have hj' : j - (2 * a + 1) < (_z0 rest).length := by
        rw [hcat, List.length_append, PMap._z19] at hj; omega
      refine ⟨by omega, hj', ?_⟩
      have hget : (_z0 (a :: rest))[j] = (_z0 rest)[j - (2 * a + 1)] := by
        simp only [hcat]
        rw [List.getElem_append_right (by rw [PMap._z19]; omega)]
        congr 1; rw [PMap._z19]
      rw [← hget]; exact h3
    · rintro (⟨_, _, hle⟩ | ⟨hge, hj', h3⟩)
      · omega
      · refine ⟨by rw [hcat, List.length_append, PMap._z19]; omega, ?_⟩
        have hget : (_z0 (a :: rest))[j]'(by rw [hcat, List.length_append, PMap._z19]; omega) =
            (_z0 rest)[j - (2 * a + 1)] := by
          simp only [hcat]
          rw [List.getElem_append_right (by rw [PMap._z19]; omega)]
          congr 1; rw [PMap._z19]
        rw [hget]; exact h3
private lemma _z216 {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMap α) (sides : List ℕ) (p : Fin sides.sum) (hp : p.val = 0) :
    PMap.bdyDart P sides p = P.root := by
  unfold PMap.bdyDart
  split
  · rfl
  · omega
private lemma _z217 {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMap α) (sides : List ℕ) (p : Fin sides.sum) (k : ℕ) (hp : p.val = k + 1) :
    PMap.bdyDart P sides p =
      (P.face ^ ((PMap._z3 sides)[k]'(by rw [PMap._z2]; have := p.isLt; omega))) P.root := by
  unfold PMap.bdyDart
  split
  · omega
  · rename_i k' hk'
    have hkk : k' = k := by omega
    subst hkk; rfl
private lemma _z47 (a : ℕ) (rest : List ℕ) :
    PMap._z3 (a :: rest) =
      ((List.range a).map fun i => 2 * i + 2) ++
        (PMap._z3 rest).map (· + (2 * a + 1)) := by
  have hcat : _z0 (a :: rest) = side a ++ _z0 rest := by
    simp [_z0]
  have hsa : (side a).length = 2 * a + 1 := PMap._z19 a
  have hlen : (_z0 (a :: rest)).length =
      (2 * a + 1) + (_z0 rest).length := by
    rw [hcat, List.length_append, hsa]
  unfold PMap._z3
  rw [hlen, List.range_add, List.filter_append]
  congr 1
  · have hleft : ∀ j ∈ List.range (2 * a + 1),
        ((_z0 (a :: rest))[j]?.getD 0 == 3) =
          ((side a)[j]?.getD 0 == 3) := by
      intro j hj; rw [List.mem_range] at hj
      rw [hcat, List.getElem?_append_left (by omega)]
    rw [List.filter_congr fun j hj => hleft j hj]
    clear hleft hcat hlen hsa
    induction a with
    | zero => simp [side]
    | succ a ih =>
      have hrange : 2 * (a + 1) + 1 = (2 * a + 1) + 2 := by omega
      conv_rhs => rw [List.range_succ, List.map_append]
      rw [hrange, List.range_add, List.filter_append]
      congr 1
      · refine (List.filter_congr fun j hj => ?_).trans ih
        rw [List.mem_range] at hj
        rw [side_succ, List.getElem?_append_left (by rw [PMap._z19]; omega)]
      · have hr2 : List.range 2 = [0, 1] := rfl
        rw [hr2]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, add_zero]
        have h0 : (side (a + 1))[2 * a + 1]? = some 2 := by
          rw [side_succ, List.getElem?_append_right (by rw [PMap._z19])]
          rw [PMap._z19, show 2 * a + 1 - (2 * a + 1) = 0 by omega]; rfl
        have h1 : (side (a + 1))[2 * a + 1 + 1]? = some 3 := by
          rw [side_succ, List.getElem?_append_right (by rw [PMap._z19]; omega)]
          rw [PMap._z19, show 2 * a + 1 + 1 - (2 * a + 1) = 1 by omega]; rfl
        rw [h0, h1]; simp
  · rw [List.filter_map]
    have hcomp : ((fun j => (_z0 (a :: rest))[j]?.getD 0 == 3) ∘ (2 * a + 1 + ·)) =
        (fun j => (_z0 rest)[j]?.getD 0 == 3) := by
      funext j
      simp only [Function.comp_apply, hcat]
      rw [List.getElem?_append_right (by omega), hsa, show 2 * a + 1 + j - (2 * a + 1) = j by omega]
    rw [hcomp]
    refine List.map_congr_left fun x _ => ?_; omega
private lemma _z35 {sides : List ℕ} (k : ℕ)
    (hk : k < (PMap._z3 sides).length) :
    (PMap._z3 sides)[k] < (_z0 sides).length :=
  ((mem_threePositions_iff sides _).mp (List.getElem_mem hk)).1
private lemma _z214 {sides : List ℕ} {j : ℕ}
    (hj : j < (_z0 sides).length) (hnot : j ∉ PMap._z3 sides) :
    (_z0 sides)[j] = 2 := by
  rcases _z100 sides (List.getElem_mem hj) with h2 | h3
  · exact h2
  · exact absurd ((mem_threePositions_iff sides j).mpr ⟨hj, h3⟩) hnot
private abbrev rerootMap (k : ℕ) (M : MapData) : MapData :=
  { M with root := (face M ^ k) M.root }
lemma _z52 (k : ℕ) (M : MapData) :
    (PMap.toPMap (rerootMap k M)).outside = (PMap.toPMap M).outside := by
  change porbit (face M) ((face M ^ k) M.root) = porbit (face M) M.root
  exact _z6 (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
lemma _z69 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch) :
    (PMap.toPMap (rerootMap k M)).IsBasePatch := by
  have hout := _z52 k M
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · intro d
    rcases h9 d with h3d | ⟨h2d, e, he, hsc⟩
    · exact Or.inl h3d
    · exact Or.inr ⟨h2d, e, hout.symm ▸ he, hsc⟩
  · intro F hF
    have hin : (PMap.toPMap (rerootMap k M)).inside = (PMap.toPMap M).inside := by
      simp only [PMap.inside, hout]; rfl
    exact h10 F (hin ▸ hF)
lemma _z208 (k : ℕ) (M : MapData) (i : ℕ)
    (hi : i < (PMap.toPMap M).outside.card) :
    (PMap.toPMap (rerootMap k M)).deg ((face M ^ i) (rerootMap k M).root) =
      (PMap.toPMap M).deg ((face M ^ ((k + i) % (PMap.toPMap M).outside.card)) M.root) := by
  change (PMap.toPMap M).deg ((face M ^ i) ((face M ^ k) M.root)) = _
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm i k]
  congr 1
  rw [_z8]
  exact (Nat.mod_modEq (k + i) _).symm
private abbrev rotateMap (a : ℕ) (M : MapData) : MapData := rerootMap (2 * a + 1) M
private abbrev rotateBackMap (a : ℕ) (rest : List ℕ) (M : MapData) : MapData :=
  rerootMap (_z0 rest).length M
private lemma _z17 {l1 l2 : List ℕ} (hl : l1 = l2) {i j : ℕ} (hij : i = j)
    (hi : i < l1.length) (hj : j < l2.length) : l1[i] = l2[j] := by
  subst hl hij; rfl
private lemma _z183 {M : MapData} {sides target : List ℕ}
    (hM : (PMap.toPMap M).IsKPatch sides) (k : ℕ)
    (hlen : target.length = (_z0 sides).length)
    (hget : ∀ i (hi : i < target.length),
      (_z0 sides)[(k + i) % (_z0 sides).length]'(Nat.mod_lt _ (by omega)) =
        target[i]) :
    (PMap.toPMap (rerootMap k M)).bdyWord (rerootMap k M).root = target := by
  have hL := _z49 hM
  have hout := _z52 k M
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp only [PMap.bdyWord, List.length_map, List.length_range]
    rw [hout, hL, ← hlen]
  · simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
    have hiM : i < (PMap.toPMap M).outside.card := by omega
    change (PMap.toPMap (rerootMap k M)).deg ((face M ^ i) (rerootMap k M).root) = target[i]
    rw [_z208 k M i hiM, hL]
    change (PMap.toPMap M).deg (((PMap.toPMap M).face ^ ((k + i) % (_z0 sides).length))
      (PMap.toPMap M).root) = target[i]
    rw [_z155 hM _ (Nat.mod_lt _ (by omega))]
    exact hget i hi2
lemma _z36 (a : ℕ) (rest : List ℕ) (M : MapData)
    (hM : (PMap.toPMap M).IsKPatch (a :: rest)) :
    (PMap.toPMap (rotateMap a M)).IsKPatch (rest ++ [a]) := by
  refine ⟨_z69 (2 * a + 1) M hM.1, ?_⟩
  have hcat1 : _z0 (a :: rest) = side a ++ _z0 rest := by
    simp [_z0]
  have hcat2 : _z0 (rest ++ [a]) = _z0 rest ++ side a := by
    simp [_z0]
  have hsa : (side a).length = 2 * a + 1 := PMap._z19 a
  have hlen : (_z0 (rest ++ [a])).length =
      (_z0 (a :: rest)).length := by
    rw [hcat1, hcat2, List.length_append, List.length_append, add_comm]
  refine _z183 hM (2 * a + 1) hlen fun i hi => ?_
  set rlen := (_z0 rest).length
  have hL1 : (_z0 (a :: rest)).length = 2 * a + 1 + rlen := by
    rw [hcat1, List.length_append, hsa]
  by_cases hir : i < rlen
  · have hmod : (2 * a + 1 + i) % (_z0 (a :: rest)).length = 2 * a + 1 + i :=
      Nat.mod_eq_of_lt (by omega)
    calc (_z0 (a :: rest))[(2 * a + 1 + i) % (_z0 (a :: rest)).length]'(Nat.mod_lt _ (by omega))
        = (side a ++ _z0 rest)[2 * a + 1 + i]'(by rw [List.length_append, hsa]; omega) :=
            _z17 hcat1 hmod _ _
      _ = (_z0 rest)[i]'hir := by
            rw [List.getElem_append_right (by rw [hsa]; omega)]; congr 1; rw [hsa]; omega
      _ = (_z0 rest ++ side a)[i]'(by rw [List.length_append, hsa]; omega) :=
            (List.getElem_append_left hir).symm
      _ = (_z0 (rest ++ [a]))[i]'hi := _z17 hcat2.symm rfl _ _
  · have hmod : (2 * a + 1 + i) % (_z0 (a :: rest)).length = i - rlen := by
      have heq : 2 * a + 1 + i = (i - rlen) + (2 * a + 1 + rlen) := by omega
      rw [hL1, heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    calc (_z0 (a :: rest))[(2 * a + 1 + i) % (_z0 (a :: rest)).length]'(Nat.mod_lt _ (by omega))
        = (side a ++ _z0 rest)[i - rlen]'(by rw [List.length_append, hsa]; omega) :=
            _z17 hcat1 hmod _ _
      _ = (side a)[i - rlen]'(by rw [hsa]; omega) := List.getElem_append_left (by rw [hsa]; omega)
      _ = (_z0 rest ++ side a)[i]'(by rw [List.length_append, hsa]; omega) :=
            (List.getElem_append_right (by omega)).symm
      _ = (_z0 (rest ++ [a]))[i]'hi := _z17 hcat2.symm rfl _ _
lemma _z230 (a : ℕ) (rest : List ℕ) (M : MapData)
    (hM : (PMap.toPMap M).IsKPatch (rest ++ [a])) :
    (PMap.toPMap (rotateBackMap a rest M)).IsKPatch (a :: rest) := by
  refine ⟨_z69 _ M hM.1, ?_⟩
  have hcat1 : _z0 (a :: rest) = side a ++ _z0 rest := by
    simp [_z0]
  have hcat2 : _z0 (rest ++ [a]) = _z0 rest ++ side a := by
    simp [_z0]
  have hsa : (side a).length = 2 * a + 1 := PMap._z19 a
  set rlen := (_z0 rest).length
  have hlen : (_z0 (a :: rest)).length =
      (_z0 (rest ++ [a])).length := by
    rw [hcat1, hcat2, List.length_append, List.length_append, add_comm]
  refine _z183 hM rlen hlen fun i hi => ?_
  have hL2 : (_z0 (rest ++ [a])).length = rlen + (2 * a + 1) := by
    rw [hcat2, List.length_append, hsa]
  by_cases hia : i < 2 * a + 1
  · have hmod : (rlen + i) % (_z0 (rest ++ [a])).length = rlen + i :=
      Nat.mod_eq_of_lt (by omega)
    calc (_z0 (rest ++ [a]))[(rlen + i) % (_z0 (rest ++ [a])).length]'(Nat.mod_lt _ (by omega))
        = (_z0 rest ++ side a)[rlen + i]'(by rw [List.length_append, hsa]; omega) :=
            _z17 hcat2 hmod _ _
      _ = (side a)[i]'(by rw [hsa]; omega) := by
            rw [List.getElem_append_right (by omega)]; congr 1; omega
      _ = (side a ++ _z0 rest)[i]'(by rw [List.length_append, hsa]; omega) :=
            (List.getElem_append_left (by rw [hsa]; omega)).symm
      _ = (_z0 (a :: rest))[i]'hi := _z17 hcat1.symm rfl _ _
  · have hmod : (rlen + i) % (_z0 (rest ++ [a])).length = i - (2 * a + 1) := by
      have heq : rlen + i = (i - (2 * a + 1)) + (rlen + (2 * a + 1)) := by omega
      rw [hL2, heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    calc (_z0 (rest ++ [a]))[(rlen + i) % (_z0 (rest ++ [a])).length]'(Nat.mod_lt _ (by omega))
        = (_z0 rest ++ side a)[i - (2 * a + 1)]'(by rw [List.length_append, hsa]; omega) :=
            _z17 hcat2 hmod _ _
      _ = (_z0 rest)[i - (2 * a + 1)]'(by omega) := List.getElem_append_left (by omega)
      _ = (side a ++ _z0 rest)[i]'(by rw [List.length_append, hsa]; omega) := by
            rw [List.getElem_append_right (by rw [hsa]; omega)]; congr 1; rw [hsa]
      _ = (_z0 (a :: rest))[i]'hi := _z17 hcat1.symm rfl _ _
lemma _z106 (k : ℕ) {M N : MapData} (hMN : MarkedIso M N) :
    MarkedIso (rerootMap k M) (rerootMap k N) := by
  rcases hMN with ⟨h, hf, ht, hr⟩
  have hfc : ∀ d, h (face M d) = face N (h d) := fun d => by simp [face, hf, ht]
  exact ⟨h, hf, ht, by change h ((face M ^ k) M.root) = (face N ^ k) N.root; rw [_z30 h _ _ hfc, hr]⟩
private noncomputable def _z16 (a : ℕ) (rest : List ℕ) :
    _z18 (a :: rest) ≃ _z18 (rest ++ [a]) where
  toFun := Quotient.map (fun P => ⟨rotateMap a P.val, _z36 a rest P.val P.property⟩)
    (fun _ _ h => _z106 (2 * a + 1) h)
  invFun := Quotient.map
    (fun P => ⟨rotateBackMap a rest P.val, _z230 a rest P.val P.property⟩)
    (fun _ _ h => _z106 _ h)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_⟩
      change (face P.val ^ (_z0 rest).length) ((face P.val ^ (2 * a + 1)) P.val.root) = P.val.root
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hL : (_z0 rest).length + (2 * a + 1) = (PMap.toPMap P.val).outside.card := by
        rw [_z49 P.property]; simp [_z0, PMap._z19]; omega
      rw [hL]; exact _z13 (face P.val) P.val.root
  right_inv y := by
    induction y using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_⟩
      change (face P.val ^ (2 * a + 1)) ((face P.val ^ (_z0 rest).length) P.val.root) = P.val.root
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hL : (2 * a + 1) + (_z0 rest).length = (PMap.toPMap P.val).outside.card := by
        rw [_z49 P.property]; simp [_z0, PMap._z19]; omega
      rw [hL]; exact _z13 (face P.val) P.val.root
lemma _z219 (a : ℕ) (rest : List ℕ) (x : _z18 (a :: rest)) :
    _z66 (_z16 a rest x) ↔ _z66 x := by
  induction x using Quotient.inductionOn with
  | _ P =>
    change HasRimPent (rotateMap a P.val) ↔ HasRimPent P.val
    have hout : outside (rotateMap a P.val) = outside P.val := by
      unfold rotateMap; simpa only [PMap._z31] using _z52 (2 * a + 1) P.val
    have hin : inside (rotateMap a P.val) = inside P.val := by simp only [inside, hout]; rfl
    simp only [HasRimPent, hout, hin]
private abbrev reflectMap (k : ℕ) (M : MapData) : MapData :=
  { size := M.size, flip := M.flip, turn := M.turn⁻¹, root := M.flip ((face M ^ k) M.root) }
@[simp] lemma reflectMap_size (k : ℕ) (M : MapData) : (reflectMap k M).size = M.size := rfl
@[simp] lemma reflectMap_flip (k : ℕ) (M : MapData) : (reflectMap k M).flip = M.flip := rfl
@[simp] lemma reflectMap_turn (k : ℕ) (M : MapData) : (reflectMap k M).turn = M.turn⁻¹ := rfl
@[simp] lemma reflectMap_root (k : ℕ) (M : MapData) :
    (reflectMap k M).root = M.flip ((face M ^ k) M.root) := rfl
lemma _z51 (k : ℕ) (M : MapData) (hflip : ∀ d, M.flip (M.flip d) = d) (d : Fin M.size) :
    M.flip (face (reflectMap k M) d) = (face M)⁻¹ (M.flip d) := by
  have hfinv : M.flip⁻¹ = M.flip := by
    apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
  change M.flip (M.turn⁻¹ (M.flip d)) = (M.turn * M.flip)⁻¹ (M.flip d)
  rw [mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
lemma _z67 (k m : ℕ) (M : MapData) (hflip : ∀ d, M.flip (M.flip d) = d) (d : Fin M.size) :
    M.flip ((face (reflectMap k M) ^ m) d) = ((face M)⁻¹ ^ m) (M.flip d) :=
  _z30 M.flip (face (reflectMap k M)) (face M)⁻¹ (_z51 k M hflip) m d
lemma _z231 (k : ℕ) (M : MapData) (hflip : ∀ d, M.flip (M.flip d) = d) :
    reflectMap k (reflectMap k M) = M := by
  rcases M with ⟨size, flip, turn, root⟩
  have hroot : flip ((face (reflectMap k ⟨size, flip, turn, root⟩) ^ k)
      (flip ((face ⟨size, flip, turn, root⟩ ^ k) root))) = root := by
    rw [_z67 k k ⟨size, flip, turn, root⟩ hflip, hflip]
    change (((face ⟨size, flip, turn, root⟩)⁻¹ ^ k) ((face ⟨size, flip, turn, root⟩ ^ k) root)) = root
    rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  simp only [reflectMap, inv_inv]; congr 1
lemma _z73 (k : ℕ) (M : MapData) (hflip : ∀ d, M.flip (M.flip d) = d) :
    (PMap.toPMap (reflectMap k M)).outside.map M.flip.toEmbedding = (PMap.toPMap M).outside := by
  have hfc := _z51 k M hflip
  have hpm := _z124 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc (reflectMap k M).root
  rw [reflectMap_root, hflip, _z142] at hpm
  exact hpm.trans (_z6 (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm)
lemma _z103 (k : ℕ) (M : MapData) (hflip : ∀ d, M.flip (M.flip d) = d) :
    (PMap.toPMap (reflectMap k M)).outside.card = (PMap.toPMap M).outside.card := by
  rw [← _z73 k M hflip, Finset.card_map]
lemma _z112 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch) :
    (PMap.toPMap (reflectMap k M)).IsBasePatch := by
  have hflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
  have hfc := _z51 k M hflip
  have hout_map := _z73 k M hflip
  have hout_iff : ∀ d, d ∈ (PMap.toPMap (reflectMap k M)).outside ↔ M.flip d ∈ (PMap.toPMap M).outside := by
    intro d; rw [← hout_map, Finset.mem_map]
    exact ⟨fun hd => ⟨d, hd, rfl⟩, fun ⟨x, hx, hfx⟩ => M.flip.injective hfx ▸ hx⟩
  have hdeg : ∀ d, (PMap.toPMap (reflectMap k M)).deg d = (PMap.toPMap M).deg d := fun d => by
    show (porbit M.turn⁻¹ d).card = (porbit M.turn d).card
    rw [_z142]
  have hturn_sc : ∀ d e, M.turn⁻¹.SameCycle d e ↔ M.turn.SameCycle d e := fun _ _ => Equiv.Perm.sameCycle_inv
  have hadj : ∀ d e, (PMap.toPMap (reflectMap k M)).adj d e ↔ (PMap.toPMap M).adj d e := fun d e => by
    show (M.turn⁻¹.SameCycle d e ∨ M.flip d = e) ↔ (M.turn.SameCycle d e ∨ M.flip d = e)
    rw [hturn_sc]
  have havoid : ∀ v d e, (PMap.toPMap (reflectMap k M)).avoid v d e ↔ (PMap.toPMap M).avoid v d e := fun v d e => by
    show (¬ M.turn⁻¹.SameCycle v d ∧ ¬ M.turn⁻¹.SameCycle v e ∧ (PMap.toPMap (reflectMap k M)).adj d e) ↔
      (¬ M.turn.SameCycle v d ∧ ¬ M.turn.SameCycle v e ∧ (PMap.toPMap M).adj d e)
    rw [hturn_sc, hturn_sc, hadj]
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d; show ¬ M.turn⁻¹.SameCycle d (M.flip d); rw [hturn_sc]; exact h2 d
  · intro d e hde hfde
    exact h3 d e ((hturn_sc d e).mp hde) ((hturn_sc _ _).mp hfde)
  · intro d e
    exact @Relation.ReflTransGen.mono (Fin M.size) (PMap.toPMap M).adj (PMap.toPMap (reflectMap k M)).adj
      (fun _ _ h => (hadj _ _).mpr h) d e (h4 d e)
  · show 3 ≤ (porbits M.turn⁻¹).card; rw [_z259]; exact h5
  · intro v d e hvd hve
    exact @Relation.ReflTransGen.mono (Fin M.size) ((PMap.toPMap M).avoid v) ((PMap.toPMap (reflectMap k M)).avoid v)
      (fun _ _ h => (havoid v _ _).mpr h) d e
      (h6 v d e (fun h => hvd ((hturn_sc v d).mpr h)) (fun h => hve ((hturn_sc v e).mpr h)))
  · show (porbits M.turn⁻¹).card + (porbits (face (reflectMap k M))).card = Fintype.card (Fin M.size) / 2 + 2
    have hfp := _z94 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc
    rw [_z259] at hfp
    rw [_z259, hfp]; exact h7
  · intro d e hfde htde
    have hfde' : (face M).SameCycle (M.flip d) (M.flip e) :=
      Equiv.Perm.sameCycle_inv.mp ((_z23 M.flip _ _ hfc d e).mp hfde)
    have htde' : M.turn.SameCycle d e := (hturn_sc d e).mp htde
    have hfd : face M (M.flip d) = M.turn d := by simp [face, hflip]
    have hfe : face M (M.flip e) = M.turn e := by simp [face, hflip]
    have hsc1 : (face M).SameCycle (M.turn d) (M.turn e) := by
      rw [← hfd, ← hfe]
      exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.sameCycle_apply_right.mpr hfde')
    have hsc2 : M.turn.SameCycle (M.turn d) (M.turn e) :=
      Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.sameCycle_apply_right.mpr htde')
    exact M.turn.injective (h8 (M.turn d) (M.turn e) hsc1 hsc2)
  · intro d; rw [hdeg]
    rcases h9 d with h3d | ⟨h2d, e, heout, htde⟩
    · exact Or.inl h3d
    · right; refine ⟨h2d, M.flip ((face M)⁻¹ e), ?_, ?_⟩
      · rw [hout_iff, hflip]
        have hsc_e : (face M).SameCycle M.root e := mem_porbit.mp heout
        have hsc_e2 : (face M).SameCycle M.root (face M ((face M)⁻¹ e)) := by
          rw [Equiv.Perm.coe_inv, (face M).apply_symm_apply]; exact hsc_e
        exact mem_porbit.mpr (Equiv.Perm.sameCycle_apply_right.mp hsc_e2)
      · show M.turn⁻¹.SameCycle d (M.flip ((face M)⁻¹ e)); rw [hturn_sc]
        have hfe : M.turn (M.flip ((face M)⁻¹ e)) = e := by
          change M.turn (M.flip ((M.turn * M.flip)⁻¹ e)) = e
          have hfinv : M.flip⁻¹ = M.flip := by
            apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
          rw [mul_inv_rev, hfinv, Equiv.Perm.mul_apply, hflip, Equiv.Perm.coe_inv, M.turn.apply_symm_apply]
        have hsc_fe : M.turn.SameCycle (M.flip ((face M)⁻¹ e)) e := by
          conv_rhs => rw [← hfe]
          exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
        exact htde.trans hsc_fe.symm
  · intro F hFin
    rw [PMap.inside, Finset.mem_erase] at hFin
    rcases Finset.mem_image.mp hFin.2 with ⟨d, _, rfl⟩
    have hcard := _z64 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc d
    rw [_z142] at hcard
    change (porbit (face (reflectMap k M)) d).card = 5 ∨ (porbit (face (reflectMap k M)) d).card = 6
    rw [hcard]
    apply h10
    rw [PMap.inside, Finset.mem_erase]
    refine ⟨fun heq => hFin.1 ?_, _z21 (face M) (M.flip d)⟩
    have hmem : M.flip d ∈ (PMap.toPMap M).outside := heq ▸ _z11 (face M) (M.flip d)
    exact _z6 (mem_porbit.mp ((hout_iff d).mpr hmem)).symm
lemma _z85 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch)
    (m : ℕ) (hm : m < (PMap.toPMap M).outside.card) :
    (PMap.toPMap (reflectMap k M)).deg
      (((PMap.toPMap (reflectMap k M)).face ^ m) (PMap.toPMap (reflectMap k M)).root) =
      (PMap.toPMap M).deg
        (((PMap.toPMap M).face ^ ((k + (PMap.toPMap M).outside.card + 1 - m) % (PMap.toPMap M).outside.card))
          (PMap.toPMap M).root) := by
  have hflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
  set L := (PMap.toPMap M).outside.card
  have hcard : (porbit (face M) M.root).card = L := rfl
  have hpow : (face (reflectMap k M) ^ m) (reflectMap k M).root =
      M.flip (((face M)⁻¹ ^ m) ((face M ^ k) M.root)) := by
    apply M.flip.injective
    rw [_z67 k m M hflip, reflectMap_root, hflip, hflip]
  show (porbit M.turn⁻¹ ((face (reflectMap k M) ^ m) (reflectMap k M).root)).card = _
  rw [_z142, hpow]
  set z := ((face M)⁻¹ ^ m) ((face M ^ k) M.root)
  have hdeg_flip : (porbit M.turn (M.flip z)).card = (porbit M.turn (face M z)).card := by
    congr 1; exact (_z46 M.turn (M.flip z)).symm
  rw [hdeg_flip]
  have hz : face M z = (face M ^ ((k + L + 1 - m) % L)) M.root := by
    have h1 : face M z = (face M ^ (k + L + 1 - m)) M.root := by
      apply (face M ^ m).injective
      conv_rhs =>
        rw [← Equiv.Perm.mul_apply, ← pow_add,
          show m + (k + L + 1 - m) = (k + 1) + (porbit (face M) M.root).card by omega,
          pow_add, Equiv.Perm.mul_apply, _z13]
      dsimp only [z]; rw [inv_pow]
      have hcomm : face M ^ m * face M = face M * face M ^ m :=
        (pow_succ (face M) m).symm.trans (pow_succ' (face M) m)
      rw [← Equiv.Perm.mul_apply (face M ^ m), hcomm, Equiv.Perm.mul_apply,
        ← Equiv.Perm.mul_apply (face M ^ m), mul_inv_cancel, Equiv.Perm.one_apply,
        ← Equiv.Perm.mul_apply, ← pow_succ']
    rw [h1, _z8, hcard]; exact (Nat.mod_modEq _ L).symm
  rw [hz]; rfl
lemma _z292 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch)
    (m : ℕ) (hm : m < (PMap.toPMap M).outside.card) :
    (porbit (face (reflectMap k M))
      ((reflectMap k M).flip ((face (reflectMap k M) ^ m) (reflectMap k M).root))).card =
      (porbit (face M) (M.flip ((face M ^ ((k + (PMap.toPMap M).outside.card - m) %
        (PMap.toPMap M).outside.card)) M.root))).card := by
  have hflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
  set L := (PMap.toPMap M).outside.card
  have hcard : (porbit (face M) M.root).card = L := rfl
  have hfc := _z51 k M hflip
  have h1 := _z64 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc
    (M.flip ((face (reflectMap k M) ^ m) (reflectMap k M).root))
  rw [_z142] at h1
  rw [reflectMap_flip, h1, hflip]
  have hpow : (face (reflectMap k M) ^ m) (reflectMap k M).root =
      M.flip (((face M)⁻¹ ^ m) ((face M ^ k) M.root)) := by
    apply M.flip.injective
    rw [_z67 k m M hflip, reflectMap_root, hflip, hflip]
  rw [hpow]
  have hpow2 : ((face M)⁻¹ ^ m) ((face M ^ k) M.root) = (face M ^ ((k + L - m) % L)) M.root := by
    have hstep : ((face M)⁻¹ ^ m) ((face M ^ k) M.root) = (face M ^ (k + L - m)) M.root := by
      apply (face M ^ m).injective
      conv_rhs =>
        rw [← Equiv.Perm.mul_apply, ← pow_add,
          show m + (k + L - m) = k + (porbit (face M) M.root).card by omega,
          pow_add, Equiv.Perm.mul_apply, _z13]
      rw [inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hstep, _z8, hcard]; exact (Nat.mod_modEq _ L).symm
  rw [hpow2]
lemma _z101 (k : ℕ) {M N : MapData} (hMN : MarkedIso M N) :
    MarkedIso (reflectMap k M) (reflectMap k N) := by
  rcases hMN with ⟨h, hf, ht, hr⟩
  have hfc : ∀ d, h (face M d) = face N (h d) := fun d => by simp [face, hf, ht]
  refine ⟨h, hf, fun d => _z201 h M.turn N.turn ht d, ?_⟩
  show h (M.flip ((face M ^ k) M.root)) = N.flip ((face N ^ k) N.root)
  rw [hf, _z30 h (face M) (face N) hfc, hr]
private lemma _z44 (sides : List ℕ) (k : ℕ)
    (hsym : ∀ m < (_z0 sides).length,
      (k + (_z0 sides).length + 1 - m) % (_z0 sides).length ∈
        PMap._z3 sides ↔ m ∈ PMap._z3 sides)
    (M : MapData) (hM : (PMap.toPMap M).IsKPatch sides) :
    (PMap.toPMap (reflectMap k M)).IsKPatch sides := by
  have hflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1.1 d).1
  have hL := _z49 hM
  have hLc := _z103 k M hflip
  refine ⟨_z112 k M hM.1, List.ext_getElem ?_ fun m hm1 hm2 => ?_⟩
  · simp only [PMap.bdyWord, List.length_map, List.length_range, hLc, hL]
  · simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
    rw [_z85 k M hM.1 m (by omega), hL]
    change (PMap.toPMap M).deg (((PMap.toPMap M).face ^
      ((k + (_z0 sides).length + 1 - m) % (_z0 sides).length))
      (PMap.toPMap M).root) = (_z0 sides)[m]
    rw [_z155 hM _ (Nat.mod_lt _ (by omega))]
    exact (_z237 sides (Nat.mod_lt _ (by omega)) hm2).mpr (hsym m hm2)
private noncomputable def mkReflectEquiv (sides : List ℕ) (k : ℕ)
    (hsym : ∀ m < (_z0 sides).length,
      (k + (_z0 sides).length + 1 - m) % (_z0 sides).length ∈
        PMap._z3 sides ↔ m ∈ PMap._z3 sides) :
    _z18 sides ≃ _z18 sides where
  toFun := Quotient.map (fun P => ⟨reflectMap k P.val, _z44 sides k hsym P.val P.property⟩)
    (fun _ _ h => _z101 k h)
  invFun := Quotient.map (fun P => ⟨reflectMap k P.val, _z44 sides k hsym P.val P.property⟩)
    (fun _ _ h => _z101 k h)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      change MarkedIso (reflectMap k (reflectMap k P.val)) P.val
      rw [_z231 k P.val (fun d => (P.property.1.1 d).1)]
      exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      change MarkedIso (reflectMap k (reflectMap k P.val)) P.val
      rw [_z231 k P.val (fun d => (P.property.1.1 d).1)]
      exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
private lemma sym_3 (s1 s2 : ℕ) :
    ∀ m < (_z0 [s1, s2, s2]).length,
      (2 * s1 + 1 + (_z0 [s1, s2, s2]).length + 1 - m) %
        (_z0 [s1, s2, s2]).length ∈ PMap._z3 [s1, s2, s2] ↔
        m ∈ PMap._z3 [s1, s2, s2] := by
  have hL : (_z0 [s1, s2, s2]).length = 2 * s1 + 4 * s2 + 3 := by
    simp [PMap._z10]; omega
  intro m hm; rw [hL] at hm ⊢
  simp only [_z149, _z115, List.not_mem_nil, and_false, or_false]
  by_cases hle : m ≤ 2 * s1 + 2
  · have hmod : (2 * s1 + 1 + (2 * s1 + 4 * s2 + 3) + 1 - m) % (2 * s1 + 4 * s2 + 3) =
        2 * s1 + 2 - m := by
      have : 2 * s1 + 1 + (2 * s1 + 4 * s2 + 3) + 1 - m = (2 * s1 + 2 - m) + (2 * s1 + 4 * s2 + 3) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · have hmod : (2 * s1 + 1 + (2 * s1 + 4 * s2 + 3) + 1 - m) % (2 * s1 + 4 * s2 + 3) =
        4 * s1 + 4 * s2 + 5 - m := (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    rw [hmod]; omega
private noncomputable def _z26 (s1 s2 : ℕ) : _z18 [s1, s2, s2] ≃ _z18 [s1, s2, s2] :=
  mkReflectEquiv [s1, s2, s2] (2 * s1 + 1) (sym_3 s1 s2)
lemma _z116 (s1 s2 : ℕ) (x : _z18 [s1, s2, s2]) :
    _z26 s1 s2 (_z26 s1 s2 x) = x := (_z26 s1 s2).left_inv x
lemma _z248 (s1 s2 : ℕ) (x : _z18 [s1, s2, s2]) :
    _z54 x.out.val (_z26 s1 s2 x).out.val := by
  have h1 : MarkedIso (reflectMap (2 * s1 + 1) x.out.val) (_z26 s1 s2 x).out.val := by
    have hq : Quotient.mk (_z9 [s1, s2, s2])
        ⟨reflectMap (2 * s1 + 1) x.out.val,
          _z44 [s1, s2, s2] (2 * s1 + 1) (sym_3 s1 s2) x.out.val x.out.property⟩ =
        _z26 s1 s2 (Quotient.mk (_z9 [s1, s2, s2]) x.out) := rfl
    rw [Quotient.out_eq x] at hq
    exact Quotient.exact (hq.trans (Quotient.out_eq _).symm)
  rcases h1 with ⟨h, hf, ht, hr⟩
  have hflip : ∀ d, x.out.val.flip (x.out.val.flip d) = d := fun d => (x.out.property.1.1 d).1
  have hfc : ∀ d, h (face (reflectMap (2 * s1 + 1) x.out.val) d) =
      face (_z26 s1 s2 x).out.val (h d) := fun d => by
    change h ((reflectMap (2 * s1 + 1) x.out.val).turn ((reflectMap (2 * s1 + 1) x.out.val).flip d)) = _
    rw [ht, hf]; rfl
  refine ⟨h, hf, Or.inr ⟨fun d => ?_, ?_⟩⟩
  · have := ht (x.out.val.turn d)
    rw [reflectMap_turn, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    exact (Equiv.eq_symm_apply _).mpr this.symm
  · have hsc : (face (reflectMap (2 * s1 + 1) x.out.val)).SameCycle
        (x.out.val.flip x.out.val.root) (reflectMap (2 * s1 + 1) x.out.val).root := by
      have hfc0 := _z51 (2 * s1 + 1) x.out.val hflip
      rw [_z23 x.out.val.flip _ _ hfc0, reflectMap_root, hflip, hflip, Equiv.Perm.sameCycle_inv]
      exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
    have hsc2 := (_z23 h _ _ hfc _ _).mp hsc
    rw [reflectMap_flip] at hf
    rw [hf, hr] at hsc2; exact hsc2
lemma _z257 (n : ℕ) (x : _z18 [n, n, n]) :
    _z54 x.out.val (_z16 n [n, n] x).out.val := by
  have h1 : MarkedIso (rotateMap n x.out.val) (_z16 n [n, n] x).out.val := by
    have hq : Quotient.mk (_z9 [n, n, n])
        ⟨rotateMap n x.out.val, _z36 n [n, n] x.out.val x.out.property⟩ =
        _z16 n [n, n] (Quotient.mk (_z9 [n, n, n]) x.out) := rfl
    rw [Quotient.out_eq x] at hq
    exact Quotient.exact (hq.trans (Quotient.out_eq _).symm)
  rcases h1 with ⟨h, hf, ht, hr⟩
  have hfc : ∀ d, h (face x.out.val d) = face (_z16 n [n, n] x).out.val (h d) := fun d => by
    change h (x.out.val.turn (x.out.val.flip d)) = (_z16 n [n, n] x).out.val.turn ((_z16 n [n, n] x).out.val.flip (h d))
    rw [← hf, ← ht]
  refine ⟨h, hf, Or.inl ⟨ht, ?_⟩⟩
  have hhr : h ((face x.out.val ^ (2 * n + 1)) x.out.val.root) = (_z16 n [n, n] x).out.val.root := hr
  rw [← hhr]
  exact (_z23 h _ _ hfc _ _).mp (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
lemma _z271 (n : ℕ) (x : _z18 [n, n, n]) :
    _z16 n [n, n] (_z16 n [n, n] (_z16 n [n, n] x)) = x := by
  induction x using Quotient.inductionOn with
  | _ P =>
    apply Quotient.sound
    refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_⟩
    change (face P.val ^ (2 * n + 1)) ((face P.val ^ (2 * n + 1)) ((face P.val ^ (2 * n + 1)) P.val.root)) = P.val.root
    rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add]
    have hL : ((2 * n + 1) + (2 * n + 1)) + (2 * n + 1) = (porbit (face P.val) P.val.root).card := by
      have h0 := _z49 P.property
      simp only [PMap._z10, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil] at h0
      change (porbit (face P.val) P.val.root).card = _ at h0
      omega
    rw [hL]; exact _z13 (face P.val) P.val.root
lemma _z184 (n : ℕ) (x : _z18 [n, n, n]) :
    _z26 n n (_z16 n [n, n] (_z26 n n x)) =
      _z16 n [n, n] (_z16 n [n, n] x) := by
  induction x using Quotient.inductionOn with
  | _ P =>
    apply Quotient.sound
    have hflip : ∀ d, P.val.flip (P.val.flip d) = d := fun d => (P.property.1.1 d).1
    have hL : (porbit (face P.val) P.val.root).card = 6 * n + 3 := by
      have h0 := _z49 P.property
      simp only [PMap._z10, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil] at h0
      change (porbit (face P.val) P.val.root).card = _ at h0
      omega
    refine ⟨Equiv.refl _, fun _ => rfl, fun d => ?_, ?_⟩
    · change (P.val.turn⁻¹)⁻¹ d = P.val.turn d; rw [inv_inv]
    · change P.val.flip ((face (reflectMap (2 * n + 1) P.val) ^ (2 * n + 1))
          ((face (reflectMap (2 * n + 1) P.val) ^ (2 * n + 1))
            (P.val.flip ((face P.val ^ (2 * n + 1)) P.val.root)))) =
        (face P.val ^ (2 * n + 1)) ((face P.val ^ (2 * n + 1)) P.val.root)
      have hpow2 : (face (reflectMap (2 * n + 1) P.val) ^ (2 * n + 1))
          ((face (reflectMap (2 * n + 1) P.val) ^ (2 * n + 1))
            (P.val.flip ((face P.val ^ (2 * n + 1)) P.val.root))) =
          (face (reflectMap (2 * n + 1) P.val) ^ ((2 * n + 1) + (2 * n + 1)))
            (P.val.flip ((face P.val ^ (2 * n + 1)) P.val.root)) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]
      rw [hpow2, _z67 (2 * n + 1) _ P.val hflip, hflip]
      conv_rhs =>
        rw [← Equiv.Perm.mul_apply, ← pow_add]
      apply (face P.val ^ ((2 * n + 1) + (2 * n + 1))).injective
      conv_rhs =>
        rw [← Equiv.Perm.mul_apply, ← pow_add,
          show ((2 * n + 1) + (2 * n + 1)) + ((2 * n + 1) + (2 * n + 1)) =
            (2 * n + 1) + (porbit (face P.val) P.val.root).card by omega,
          pow_add, Equiv.Perm.mul_apply, _z13]
      rw [inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
lemma _z68 (s1 s2 s3 : ℕ) (M : MapData)
    (hM : IsPatch (_z0 [s1, s2, s3]) M) :
    ∃ x : _z18 [s1, s2, s3], _z66 x ∧ _z54 x.out.val M := by
  rw [PMap._z91] at hM
  rcases hM with ⟨hbase, _, hrim, d, hdout, hword | hrev⟩
  · obtain ⟨k, _, hk⟩ := (_z42 (face M) M.root).exists_pow_eq (_z11 _ _) hdout
    have hM1 : (PMap.toPMap (rerootMap k M)).IsKPatch [s1, s2, s3] := by
      refine ⟨_z69 k M hbase, ?_⟩
      change (PMap.toPMap (rerootMap k M)).bdyWord ((face M ^ k) M.root) = _z0 [s1, s2, s3]
      have hout := _z52 k M
      have hbw : (PMap.toPMap (rerootMap k M)).bdyWord d = (PMap.toPMap M).bdyWord d := by
        simp only [PMap.bdyWord, hout]; rfl
      rw [hk, hbw, hword]
    set x : _z18 [s1, s2, s3] := Quotient.mk (_z9 _) ⟨rerootMap k M, hM1⟩
    refine ⟨x, ?_, ?_⟩
    · change HasRimPent (rerootMap k M)
      rw [← PMap._z29]
      have hout := _z52 k M
      have hin : (PMap.toPMap (rerootMap k M)).inside = (PMap.toPMap M).inside := by
        simp only [PMap.inside, hout]; rfl
      rcases hrim with ⟨e, he, F, hF, h5, hfe⟩
      exact ⟨e, hout.symm ▸ he, F, hin.symm ▸ hF, h5, hfe⟩
    · have hiso : MarkedIso x.out.val (rerootMap k M) := Quotient.exact (Quotient.out_eq x)
      rcases hiso with ⟨h, hf, ht, hr⟩
      refine ⟨h, hf, Or.inl ⟨ht, ?_⟩⟩
      have hhr : h x.out.val.root = (face M ^ k) M.root := hr
      rw [hhr]
      exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
  · obtain ⟨k, _, hk⟩ := (_z42 (face M) M.root).exists_pow_eq (_z11 _ _) hdout
    set M1 := rerootMap k M
    have hbase1 : (PMap.toPMap M1).IsBasePatch := _z69 k M hbase
    have hflip : ∀ e, M.flip (M.flip e) = e := fun e => (hbase.1 e).1
    have hout1 : (PMap.toPMap M1).outside = (PMap.toPMap M).outside := _z52 k M
    have hbw1 : (PMap.toPMap M1).bdyWord M1.root = (_z0 [s1, s2, s3]).reverse := by
      have : (PMap.toPMap M1).bdyWord d = (PMap.toPMap M).bdyWord d := by simp only [PMap.bdyWord, hout1]; rfl
      change (PMap.toPMap M1).bdyWord ((face M ^ k) M.root) = _; rw [hk, this, hrev]
    set L := (PMap.toPMap M1).outside.card
    have hLlen : L = (_z0 [s1, s2, s3]).length := by
      simpa [PMap.bdyWord] using congrArg List.length hbw1
    have hL2 : 2 ≤ L := by
      rw [hLlen, PMap._z10]
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]; omega
    set M2 := reflectMap (L - 2) M1
    have hM2 : (PMap.toPMap M2).IsKPatch [s1, s2, s3] := by
      refine ⟨_z112 (L - 2) M1 hbase1, List.ext_getElem ?_ fun m hm1 hm2 => ?_⟩
      · simp only [PMap.bdyWord, List.length_map, List.length_range]
        rw [_z103 (L - 2) M1 hflip]; exact hLlen
      · simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
        have hmL : m < (PMap.toPMap M1).outside.card := by omega
        rw [_z85 (L - 2) M1 hbase1 m hmL]
        have hmod : (L - 2 + L + 1 - m) % L = L - 1 - m := by
          have : L - 2 + L + 1 - m = (L - 1 - m) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [show (L - 2 + (PMap.toPMap M1).outside.card + 1 - m) % (PMap.toPMap M1).outside.card = L - 1 - m from hmod]
        have hget := congrArg (fun l => l[L - 1 - m]?) hbw1
        have hlt_m1 : L - 1 - m < (PMap.toPMap M1).outside.card := by omega
        simp only [PMap.bdyWord, List.getElem?_map, List.getElem?_range hlt_m1, Option.map_some] at hget
        have hlt_rev : L - 1 - m < (_z0 [s1, s2, s3]).reverse.length := by
          rw [List.length_reverse]; omega
        rw [List.getElem?_eq_getElem hlt_rev] at hget
        have hd1 := Option.some.inj hget
        change (PMap.toPMap M1).deg (((PMap.toPMap M1).face ^ (L - 1 - m)) M1.root) = _
        rw [hd1, List.getElem_reverse]; congr 1; omega
    set x : _z18 [s1, s2, s3] := Quotient.mk (_z9 _) ⟨M2, hM2⟩
    refine ⟨x, ?_, ?_⟩
    · change HasRimPent M2
      rw [← PMap._z29]
      rcases hrim with ⟨e, heout, F, hFin, hF5, hfeF⟩
      have hfc := _z51 (L - 2) M1 hflip
      have hout_map := _z73 (L - 2) M1 hflip
      have he1 : e ∈ (PMap.toPMap M1).outside := hout1.symm ▸ heout
      refine ⟨M.flip e, ?_, F.map M.flip.toEmbedding, ?_, by rw [Finset.card_map]; exact hF5, ?_⟩
      · rw [← hout_map, Finset.mem_map] at he1
        rcases he1 with ⟨z, hz, hfz⟩
        have hze : z = M.flip e := by
          change M.flip z = e at hfz; rw [← hfz, hflip]
        exact hze ▸ hz
      · rw [PMap.inside, Finset.mem_erase] at hFin ⊢
        rcases Finset.mem_image.mp hFin.2 with ⟨z, _, rfl⟩
        have hFm : (porbit (face M) z).map M.flip.toEmbedding = porbit (face M2) (M.flip z) := by
          have h1 := _z124 M.flip (face M2) (face M1)⁻¹ hfc (M.flip z)
          rw [hflip, _z142] at h1
          have h1' : (porbit (face M2) (M.flip z)).map M.flip.toEmbedding = porbit (face M) z := h1
          ext y; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rw [← h1', Finset.mem_map] at hw
            rcases hw with ⟨u, hu, hfu⟩
            change M.flip u = w at hfu
            have : M.flip w = u := by rw [← hfu, hflip]
            exact this ▸ hu
          · intro hy
            refine ⟨M.flip y, ?_, hflip y⟩
            rw [← h1', Finset.mem_map]; exact ⟨y, hy, rfl⟩
        refine ⟨fun heq => hFin.1 ?_, ?_⟩
        · have hmem : M.flip z ∈ (PMap.toPMap M2).outside := by
            have hsub : porbit (face M2) (M.flip z) = (PMap.toPMap M2).outside := hFm.symm.trans heq
            exact hsub ▸ _z11 (face M2) (M.flip z)
          have hz_out : z ∈ (PMap.toPMap M1).outside := by
            rw [← hout_map, Finset.mem_map]; exact ⟨M.flip z, hmem, hflip z⟩
          have hzM : z ∈ (PMap.toPMap M).outside := hout1 ▸ hz_out
          exact _z6 (mem_porbit.mp hzM).symm
        · change (porbit (face M) z).map M.flip.toEmbedding ∈ porbits (face M2)
          rw [hFm]; exact _z21 (face M2) (M.flip z)
      · rw [Finset.mem_map]
        exact ⟨M.flip e, hfeF, rfl⟩
    · have hiso : MarkedIso x.out.val M2 := Quotient.exact (Quotient.out_eq x)
      rcases hiso with ⟨h, hf, ht, hr⟩
      refine ⟨h, hf, Or.inr ⟨fun d => ?_, ?_⟩⟩
      · have := ht d
        rw [reflectMap_turn] at this
        exact this
      · have hsc0 : (face M).SameCycle (M.flip M2.root) M.root := by
          change (face M).SameCycle (M.flip (M.flip ((face M ^ (L - 2)) ((face M ^ k) M.root)))) M.root
          rw [hflip, ← Equiv.Perm.mul_apply, ← pow_add]
          exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
        rw [hr]; exact hsc0
private lemma _z247 (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (r : ℕ) (hr : r < (_z0 [a, b, c]).length)
    (h0 : (_z0 [a, b, c])[r] = 2)
    (h1 : (_z0 [a, b, c])[(r + 1) % (_z0 [a, b, c]).length]'(Nat.mod_lt _ (by omega)) = 2) :
    r = 0 ∨ r = 2 * a + 1 ∨ r = 2 * a + 2 * b + 2 := by
  have hL : (_z0 [a, b, c]).length = 2 * a + 2 * b + 2 * c + 3 := by
    simp [PMap._z10]; omega
  have hn0 : r ∉ PMap._z3 [a, b, c] := by
    rw [mem_threePositions_iff]; rintro ⟨_, h3⟩; omega
  have hn1 : (r + 1) % (_z0 [a, b, c]).length ∉ PMap._z3 [a, b, c] := by
    rw [mem_threePositions_iff]; rintro ⟨_, h3⟩; omega
  rw [hL] at hr hn1
  simp only [_z149, _z115, List.not_mem_nil, and_false, or_false] at hn0 hn1
  by_cases hlast : r + 1 = 2 * a + 2 * b + 2 * c + 3
  · omega
  · have hmod : (r + 1) % (2 * a + 2 * b + 2 * c + 3) = r + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hn1; omega
private lemma _z249 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {M N : MapData} (hM : (PMap.toPMap M).IsKPatch [a, b, c]) (hN : (PMap.toPMap N).IsKPatch [a, b, c])
    (h : Fin M.size ≃ Fin N.size) (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (ht : ∀ d, h (M.turn d) = N.turn (h d)) (hsc : (face N).SameCycle (h M.root) N.root) :
    ∃ r < (_z0 [a, b, c]).length,
      (r = 0 ∨ r = 2 * a + 1 ∨ r = 2 * a + 2 * b + 2) ∧
      h M.root = (face N ^ r) N.root ∧
      ∀ i (hi : i < (_z0 [a, b, c]).length),
        (_z0 [a, b, c])[(r + i) % (_z0 [a, b, c]).length]'(Nat.mod_lt _ (by
          rw [PMap._z10]; simp)) =
        (_z0 [a, b, c])[i]'hi := by
  have hLN := _z49 hN
  have hLM := _z49 hM
  obtain ⟨r0, _, hr0⟩ := (_z42 (face N) N.root).exists_pow_eq (_z11 _ _) (mem_porbit.mpr hsc.symm)
  set L := (_z0 [a, b, c]).length
  have hLval : L = 2 * a + 2 * b + 2 * c + 3 := by
    dsimp only [L]; rw [PMap._z10]
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]; omega
  have hLpos : 0 < L := by omega
  set r := r0 % L
  have hr_eq : h M.root = (face N ^ r) N.root := by
    rw [← hr0, _z8, show (porbit (face N) N.root).card = L from hLN]
    exact (Nat.mod_modEq r0 L).symm
  have hfc : ∀ d, h (face M d) = face N (h d) := fun d => by simp [face, hf, ht]
  have hdeg_eq : ∀ i (hi : i < L), (_z0 [a, b, c])[(r + i) % L]'(Nat.mod_lt _ hLpos) =
      (_z0 [a, b, c])[i]'hi := by
    intro i hi
    rw [← _z155 hM i hi, ← _z155 hN _ (Nat.mod_lt _ hLpos)]
    have h1 : (PMap.toPMap M).deg ((face M ^ i) M.root) = (PMap.toPMap N).deg (h ((face M ^ i) M.root)) :=
      _z64 h M.turn N.turn ht _
    change (PMap.toPMap N).deg ((face N ^ ((r + i) % L)) N.root) = (PMap.toPMap M).deg ((face M ^ i) M.root)
    rw [h1, _z30 h _ _ hfc, hr_eq, ← Equiv.Perm.mul_apply, ← pow_add, add_comm i r]
    congr 1; rw [_z8, show (porbit (face N) N.root).card = L from hLN]
    exact Nat.mod_modEq (r + i) L
  have h0 : (_z0 [a, b, c])[r]'(Nat.mod_lt _ hLpos) = 2 := by
    have h0' := hdeg_eq 0 hLpos
    have hidx : (r + 0) % L = r := by rw [add_zero]; exact Nat.mod_eq_of_lt (Nat.mod_lt r0 hLpos)
    calc (_z0 [a, b, c])[r]'(Nat.mod_lt _ hLpos)
        = (_z0 [a, b, c])[(r + 0) % L]'(Nat.mod_lt _ hLpos) :=
            _z17 rfl hidx.symm _ _
      _ = (_z0 [a, b, c])[0]'hLpos := h0'
      _ = 2 := by simp [_z0, side]
  have h1 : (_z0 [a, b, c])[(r + 1) % L]'(Nat.mod_lt _ hLpos) = 2 := by
    have h1lt : 1 < L := by omega
    have h1' := hdeg_eq 1 h1lt
    have hcat : _z0 [a, b, c] = side a ++ _z0 [b, c] := by
      simp [_z0]
    have hget : (_z0 [a, b, c])[1]'h1lt = (side a)[1]'(by rw [PMap._z19]; omega) := by
      refine (_z17 hcat rfl h1lt (by rw [← hcat]; exact h1lt)).trans ?_
      exact List.getElem_append_left (by rw [PMap._z19]; omega)
    rw [h1', hget]
    rcases PMap._z119 a (List.getElem_mem (n := 1) (by rw [PMap._z19]; omega)) with h2 | h3
    · exact h2
    · rw [_z92] at h3; omega
  exact ⟨r, Nat.mod_lt _ hLpos, _z247 a b c ha hb hc r (Nat.mod_lt _ hLpos) h0 h1,
    hr_eq, hdeg_eq⟩
lemma _z233 (n : ℕ) (hn : 0 < n) (x y : _z18 [n, n, n])
    (hiso : _z54 x.out.val y.out.val) :
    let rot := _z16 n [n, n]
    let ref := _z26 n n
    y = x ∨ y = rot x ∨ y = rot (rot x) ∨ y = ref x ∨ y = ref (rot x) ∨ y = ref (rot (rot x)) := by
  have hop : ∀ (x0 y0 : _z18 [n, n, n]) (h : Fin x0.out.val.size ≃ Fin y0.out.val.size),
      (∀ d, h (x0.out.val.flip d) = y0.out.val.flip (h d)) →
      (∀ d, h (x0.out.val.turn d) = y0.out.val.turn (h d)) →
      (face y0.out.val).SameCycle (h x0.out.val.root) y0.out.val.root →
      y0 = x0 ∨ y0 = _z16 n [n, n] x0 ∨ y0 = _z16 n [n, n] (_z16 n [n, n] x0) := by
    intro x0 y0 h hf ht hsc
    obtain ⟨r, hr, hrc, hroot, _⟩ := _z249 hn hn hn x0.out.property y0.out.property h hf ht hsc
    rcases hrc with rfl | rfl | rfl
    · left; simp only [pow_zero, Equiv.Perm.one_apply] at hroot
      have hqeq : Quotient.mk (_z9 [n, n, n]) x0.out =
          Quotient.mk (_z9 [n, n, n]) y0.out :=
        Quotient.sound ⟨h, hf, ht, hroot⟩
      rw [Quotient.out_eq x0, Quotient.out_eq y0] at hqeq
      exact hqeq.symm
    · right; right
      have h1 : _z16 n [n, n] (_z16 n [n, n] (Quotient.mk (_z9 [n, n, n]) x0.out)) =
          Quotient.mk (_z9 [n, n, n])
            ⟨rotateMap n (rotateMap n x0.out.val),
              _z36 n [n, n] _ (_z36 n [n, n] _ x0.out.property)⟩ := rfl
      rw [Quotient.out_eq x0] at h1
      rw [h1]
      have hqeq : Quotient.mk (_z9 [n, n, n]) y0.out =
          Quotient.mk (_z9 [n, n, n])
            ⟨rotateMap n (rotateMap n x0.out.val),
              _z36 n [n, n] _ (_z36 n [n, n] _ x0.out.property)⟩ := by
        apply Quotient.sound
        have hfc : ∀ d, h (face x0.out.val d) = face y0.out.val (h d) := fun d => by simp [face, hf, ht]
        refine ⟨h.symm, fun d => (Equiv.symm_apply_eq h).mpr (by rw [hf, h.apply_symm_apply]),
          fun d => (Equiv.symm_apply_eq h).mpr (by rw [ht, h.apply_symm_apply]), ?_⟩
        apply h.injective; rw [h.apply_symm_apply]
        change y0.out.val.root = h ((face x0.out.val ^ (2 * n + 1)) ((face x0.out.val ^ (2 * n + 1)) x0.out.val.root))
        rw [← Equiv.Perm.mul_apply, ← pow_add, _z30 h _ _ hfc, hroot, ← Equiv.Perm.mul_apply, ← pow_add]
        have hL : (2 * n + 1) + (2 * n + 1) + (2 * n + 1) = (porbit (face y0.out.val) y0.out.val.root).card := by
          have h0 := _z49 y0.out.property
          simp only [PMap._z10, List.sum_cons, List.sum_nil, add_zero,
            List.length_cons, List.length_nil] at h0
          change (porbit (face y0.out.val) y0.out.val.root).card = _ at h0; omega
        rw [hL, _z13]
      rw [Quotient.out_eq y0] at hqeq; exact hqeq
    · right; left
      have h1 : _z16 n [n, n] (Quotient.mk (_z9 [n, n, n]) x0.out) =
          Quotient.mk (_z9 [n, n, n])
            ⟨rotateMap n x0.out.val, _z36 n [n, n] _ x0.out.property⟩ := rfl
      rw [Quotient.out_eq x0] at h1
      rw [h1]
      have hqeq : Quotient.mk (_z9 [n, n, n]) y0.out =
          Quotient.mk (_z9 [n, n, n])
            ⟨rotateMap n x0.out.val, _z36 n [n, n] _ x0.out.property⟩ := by
        apply Quotient.sound
        have hfc : ∀ d, h (face x0.out.val d) = face y0.out.val (h d) := fun d => by simp [face, hf, ht]
        refine ⟨h.symm, fun d => (Equiv.symm_apply_eq h).mpr (by rw [hf, h.apply_symm_apply]),
          fun d => (Equiv.symm_apply_eq h).mpr (by rw [ht, h.apply_symm_apply]), ?_⟩
        apply h.injective; rw [h.apply_symm_apply]
        change y0.out.val.root = h ((face x0.out.val ^ (2 * n + 1)) x0.out.val.root)
        rw [_z30 h _ _ hfc, hroot, ← Equiv.Perm.mul_apply, ← pow_add]
        have hL : (2 * n + 1) + (2 * n + 2 * n + 2) = (porbit (face y0.out.val) y0.out.val.root).card := by
          have h0 := _z49 y0.out.property
          simp only [PMap._z10, List.sum_cons, List.sum_nil, add_zero,
            List.length_cons, List.length_nil] at h0
          change (porbit (face y0.out.val) y0.out.val.root).card = _ at h0; omega
        rw [hL, _z13]
      rw [Quotient.out_eq y0] at hqeq; exact hqeq
  rcases hiso with ⟨h, hf, ⟨ht, hsc⟩ | ⟨ht, hsc⟩⟩
  · rcases hop x y h hf ht hsc with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · have hrx : MarkedIso (_z26 n n x).out.val (reflectMap (2 * n + 1) x.out.val) := by
      have hq : Quotient.mk (_z9 [n, n, n])
          ⟨reflectMap (2 * n + 1) x.out.val,
            _z44 [n, n, n] (2 * n + 1) (sym_3 n n) x.out.val x.out.property⟩ =
          _z26 n n (Quotient.mk (_z9 [n, n, n]) x.out) := rfl
      rw [Quotient.out_eq x] at hq
      exact Quotient.exact ((Quotient.out_eq _).trans hq.symm)
    rcases hrx with ⟨g, hgf, hgt, hgr⟩
    have hsc' : (face y.out.val).SameCycle ((g.trans h) (_z26 n n x).out.val.root) y.out.val.root := by
      have hfc_rf : ∀ d, h (face (reflectMap (2 * n + 1) x.out.val) d) = face y.out.val (h d) := by
        intro d
        change h (x.out.val.turn⁻¹ (x.out.val.flip d)) = y.out.val.turn (y.out.val.flip (h d))
        rw [← hf]
        have := ht (x.out.val.turn⁻¹ (x.out.val.flip d))
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
        exact (Equiv.symm_apply_eq _).mp this.symm
      simp only [Equiv.trans_apply, hgr]
      have hsc_x : (face (reflectMap (2 * n + 1) x.out.val)).SameCycle
          (reflectMap (2 * n + 1) x.out.val).root (x.out.val.flip x.out.val.root) := by
        have hflip : ∀ d, x.out.val.flip (x.out.val.flip d) = d := fun d => (x.out.property.1.1 d).1
        have hfc0 := _z51 (2 * n + 1) x.out.val hflip
        rw [_z23 x.out.val.flip _ _ hfc0, reflectMap_root, hflip, hflip, Equiv.Perm.sameCycle_inv]
        exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
      have hsc_y := (_z23 h _ _ hfc_rf _ _).mp hsc_x
      have hfx : h (x.out.val.flip x.out.val.root) = y.out.val.flip (h x.out.val.root) := hf x.out.val.root
      rw [hfx] at hsc_y
      exact hsc_y.trans hsc
    have ht' : ∀ d, (g.trans h) ((_z26 n n x).out.val.turn d) =
        y.out.val.turn ((g.trans h) d) := by
      intro d; simp only [Equiv.trans_apply, hgt]
      have := ht (x.out.val.turn⁻¹ (g d))
      rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
      exact (Equiv.symm_apply_eq _).mp this.symm
    rcases hop (_z26 n n x) y (g.trans h) (fun d => by simp [hgf, hf]) ht' hsc' with h0 | h1 | h2
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
    · have hrel : _z16 n [n, n] (_z26 n n x) =
          _z26 n n (_z16 n [n, n] (_z16 n [n, n] x)) := by
        have := congrArg (_z26 n n) (_z184 n x)
        rw [_z116] at this; exact this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1.trans hrel)))))
    · have hrel : _z16 n [n, n] (_z16 n [n, n] (_z26 n n x)) =
          _z26 n n (_z16 n [n, n] x) := by
        have h1' := _z184 n (_z26 n n x)
        rw [_z116] at h1'
        exact h1'.symm
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h2.trans hrel)))))
private lemma _z316 (p q : ℕ) :
    side (p + q) = (side p).take (2 * p + 1) ++ ((side q).drop 1) := by
  have h1 : (side p).take (2 * p + 1) = side p := List.take_of_length_le (by rw [PMap._z19])
  rw [h1]
  simp only [side, List.drop_succ_cons, List.drop_zero, List.cons_append, List.replicate_add,
    List.flatten_append]
private lemma _z147 (sides : List ℕ) (p : ℕ) (hp : p < sides.sum) :
    let idx := if h0 : p = 0 then 0 else
      (PMap._z3 sides)[p - 1]'(by rw [PMap._z2]; omega)
    _z0 (_z14 sides p) =
      (_z0 sides).take (idx + 1) ++ [2] ++ (_z0 sides).drop (idx + 1) := by
  induction sides generalizing p with
  | nil => simp at hp
  | cons a rest ih =>
    dsimp only
    by_cases hp0 : p = 0
    · subst hp0
      simp only [_z14, ↓reduceIte, ↓reduceDIte, _z0, List.map_cons,
        List.flatten_cons, side, List.replicate_zero, List.flatten_nil, List.cons_append,
        List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    · by_cases hlt : p < a
      · have hprom : _z14 (a :: rest) p = p :: (a - p) :: rest := by
          simp only [_z14, hp0, hlt, ite_false, ite_true]
        have hidx : (PMap._z3 (a :: rest))[p - 1]'(by rw [PMap._z2]; omega) = 2 * p := by
          refine (_z17 (_z47 a rest) rfl _ (by rw [← _z47, PMap._z2]; omega)).trans ?_
          rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_map, List.getElem_range]; omega
        rw [dif_neg hp0, hidx, hprom]
        have hcat1 : _z0 (a :: rest) = side a ++ _z0 rest := by
          simp [_z0]
        have hcat2 : _z0 (p :: (a - p) :: rest) =
            side p ++ side (a - p) ++ _z0 rest := by
          simp [_z0, List.append_assoc]
        have hsp : side a = side p ++ (side (a - p)).drop 1 := by
          have := _z316 p (a - p)
          rw [show p + (a - p) = a by omega, List.take_of_length_le (by rw [PMap._z19])] at this
          exact this
        have htake : (_z0 (a :: rest)).take (2 * p + 1) = side p := by
          rw [hcat1, List.take_append_of_le_length (by rw [PMap._z19]; omega), hsp,
            List.take_append_of_le_length (by rw [PMap._z19]),
            List.take_of_length_le (by rw [PMap._z19])]
        have hdrop : (_z0 (a :: rest)).drop (2 * p + 1) =
            (side (a - p)).drop 1 ++ _z0 rest := by
          rw [hcat1, List.drop_append_of_le_length (by rw [PMap._z19]; omega), hsp,
            List.drop_append_of_le_length (by rw [PMap._z19]),
            List.drop_of_length_le (by rw [PMap._z19]), List.nil_append]
        have hs2 : [2] ++ (side (a - p)).drop 1 = side (a - p) := by simp [side]
        rw [hcat2, htake, hdrop]
        simp only [List.append_assoc]
        rw [← List.append_assoc [2], hs2]
      · have hprom : _z14 (a :: rest) p = a :: _z14 rest (p - a) := by
          simp only [_z14, hp0, hlt, ite_false]
        have hrest : p - a < rest.sum := by simp only [List.sum_cons] at hp; omega
        have hih := ih (p - a) hrest
        dsimp only at hih
        have hcat1 : _z0 (a :: rest) = side a ++ _z0 rest := by
          simp [_z0]
        have hcat2 : _z0 (a :: _z14 rest (p - a)) =
            side a ++ _z0 (_z14 rest (p - a)) := by
          simp [_z0]
        have hsa : (side a).length = 2 * a + 1 := PMap._z19 a
        rw [hprom, hcat2, hih, dif_neg hp0]
        by_cases hpa : p = a
        · subst hpa
          have hsub : p - p = 0 := Nat.sub_self p
          rw [dif_pos hsub]
          have hidx : (PMap._z3 (p :: rest))[p - 1]'(by rw [PMap._z2]; omega) = 2 * p := by
            refine (_z17 (_z47 p rest) rfl _ (by rw [← _z47, PMap._z2]; omega)).trans ?_
            rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_map, List.getElem_range]; omega
          rw [hidx]
          have htake : (_z0 (p :: rest)).take (2 * p + 1) = side p := by
            rw [hcat1, List.take_append_of_le_length (by rw [hsa]), List.take_of_length_le (by rw [hsa])]
          have hdrop : (_z0 (p :: rest)).drop (2 * p + 1) = _z0 rest := by
            rw [hcat1, List.drop_append_of_le_length (by rw [hsa]), List.drop_of_length_le (by rw [hsa]), List.nil_append]
          have h2rest : [2] ++ (_z0 rest).take 1 = (_z0 rest).take 1 ++ [2] := by
            cases rest with
            | nil => simp at hrest
            | cons b bs => simp [_z0, side]
          have hr1 : (_z0 rest).take 1 ++ (_z0 rest).drop 1 =
              _z0 rest := List.take_append_drop 1 _
          rw [htake, hdrop]
          calc side p ++ ((_z0 rest).take 1 ++ [2] ++ (_z0 rest).drop 1)
              = side p ++ ([2] ++ (_z0 rest).take 1 ++ (_z0 rest).drop 1) := by
                rw [h2rest]
            _ = side p ++ ([2] ++ ((_z0 rest).take 1 ++ (_z0 rest).drop 1)) := by
                simp only [List.append_assoc]
            _ = side p ++ [2] ++ _z0 rest := by
                rw [hr1, ← List.append_assoc]
        · have hsub : p - a ≠ 0 := by omega
          rw [dif_neg hsub]
          set j := (PMap._z3 rest)[p - a - 1]'(by rw [PMap._z2]; omega)
          have hidx : (PMap._z3 (a :: rest))[p - 1]'(by rw [PMap._z2]; omega) =
              j + (2 * a + 1) := by
            refine (_z17 (_z47 a rest) rfl _ (by rw [← _z47, PMap._z2]; omega)).trans ?_
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_range, List.getElem_map]
            congr 2; omega
          rw [hidx]
          have htake : (_z0 (a :: rest)).take (j + (2 * a + 1) + 1) =
              side a ++ (_z0 rest).take (j + 1) := by
            rw [hcat1, List.take_append, hsa, List.take_of_length_le (by omega)]
            congr 2; omega
          have hdrop : (_z0 (a :: rest)).drop (j + (2 * a + 1) + 1) =
              (_z0 rest).drop (j + 1) := by
            rw [hcat1, List.drop_append, hsa, List.drop_of_length_le (by omega), List.nil_append]
            congr 1; omega
          rw [htake, hdrop]; simp only [List.append_assoc]
private lemma _z122 (sides : List ℕ) (p : ℕ) (hp : p < sides.sum)
    (q : ℕ) (hq : q < sides.sum) :
    (PMap._z3 (_z14 sides p))[q]'(by
      rw [PMap._z2, _z28 sides p hp]; exact hq) =
    if q < p then (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq)
    else (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq) + 1 := by
  have hbw := _z147 sides p hp
  dsimp only at hbw
  set idx := if h0 : p = 0 then 0 else
    (PMap._z3 sides)[p - 1]'(by rw [PMap._z2]; omega)
  have hidx_lt : idx < (_z0 sides).length := by
    dsimp only [idx]; split_ifs with h0
    · rw [PMap._z10]; omega
    · exact _z35 _ _
  have hlen1 : ((_z0 sides).take (idx + 1)).length = idx + 1 :=
    List.length_take_of_le (by omega)
  have htp_eq : PMap._z3 (_z14 sides p) =
      (PMap._z3 sides).map (fun x => if x ≤ idx then x else x + 1) := by
    have hsorted := PMap._z39 sides
    have hlen_p : (_z0 (_z14 sides p)).length =
        (_z0 sides).length + 1 := by
      rw [hbw, List.length_append, List.length_append, hlen1, List.length_drop, List.length_singleton]; omega
    have hmem : ∀ y, y ∈ PMap._z3 (_z14 sides p) ↔
        y ∈ (PMap._z3 sides).map (fun x => if x ≤ idx then x else x + 1) := by
      intro y
      rw [mem_threePositions_iff, List.mem_map]
      constructor
      · rintro ⟨hy, h3⟩
        by_cases hle : y ≤ idx
        · refine ⟨y, (mem_threePositions_iff sides y).mpr ⟨by omega, ?_⟩, if_pos hle⟩
          have hg : (_z0 (_z14 sides p))[y]'hy =
              (_z0 sides)[y]'(by omega) := by
            refine (_z17 hbw rfl hy (by rw [← hbw]; exact hy)).trans ?_
            rw [List.getElem_append_left (by rw [List.length_append, hlen1, List.length_singleton]; omega),
              List.getElem_append_left (by rw [hlen1]; omega), List.getElem_take]
          exact hg ▸ h3
        · by_cases heq : y = idx + 1
          · exfalso
            have hg : (_z0 (_z14 sides p))[y]'hy = 2 := by
              refine (_z17 hbw rfl hy (by rw [← hbw]; exact hy)).trans ?_
              rw [List.getElem_append_left (by rw [List.length_append, hlen1, List.length_singleton]; omega),
                List.getElem_append_right (by rw [hlen1]; omega)]
              simp [hlen1, heq]
            omega
          · refine ⟨y - 1, (mem_threePositions_iff sides (y - 1)).mpr ⟨by omega, ?_⟩, by rw [if_neg (by omega)]; omega⟩
            have hg : (_z0 (_z14 sides p))[y]'hy =
                (_z0 sides)[y - 1]'(by omega) := by
              refine (_z17 hbw rfl hy (by rw [← hbw]; exact hy)).trans ?_
              rw [List.getElem_append_right (by rw [List.length_append, hlen1, List.length_singleton]; omega), List.getElem_drop]
              congr 1; rw [List.length_append, hlen1, List.length_singleton]; omega
            exact hg ▸ h3
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hxl, hx3⟩ := (mem_threePositions_iff sides x).mp hx
        by_cases hle : x ≤ idx
        · rw [if_pos hle]; refine ⟨by omega, ?_⟩
          refine (_z17 hbw rfl (by omega) (by rw [← hbw]; omega)).trans ?_
          rw [List.getElem_append_left (by rw [List.length_append, hlen1, List.length_singleton]; omega),
            List.getElem_append_left (by rw [hlen1]; omega), List.getElem_take]; exact hx3
        · rw [if_neg hle]; refine ⟨by omega, ?_⟩
          refine (_z17 hbw rfl (by omega) (by rw [← hbw]; omega)).trans ?_
          rw [List.getElem_append_right (by rw [List.length_append, hlen1, List.length_singleton]; omega), List.getElem_drop]
          have : idx + 1 + (x + 1 - ((_z0 sides).take (idx + 1) ++ [2]).length) = x := by
            rw [List.length_append, hlen1, List.length_singleton]; omega
          exact (_z17 rfl this _ hxl).trans hx3
    have hmap_sorted : ((PMap._z3 sides).map (fun x => if x ≤ idx then x else x + 1)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hsorted.imp fun {a b} hab => by split_ifs <;> omega
    have heq_lists : ∀ (l1 l2 : List ℕ), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
        (∀ z, z ∈ l1 ↔ z ∈ l2) → l1 = l2 := by
      intro l1; induction l1 with
      | nil =>
        intro l2 _ _ hm; cases l2 with
        | nil => rfl
        | cons b _ => exfalso; have := (hm b).mpr (by simp); simp at this
      | cons a t1 ih1 =>
        intro l2 hp1 hp2 hm
        cases l2 with
        | nil => exfalso; have := (hm a).mp (by simp); simp at this
        | cons b t2 =>
          have hab : a = b := by
            have ha2 := (hm a).mp (by simp)
            have hb1 := (hm b).mpr (by simp)
            simp only [List.mem_cons] at ha2 hb1
            rcases ha2 with rfl | ha2
            · rfl
            · rcases hb1 with rfl | hb1
              · rfl
              · have h1 := (List.pairwise_cons.mp hp1).1 b hb1
                have h2 := (List.pairwise_cons.mp hp2).1 a ha2
                omega
          subst hab
          congr 1
          apply ih1 t2 (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2
          intro z
          constructor
          · intro hz
            have hne : a ≠ z := ne_of_lt ((List.pairwise_cons.mp hp1).1 z hz)
            have := (hm z).mp (List.mem_cons_of_mem a hz)
            simp only [List.mem_cons] at this
            exact this.resolve_left hne.symm
          · intro hz
            have hne : a ≠ z := ne_of_lt ((List.pairwise_cons.mp hp2).1 z hz)
            have := (hm z).mpr (List.mem_cons_of_mem a hz)
            simp only [List.mem_cons] at this
            exact this.resolve_left hne.symm
    exact heq_lists _ _ (PMap._z39 _) hmap_sorted hmem
  have hget : (PMap._z3 (_z14 sides p))[q]'(by
      rw [PMap._z2, _z28 sides p hp]; exact hq) =
      if (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq) ≤ idx
      then (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq)
      else (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq) + 1 := by
    exact (_z17 htp_eq rfl _ (by simp [PMap._z2, hq])).trans (by simp)
  rw [hget]
  have hsorted := List.pairwise_iff_getElem.mp (PMap._z39 sides)
  by_cases hqp : q < p
  · rw [if_pos hqp, if_pos]
    dsimp only [idx]; rw [dif_neg (by omega)]
    rcases eq_or_lt_of_le (show q ≤ p - 1 by omega) with hqeq | hqlt
    · subst hqeq; exact le_rfl
    · exact le_of_lt (hsorted q (p - 1) (by rw [PMap._z2]; exact hq)
        (by rw [PMap._z2]; omega) hqlt)
  · rw [if_neg hqp, if_neg]
    dsimp only [idx]; split_ifs with hp0
    · have h0 : 0 ∉ PMap._z3 sides := by
        rw [mem_threePositions_iff]; rintro ⟨_, h3⟩
        cases sides with | nil => simp at hp | cons _ _ => simp [_z0, side] at h3
      intro hle0
      have hz : (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq) = 0 := by omega
      exact h0 (hz ▸ List.getElem_mem _)
    · have hlt := hsorted (p - 1) q (by rw [PMap._z2]; omega)
        (by rw [PMap._z2]; exact hq) (by omega)
      omega
section SubdivideContract
variable {α : Type} [Fintype α] [DecidableEq α]
private def _z15 (P : PMap α) (d₀ : α) : α ⊕ Bool → α ⊕ Bool
  | Sum.inl d => if d = d₀ then Sum.inr false else if d = P.flip d₀ then Sum.inr true else Sum.inl (P.flip d)
  | Sum.inr false => Sum.inl d₀
  | Sum.inr true => Sum.inl (P.flip d₀)
private lemma _z139 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (x : α ⊕ Bool) : _z15 P d₀ (_z15 P d₀ x) = x := by
  cases x with
  | inl d =>
    simp only [_z15]
    by_cases h1 : d = d₀
    · subst h1; simp [_z15]
    · by_cases h2 : d = P.flip d₀
      · subst h2; simp [h1, _z15]
      · simp only [h1, h2, ite_false, _z15]
        have h3 : P.flip d ≠ d₀ := fun h => h2 (by rw [← h, (hA1 d).1])
        have h4 : P.flip d ≠ P.flip d₀ := fun h => h1 (P.flip.injective h)
        simp [h3, h4, (hA1 d).1]
  | inr b =>
    cases b <;> simp [_z15, (hA1 d₀).2, (hA1 d₀).2.symm]
private def subFlip (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    Equiv.Perm (α ⊕ Bool) where
  toFun := _z15 P d₀
  invFun := _z15 P d₀
  left_inv := _z139 P hA1 d₀
  right_inv := _z139 P hA1 d₀
private def subTurn (P : PMap α) : Equiv.Perm (α ⊕ Bool) :=
  Equiv.sumCongr P.turn (Equiv.swap false true)
private def subPMap (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    PMap (α ⊕ Bool) :=
  ⟨subFlip P hA1 d₀, subTurn P, Sum.inl P.root⟩
private lemma _z48 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    (subPMap P hA1 d₀).face (Sum.inl d₀) = Sum.inr true := by
  simp [subPMap, PMap.face, subFlip, _z15, subTurn]
private lemma _z118 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    (subPMap P hA1 d₀).face (Sum.inr true) = Sum.inl (P.face d₀) := by
  simp [subPMap, PMap.face, subFlip, _z15, subTurn]
private lemma _z53 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    (subPMap P hA1 d₀).face (Sum.inl (P.flip d₀)) = Sum.inr false := by
  simp [subPMap, PMap.face, subFlip, _z15, subTurn, (hA1 d₀).2]
private lemma _z161 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    (subPMap P hA1 d₀).face (Sum.inr false) = Sum.inl (P.face (P.flip d₀)) := by
  simp [subPMap, PMap.face, subFlip, _z15, subTurn, (hA1 d₀).1]
private lemma _z79 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ d : α) (hd1 : d ≠ d₀) (hd2 : d ≠ P.flip d₀) :
    (subPMap P hA1 d₀).face (Sum.inl d) = Sum.inl (P.face d) := by
  simp [subPMap, PMap.face, subFlip, _z15, subTurn, hd1, hd2]
private lemma _z180 (P : PMap α) (k : ℤ) (x : α) :
    (subTurn P ^ k) (Sum.inl x) = Sum.inl ((P.turn ^ k) x) := by
  induction k using Int.induction_on generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ih (P.turn x)
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ih (P.turn⁻¹ x)
private lemma _z5 (P : PMap α) (d e : α) :
    (subTurn P).SameCycle (Sum.inl d) (Sum.inl e) ↔ P.turn.SameCycle d e := by
  constructor
  · rintro ⟨k, hk⟩; rw [_z180] at hk; exact ⟨k, Sum.inl.inj hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [_z180, hk]⟩
private lemma _z7 (P : PMap α) (d : α) (b : Bool) :
    ¬ (subTurn P).SameCycle (Sum.inl d) (Sum.inr b) := by
  rintro ⟨k, hk⟩; rw [_z180] at hk; cases hk
private lemma _z25 (P : PMap α) (b1 b2 : Bool) :
    (subTurn P).SameCycle (Sum.inr b1) (Sum.inr b2) := by
  cases b1 <;> cases b2
  · exact Equiv.Perm.SameCycle.rfl
  · exact ⟨1, by simp [subTurn]⟩
  · exact ⟨1, by simp [subTurn]⟩
  · exact Equiv.Perm.SameCycle.rfl
private lemma _z157 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ d : α) : (subPMap P hA1 d₀).deg (Sum.inl d) = P.deg d := by
  have heq : porbit (subTurn P) (Sum.inl d) = (porbit P.turn d).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; simp only [mem_porbit, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases x with
    | inl e =>
      rw [_z5]
      exact ⟨fun h => ⟨e, h, rfl⟩, fun ⟨y, hy, hye⟩ => Sum.inl.inj hye ▸ hy⟩
    | inr b =>
      exact ⟨fun h => absurd h (_z7 P d b), by rintro ⟨_, _, h⟩; cases h⟩
  change (porbit (subTurn P) (Sum.inl d)).card = (porbit P.turn d).card
  rw [heq, Finset.card_map]
private lemma _z240 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (b : Bool) : (subPMap P hA1 d₀).deg (Sum.inr b) = 2 := by
  have heq : porbit (subTurn P) (Sum.inr b) = {Sum.inr false, Sum.inr true} := by
    ext x; simp only [mem_porbit, Finset.mem_insert, Finset.mem_singleton]
    cases x with
    | inl d =>
      exact ⟨fun h => absurd h.symm (_z7 P d b), by rintro (h | h) <;> cases h⟩
    | inr b2 =>
      cases b2 <;> simp [_z25]
  change (porbit (subTurn P) (Sum.inr b)).card = 2
  rw [heq, Finset.card_pair (by simp)]
private lemma _z97 (P : PMap α) :
    (porbits (subTurn P)).card = (porbits P.turn).card + 1 := by
  classical
  have hinl : ∀ d : α, porbit (subTurn P) (Sum.inl d) = (porbit P.turn d).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro d; ext x; simp only [mem_porbit, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases x with
    | inl e =>
      rw [_z5]
      exact ⟨fun h => ⟨e, h, rfl⟩, fun ⟨y, hy, hye⟩ => Sum.inl.inj hye ▸ hy⟩
    | inr b =>
      exact ⟨fun h => absurd h (_z7 P d b), by rintro ⟨_, _, h⟩; cases h⟩
  have hinr : ∀ b : Bool, porbit (subTurn P) (Sum.inr b) = {Sum.inr false, Sum.inr true} := by
    intro b; ext x; simp only [mem_porbit, Finset.mem_insert, Finset.mem_singleton]
    cases x with
    | inl d => exact ⟨fun h => absurd h.symm (_z7 P d b), by rintro (h | h) <;> cases h⟩
    | inr b2 => cases b2 <;> simp [_z25]
  have hset : porbits (subTurn P) =
      insert ({Sum.inr false, Sum.inr true} : Finset (α ⊕ Bool))
        ((porbits P.turn).image (fun O => O.map ⟨Sum.inl, Sum.inl_injective⟩)) := by
    ext O; simp only [porbits, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | inl d => right; exact ⟨porbit P.turn d, ⟨d, rfl⟩, (hinl d).symm⟩
      | inr b => left; exact hinr b
    · rintro (rfl | ⟨S, ⟨d, rfl⟩, rfl⟩)
      · exact ⟨Sum.inr false, hinr false⟩
      · exact ⟨Sum.inl d, hinl d⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro O1 O2 h12; ext d
    have := Finset.ext_iff.mp h12 (Sum.inl d)
    simpa [Finset.mem_map] using this
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨O, _, hO⟩
    have h1 : (Sum.inr false : α ⊕ Bool) ∈ O.map ⟨Sum.inl, Sum.inl_injective⟩ := by rw [hO]; simp
    rcases Finset.mem_map.mp h1 with ⟨_, _, h2⟩
    cases h2
private lemma _z229 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (x : α) :
    (subPMap P hA1 d₀).face.SameCycle (Sum.inl x) (Sum.inl (P.face x)) := by
  by_cases h1 : x = d₀
  · subst h1
    exact ⟨2, by
      change ((subPMap P hA1 x).face ((subPMap P hA1 x).face (Sum.inl x))) = Sum.inl (P.face x)
      rw [_z48, _z118]⟩
  · by_cases h2 : x = P.flip d₀
    · subst h2
      exact ⟨2, by
        change ((subPMap P hA1 d₀).face ((subPMap P hA1 d₀).face (Sum.inl (P.flip d₀)))) = Sum.inl (P.face (P.flip d₀))
        rw [_z53, _z161]⟩
    · exact ⟨1, by
        change (subPMap P hA1 d₀).face (Sum.inl x) = Sum.inl (P.face x)
        exact _z79 P hA1 d₀ x h1 h2⟩
private lemma _z27 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (x y : α) :
    (subPMap P hA1 d₀).face.SameCycle (Sum.inl x) (Sum.inl y) ↔ P.face.SameCycle x y := by
  set Q := subPMap P hA1 d₀
  constructor
  · intro hsc
    obtain ⟨n, _, hn⟩ := (_z42 Q.face (Sum.inl x)).exists_pow_eq (_z11 _ _) (mem_porbit.mpr hsc)
    have hinv : ∀ k, match (Q.face ^ k) (Sum.inl x) with
        | Sum.inl z => P.face.SameCycle x z
        | Sum.inr true => P.face.SameCycle x d₀
        | Sum.inr false => P.face.SameCycle x (P.flip d₀) := by
      intro k; induction k with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        cases hq : (Q.face ^ k) (Sum.inl x) with
        | inl z =>
          rw [hq] at ih
          by_cases h1 : z = d₀
          · subst h1; rw [_z48]; exact ih
          · by_cases h2 : z = P.flip d₀
            · subst h2; rw [_z53]; exact ih
            · rw [_z79 P hA1 d₀ z h1 h2]
              exact ih.trans (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
        | inr b =>
          cases b
          · rw [hq] at ih; rw [_z161]
            exact ih.trans (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
          · rw [hq] at ih; rw [_z118]
            exact ih.trans (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
    have hfinal := hinv n
    rw [hn] at hfinal
    exact hfinal
  · intro hsc
    obtain ⟨n, _, hn⟩ := (_z42 P.face x).exists_pow_eq (_z11 _ _) (mem_porbit.mpr hsc)
    have hpow : ∀ k : ℕ, (subPMap P hA1 d₀).face.SameCycle (Sum.inl x) (Sum.inl ((P.face ^ k) x)) := by
      intro k; induction k with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (_z229 P hA1 d₀ _)
    exact hn ▸ hpow n
private lemma _z57 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (hsep : ¬ P.face.SameCycle d₀ (P.flip d₀)) (x : α) :
    porbit (subPMap P hA1 d₀).face (Sum.inl x) =
      (if P.face.SameCycle x d₀ then insert (Sum.inr true) ((porbit P.face x).map ⟨Sum.inl, Sum.inl_injective⟩)
       else if P.face.SameCycle x (P.flip d₀) then insert (Sum.inr false) ((porbit P.face x).map ⟨Sum.inl, Sum.inl_injective⟩)
       else (porbit P.face x).map ⟨Sum.inl, Sum.inl_injective⟩) := by
  set Q := subPMap P hA1 d₀
  have htr : Q.face.SameCycle (Sum.inl d₀) (Sum.inr true) :=
    ⟨1, _z48 P hA1 d₀⟩
  have hfl : Q.face.SameCycle (Sum.inl (P.flip d₀)) (Sum.inr false) :=
    ⟨1, _z53 P hA1 d₀⟩
  have hsc_tr : Q.face.SameCycle (Sum.inl x) (Sum.inr true) ↔ P.face.SameCycle x d₀ := by
    rw [← _z27 P hA1 d₀ x d₀]
    exact ⟨fun h => h.trans htr.symm, fun h => h.trans htr⟩
  have hsc_fl : Q.face.SameCycle (Sum.inl x) (Sum.inr false) ↔ P.face.SameCycle x (P.flip d₀) := by
    rw [← _z27 P hA1 d₀ x (P.flip d₀)]
    exact ⟨fun h => h.trans hfl.symm, fun h => h.trans hfl⟩
  split_ifs with h1 h2
  · ext y; simp only [mem_porbit, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases y with
    | inl z =>
      rw [_z27]
      constructor
      · intro h; right; exact ⟨z, h, rfl⟩
      · rintro (h | ⟨w, hw, hwz⟩)
        · cases h
        · exact Sum.inl.inj hwz ▸ hw
    | inr b =>
      cases b
      · rw [hsc_fl]; constructor
        · intro hf; exact absurd (h1.symm.trans hf) hsep
        · rintro (h | ⟨_, _, h⟩) <;> cases h
      · rw [hsc_tr]; exact ⟨fun _ => Or.inl rfl, fun _ => h1⟩
  · ext y; simp only [mem_porbit, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases y with
    | inl z =>
      rw [_z27]
      constructor
      · intro h; right; exact ⟨z, h, rfl⟩
      · rintro (h | ⟨w, hw, hwz⟩)
        · cases h
        · exact Sum.inl.inj hwz ▸ hw
    | inr b =>
      cases b
      · rw [hsc_fl]; exact ⟨fun _ => Or.inl rfl, fun _ => h2⟩
      · rw [hsc_tr]; constructor
        · intro ht; exact absurd ht h1
        · rintro (h | ⟨_, _, h⟩) <;> cases h
  · ext y; simp only [mem_porbit, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases y with
    | inl z =>
      rw [_z27]
      exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨w, hw, hwz⟩ => Sum.inl.inj hwz ▸ hw⟩
    | inr b =>
      cases b
      · rw [hsc_fl]; exact ⟨fun h => absurd h h2, by rintro ⟨_, _, h⟩; cases h⟩
      · rw [hsc_tr]; exact ⟨fun h => absurd h h1, by rintro ⟨_, _, h⟩; cases h⟩
private lemma _z129 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (hsep : ¬ P.face.SameCycle d₀ (P.flip d₀)) :
    (porbits (subPMap P hA1 d₀).face).card = (porbits P.face).card := by
  classical
  set Q := subPMap P hA1 d₀
  have hmap : porbits Q.face = (porbits P.face).image (fun O =>
      if d₀ ∈ O then insert (Sum.inr true) (O.map ⟨Sum.inl, Sum.inl_injective⟩)
      else if P.flip d₀ ∈ O then insert (Sum.inr false) (O.map ⟨Sum.inl, Sum.inl_injective⟩)
      else O.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext T; simp only [porbits, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      have hex : ∃ x : α, porbit Q.face y = porbit Q.face (Sum.inl x) := by
        cases y with
        | inl x => exact ⟨x, rfl⟩
        | inr b =>
          cases b with
          | false => exact ⟨P.flip d₀, _z6 (Equiv.Perm.SameCycle.symm ⟨1, _z53 P hA1 d₀⟩)⟩
          | true => exact ⟨d₀, _z6 (Equiv.Perm.SameCycle.symm ⟨1, _z48 P hA1 d₀⟩)⟩
      rcases hex with ⟨x, hx⟩
      refine ⟨porbit P.face x, ⟨x, rfl⟩, ?_⟩
      rw [hx, _z57 P hA1 d₀ hsep x]
      simp only [mem_porbit]
    · rintro ⟨O, ⟨x, rfl⟩, rfl⟩
      refine ⟨Sum.inl x, ?_⟩
      rw [_z57 P hA1 d₀ hsep x]
      simp only [mem_porbit]
  rw [hmap, Finset.card_image_of_injOn]
  intro O1 _ O2 _ h12
  ext x
  have hmem := Finset.ext_iff.mp h12 (Sum.inl x)
  dsimp only at hmem
  split_ifs at hmem <;>
    simpa only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      reduceCtorEq, false_or, Sum.inl.injEq, exists_eq_right] using hmem
private lemma _z182 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (hsep : ¬ P.face.SameCycle d₀ (P.flip d₀))
    (idx : ℕ) (hidx : idx < P.outside.card) (hd₀ : (P.face ^ idx) P.root = d₀) :
    let Q := subPMap P hA1 d₀
    (∀ m ≤ idx, (Q.face ^ m) Q.root = Sum.inl ((P.face ^ m) P.root)) ∧
    (Q.face ^ (idx + 1)) Q.root = Sum.inr true ∧
    (∀ m, idx + 2 ≤ m → m ≤ P.outside.card + 1 → (Q.face ^ m) Q.root = Sum.inl ((P.face ^ (m - 1)) P.root)) := by
  intro Q
  have hne_e0 : ∀ m, (P.face ^ m) P.root ≠ P.flip d₀ := fun m h =>
    hsep ((hd₀ ▸ Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm.trans
      (h ▸ Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))
  have h1 : ∀ m ≤ idx, (Q.face ^ m) Q.root = Sum.inl ((P.face ^ m) P.root) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hne_d0 : (P.face ^ m) P.root ≠ d₀ := by
        intro h; rw [← hd₀, _z8, Nat.ModEq] at h
        change m % P.outside.card = idx % P.outside.card at h
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hidx] at h
        omega
      rw [_z79 P hA1 d₀ _ hne_d0 (hne_e0 m), ← Equiv.Perm.mul_apply, ← pow_succ']
  have h2 : (Q.face ^ (idx + 1)) Q.root = Sum.inr true := by
    rw [pow_succ', Equiv.Perm.mul_apply, h1 idx le_rfl, hd₀, _z48]
  have h3 : ∀ m, idx + 2 ≤ m → m ≤ P.outside.card + 1 →
      (Q.face ^ m) Q.root = Sum.inl ((P.face ^ (m - 1)) P.root) := by
    intro m hge hle
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (show idx + 1 ≤ m by omega) with rfl | hgt
      · rw [pow_succ', Equiv.Perm.mul_apply, h2, _z118, ← hd₀,
          ← Equiv.Perm.mul_apply, ← pow_succ', show idx + 1 + 1 - 1 = idx + 1 by omega]
      · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
        have hne_d0 : (P.face ^ (m - 1)) P.root ≠ d₀ := by
          intro h; rw [← hd₀, _z8, Nat.ModEq] at h
          change (m - 1) % P.outside.card = idx % P.outside.card at h
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hidx] at h
          omega
        rw [_z79 P hA1 d₀ _ hne_d0 (hne_e0 (m - 1)), ← Equiv.Perm.mul_apply, ← pow_succ',
          show m - 1 + 1 = m + 1 - 1 by omega]
  exact ⟨h1, h2, h3⟩
private lemma _z241 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (hsep : ¬ P.face.SameCycle d₀ (P.flip d₀))
    (idx : ℕ) (hidx : idx < P.outside.card) (hd₀ : (P.face ^ idx) P.root = d₀) :
    (subPMap P hA1 d₀).bdyWord (subPMap P hA1 d₀).root =
      (P.bdyWord P.root).take (idx + 1) ++ [2] ++ (P.bdyWord P.root).drop (idx + 1) := by
  set Q := subPMap P hA1 d₀
  have hsc0 : P.face.SameCycle P.root d₀ := hd₀ ▸ Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
  have hout : Q.outside = insert (Sum.inr true) (P.outside.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    change porbit Q.face (Sum.inl P.root) = _
    rw [_z57 P hA1 d₀ hsep P.root, if_pos hsc0]; rfl
  have hout_card : Q.outside.card = P.outside.card + 1 := by
    rw [hout, Finset.card_insert_of_notMem, Finset.card_map]
    intro h; rcases Finset.mem_map.mp h with ⟨_, _, h2⟩; cases h2
  obtain ⟨h1, h2, h3⟩ := _z182 P hA1 d₀ hsep idx hidx hd₀
  have htake_len : ((P.bdyWord P.root).take (idx + 1)).length = idx + 1 :=
    List.length_take_of_le (by simp [PMap.bdyWord]; omega)
  refine List.ext_getElem ?_ fun m hm1 hm2 => ?_
  · rw [List.length_append, List.length_append, htake_len, List.length_singleton, List.length_drop]
    simp only [PMap.bdyWord, List.length_map, List.length_range, hout_card]; omega
  · conv_lhs => simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
    by_cases hle : m ≤ idx
    · rw [h1 m hle, _z157]
      rw [List.getElem_append_left (by rw [List.length_append, htake_len, List.length_singleton]; omega),
        List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take]
      simp [PMap.bdyWord]
    · by_cases heq : m = idx + 1
      · subst heq; rw [h2, _z240]
        rw [List.getElem_append_left (by rw [List.length_append, htake_len, List.length_singleton]; omega),
          List.getElem_append_right (by rw [htake_len])]
        simp [htake_len]
      · rw [h3 m (by omega) (by simp only [PMap.bdyWord, List.length_map, List.length_range, hout_card] at hm1; omega),
          _z157]
        rw [List.getElem_append_right (by rw [List.length_append, htake_len, List.length_singleton]; omega),
          List.getElem_drop]
        have hidx_eq : idx + 1 + (m - ((P.bdyWord P.root).take (idx + 1) ++ [2]).length) = m - 1 := by
          rw [List.length_append, htake_len, List.length_singleton]; omega
        have hm_sub : m - 1 < (P.bdyWord P.root).length := by
          simp only [PMap.bdyWord, List.length_map, List.length_range]
          simp only [PMap.bdyWord, List.length_map, List.length_range, hout_card] at hm1; omega
        rw [_z17 rfl hidx_eq _ hm_sub]
        simp [PMap.bdyWord]
private lemma _z138 (P : PMap α) (hP : P.IsBasePatch)
    (d₀ : α) (hd₀ : d₀ ∈ P.outside) (h5 : (porbit P.face (P.flip d₀)).card = 5) :
    (subPMap P hP.1 d₀).IsBasePatch := by
  set Q := subPMap P hP.1 d₀
  set e₀ := P.flip d₀
  have hsep : ¬ P.face.SameCycle d₀ e₀ := PMap._z72 hP d₀
  have hsc0 : P.face.SameCycle P.root d₀ := mem_porbit.mp hd₀
  have hout : Q.outside = insert (Sum.inr true) (P.outside.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    change porbit Q.face (Sum.inl P.root) = _
    rw [_z57 P hP.1 d₀ hsep P.root, if_pos hsc0]; rfl
  have hadj_inl : ∀ d e, P.adj d e → Relation.ReflTransGen Q.adj (Sum.inl d) (Sum.inl e) := by
    intro d e hadj
    rcases hadj with hturn | rfl
    · exact Relation.ReflTransGen.single (Or.inl ((_z5 P d e).mpr hturn))
    · by_cases h1 : d = d₀
      · subst h1
        have s1 : Q.adj (Sum.inl d) (Sum.inr false) := Or.inr (by simp [Q, subPMap, subFlip, _z15])
        have s2 : Q.adj (Sum.inr false) (Sum.inr true) := Or.inl (_z25 P false true)
        have s3 : Q.adj (Sum.inr true) (Sum.inl (P.flip d)) := Or.inr (by simp [Q, subPMap, subFlip, _z15])
        exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
      · by_cases h2 : d = e₀
        · subst h2
          have s1 : Q.adj (Sum.inl e₀) (Sum.inr true) := Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀, (hP.1 d₀).2])
          have s2 : Q.adj (Sum.inr true) (Sum.inr false) := Or.inl (_z25 P true false)
          have s3 : Q.adj (Sum.inr false) (Sum.inl (P.flip e₀)) := Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀, (hP.1 d₀).1])
          exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
        · exact Relation.ReflTransGen.single (Or.inr (by simp [Q, subPMap, subFlip, _z15, h1, h2, e₀]))
  have hpent_bridge : ∀ b : Bool, Relation.ReflTransGen (Q.avoid (Sum.inr b)) (Sum.inl d₀) (Sum.inl e₀) := by
    intro b
    have hnotv : ∀ x : α, ¬ Q.turn.SameCycle (Sum.inr b) (Sum.inl x) := fun x h =>
      _z7 P x b h.symm
    have hstep_face : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
        Relation.ReflTransGen (Q.avoid (Sum.inr b)) (Sum.inl ((P.face ^ k) e₀)) (Sum.inl ((P.face ^ (k + 1)) e₀)) := by
      intro k hk1 hk4
      set x := (P.face ^ k) e₀
      have hne_e0 : x ≠ e₀ := by
        intro hx
        have hmod : k ≡ 0 [MOD (porbit P.face e₀).card] :=
          (_z8 P.face e₀ (m := k) (n := 0)).mp (by simpa using hx)
        rw [Nat.ModEq, h5] at hmod; omega
      have hne_d0 : x ≠ d₀ := fun hx => hsep (Equiv.Perm.SameCycle.symm ⟨k, hx⟩)
      have s1 : Q.avoid (Sum.inr b) (Sum.inl x) (Sum.inl (P.flip x)) :=
        ⟨hnotv x, hnotv (P.flip x), Or.inr (by simp [Q, subPMap, subFlip, _z15, hne_d0, hne_e0, e₀])⟩
      have s2 : Q.avoid (Sum.inr b) (Sum.inl (P.flip x)) (Sum.inl (P.face x)) :=
        ⟨hnotv (P.flip x), hnotv (P.face x), Or.inl ((_z5 P _ _).mpr
          (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl))⟩
      have hfx : P.face x = (P.face ^ (k + 1)) e₀ := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [← hfx]
      exact (Relation.ReflTransGen.single s1).tail s2
    have h0 : Q.avoid (Sum.inr b) (Sum.inl d₀) (Sum.inl ((P.face ^ 1) e₀)) := by
      refine ⟨hnotv d₀, hnotv _, Or.inl ((_z5 P _ _).mpr ?_)⟩
      have : (P.face ^ 1) e₀ = P.turn d₀ := by simp [PMap.face, e₀, (hP.1 d₀).1]
      rw [this]; exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    have h5e : (P.face ^ 5) e₀ = e₀ := by rw [← h5]; exact _z13 P.face e₀
    have w1 := hstep_face 1 (by omega) (by omega)
    have w2 := hstep_face 2 (by omega) (by omega)
    have w3 := hstep_face 3 (by omega) (by omega)
    have w4 := hstep_face 4 (by omega) (by omega)
    rw [h5e] at w4
    exact (((Relation.ReflTransGen.single h0).trans w1).trans w2).trans (w3.trans w4)
  rcases hP with ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro x; refine ⟨_z139 P hA1 d₀ x, ?_⟩
    cases x with
    | inl d =>
      simp only [Q, subPMap, subFlip, Equiv.coe_fn_mk, _z15]
      split_ifs <;> first | (intro h; cases h) | (intro h; exact (hA1 d).2 (Sum.inl.inj h))
    | inr b => cases b <;> simp [Q, subPMap, subFlip, _z15]
  ·
    intro x; cases x with
    | inl d =>
      change ¬ (subTurn P).SameCycle (Sum.inl d) (_z15 P d₀ (Sum.inl d))
      simp only [_z15]; split_ifs
      · exact _z7 P d false
      · exact _z7 P d true
      · rw [_z5]; exact hA2 d
    | inr b =>
      cases b <;> (intro h; exact _z7 P _ _ h.symm)
  ·
    intro x y hxy hfxy
    cases x with
    | inl d =>
      cases y with
      | inr b => exact absurd hxy (_z7 P d b)
      | inl e =>
        have hde : P.turn.SameCycle d e := (_z5 P d e).mp hxy
        change (subTurn P).SameCycle (_z15 P d₀ (Sum.inl d)) (_z15 P d₀ (Sum.inl e)) at hfxy
        simp only [_z15] at hfxy
        split_ifs at hfxy with hd1 he1 he2 hd2 he3 he4 hd3 he5 he6
        · subst hd1 he1; rfl
        · subst hd1 he2; exact absurd hde (hA2 d)
        · exact absurd hfxy.symm (_z7 P _ _)
        · subst hd2 he3; exact absurd hde.symm (hA2 e)
        · subst hd2 he4; rfl
        · exact absurd hfxy.symm (_z7 P _ _)
        · exact absurd hfxy (_z7 P _ _)
        · exact absurd hfxy (_z7 P _ _)
        · rw [_z5] at hfxy; exact congrArg Sum.inl (hA3 d e hde hfxy)
    | inr b1 =>
      cases y with
      | inl e => exact absurd hxy.symm (_z7 P e b1)
      | inr b2 =>
        cases b1 <;> cases b2
        · rfl
        · exfalso; change (subTurn P).SameCycle (Sum.inl d₀) (Sum.inl (P.flip d₀)) at hfxy
          rw [_z5] at hfxy; exact hA2 d₀ hfxy
        · exfalso; change (subTurn P).SameCycle (Sum.inl (P.flip d₀)) (Sum.inl d₀) at hfxy
          rw [_z5] at hfxy; exact hA2 d₀ hfxy.symm
        · rfl
  ·
    intro x y
    have hinr_to_d0 : ∀ b : Bool, Relation.ReflTransGen Q.adj (Sum.inr b) (Sum.inl d₀) := fun b => by
      have s_fd : Q.adj (Sum.inr false) (Sum.inl d₀) := Or.inr rfl
      have s_tf : Q.adj (Sum.inr true) (Sum.inr false) := Or.inl (_z25 P true false)
      cases b
      · exact Relation.ReflTransGen.single s_fd
      · exact (Relation.ReflTransGen.single s_tf).tail s_fd
    have hd0_to_inr : ∀ b : Bool, Relation.ReflTransGen Q.adj (Sum.inl d₀) (Sum.inr b) := fun b => by
      have s_df : Q.adj (Sum.inl d₀) (Sum.inr false) := Or.inr (by simp [Q, subPMap, subFlip, _z15])
      have s_ft : Q.adj (Sum.inr false) (Sum.inr true) := Or.inl (_z25 P false true)
      cases b
      · exact Relation.ReflTransGen.single s_df
      · exact (Relation.ReflTransGen.single s_df).tail s_ft
    have hall_inl : ∀ d e, Relation.ReflTransGen Q.adj (Sum.inl d) (Sum.inl e) := fun d e =>
      (hA4 d e).rec Relation.ReflTransGen.refl fun _ hstep ih => ih.trans (hadj_inl _ _ hstep)
    cases x with
    | inl d => cases y with
      | inl e => exact hall_inl d e
      | inr b => exact (hall_inl d d₀).trans (hd0_to_inr b)
    | inr b => cases y with
      | inl e => exact (hinr_to_d0 b).trans (hall_inl d₀ e)
      | inr b2 => exact Relation.ReflTransGen.single (Or.inl (_z25 P b b2))
  ·
    change 3 ≤ (porbits (subTurn P)).card; rw [_z97]; omega
  ·
    intro v x y hvx hvy
    cases v with
    | inr b =>
      cases x with
      | inr bx => exact absurd (_z25 P b bx) hvx
      | inl d =>
        cases y with
        | inr by_ => exact absurd (_z25 P b by_) hvy
        | inl e =>
          have hnotv : ∀ z : α, ¬ Q.turn.SameCycle (Sum.inr b) (Sum.inl z) := fun z h =>
            _z7 P z b h.symm
          have hstep : ∀ z w, P.adj z w → Relation.ReflTransGen (Q.avoid (Sum.inr b)) (Sum.inl z) (Sum.inl w) := by
            intro z w hzw; rcases hzw with ht | rfl
            · exact Relation.ReflTransGen.single ⟨hnotv z, hnotv w, Or.inl ((_z5 P z w).mpr ht)⟩
            · by_cases h1 : z = d₀
              · subst h1; exact hpent_bridge b
              · by_cases h2 : z = e₀
                · subst h2
                  have hrev : Relation.ReflTransGen (Q.avoid (Sum.inr b)) (Sum.inl e₀) (Sum.inl d₀) := by
                    have hsymm : ∀ u1 u2, Q.avoid (Sum.inr b) u1 u2 → Q.avoid (Sum.inr b) u2 u1 := by
                      rintro u1 u2 ⟨h1, h2, ht | rfl⟩
                      · exact ⟨h2, h1, Or.inl ht.symm⟩
                      · exact ⟨h2, h1, Or.inr (_z139 P hA1 d₀ u1)⟩
                    exact (hpent_bridge b).rec Relation.ReflTransGen.refl fun _ hst ih =>
                      (Relation.ReflTransGen.single (hsymm _ _ hst)).trans ih
                  simpa [e₀, (hA1 d₀).1] using hrev
                · exact Relation.ReflTransGen.single ⟨hnotv z, hnotv (P.flip z),
                    Or.inr (by simp [Q, subPMap, subFlip, _z15, h1, h2, e₀])⟩
          exact (hA4 d e).rec Relation.ReflTransGen.refl fun _ hst ih => ih.trans (hstep _ _ hst)
    | inl u =>
      have hnotu_inr : ∀ b : Bool, ¬ Q.turn.SameCycle (Sum.inl u) (Sum.inr b) := _z7 P u
      have hstep : ∀ z w, P.avoid u z w → Relation.ReflTransGen (Q.avoid (Sum.inl u)) (Sum.inl z) (Sum.inl w) := by
        rintro z w ⟨huz, huw, ht | rfl⟩
        · exact Relation.ReflTransGen.single
            ⟨fun h => huz ((_z5 P u z).mp h),
             fun h => huw ((_z5 P u w).mp h),
             Or.inl ((_z5 P z w).mpr ht)⟩
        · by_cases h1 : z = d₀
          · subst h1
            have s1 : Q.avoid (Sum.inl u) (Sum.inl z) (Sum.inr false) :=
              ⟨fun h => huz ((_z5 P u z).mp h), hnotu_inr false,
               Or.inr (by simp [Q, subPMap, subFlip, _z15])⟩
            have s2 : Q.avoid (Sum.inl u) (Sum.inr false) (Sum.inr true) :=
              ⟨hnotu_inr false, hnotu_inr true, Or.inl (_z25 P false true)⟩
            have s3 : Q.avoid (Sum.inl u) (Sum.inr true) (Sum.inl (P.flip z)) :=
              ⟨hnotu_inr true, fun h => huw ((_z5 P u _).mp h),
               Or.inr rfl⟩
            exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
          · by_cases h2 : z = e₀
            · subst h2
              have s1 : Q.avoid (Sum.inl u) (Sum.inl e₀) (Sum.inr true) :=
                ⟨fun h => huz ((_z5 P u _).mp h), hnotu_inr true,
                 Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀, (hA1 d₀).2])⟩
              have s2 : Q.avoid (Sum.inl u) (Sum.inr true) (Sum.inr false) :=
                ⟨hnotu_inr true, hnotu_inr false, Or.inl (_z25 P true false)⟩
              have s3 : Q.avoid (Sum.inl u) (Sum.inr false) (Sum.inl (P.flip e₀)) :=
                ⟨hnotu_inr false, fun h => huw ((_z5 P u _).mp h),
                 Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀, (hA1 d₀).1])⟩
              exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
            · exact Relation.ReflTransGen.single
                ⟨fun h => huz ((_z5 P u z).mp h),
                 fun h => huw ((_z5 P u _).mp h),
                 Or.inr (by simp [Q, subPMap, subFlip, _z15, h1, h2, e₀])⟩
      have hall_inl : ∀ d e, ¬ P.turn.SameCycle u d → ¬ P.turn.SameCycle u e →
          Relation.ReflTransGen (Q.avoid (Sum.inl u)) (Sum.inl d) (Sum.inl e) := fun d e hud hue =>
        (hA6 u d e hud hue).rec Relation.ReflTransGen.refl fun _ hst ih => ih.trans (hstep _ _ hst)
      have hex_nb : ∃ z : α, ¬ P.turn.SameCycle u z ∧
          (∀ b : Bool, Relation.ReflTransGen (Q.avoid (Sum.inl u)) (Sum.inr b) (Sum.inl z) ∧
                       Relation.ReflTransGen (Q.avoid (Sum.inl u)) (Sum.inl z) (Sum.inr b)) := by
        by_cases hud0 : P.turn.SameCycle u d₀
        · have hue0 : ¬ P.turn.SameCycle u e₀ := fun h => hA2 d₀ (hud0.symm.trans h)
          refine ⟨e₀, hue0, fun b => ?_⟩
          have s_te : Q.avoid (Sum.inl u) (Sum.inr true) (Sum.inl e₀) :=
            ⟨hnotu_inr true, fun h => hue0 ((_z5 P u e₀).mp h),
             Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀])⟩
          have s_et : Q.avoid (Sum.inl u) (Sum.inl e₀) (Sum.inr true) :=
            ⟨fun h => hue0 ((_z5 P u e₀).mp h), hnotu_inr true,
             Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀, (hA1 d₀).2])⟩
          have s_ft : Q.avoid (Sum.inl u) (Sum.inr false) (Sum.inr true) :=
            ⟨hnotu_inr false, hnotu_inr true, Or.inl (_z25 P false true)⟩
          have s_tf : Q.avoid (Sum.inl u) (Sum.inr true) (Sum.inr false) :=
            ⟨hnotu_inr true, hnotu_inr false, Or.inl (_z25 P true false)⟩
          cases b
          · exact ⟨(Relation.ReflTransGen.single s_ft).tail s_te, (Relation.ReflTransGen.single s_et).tail s_tf⟩
          · exact ⟨Relation.ReflTransGen.single s_te, Relation.ReflTransGen.single s_et⟩
        · refine ⟨d₀, hud0, fun b => ?_⟩
          have s_fd : Q.avoid (Sum.inl u) (Sum.inr false) (Sum.inl d₀) :=
            ⟨hnotu_inr false, fun h => hud0 ((_z5 P u d₀).mp h),
             Or.inr (by simp [Q, subPMap, subFlip, _z15])⟩
          have s_df : Q.avoid (Sum.inl u) (Sum.inl d₀) (Sum.inr false) :=
            ⟨fun h => hud0 ((_z5 P u d₀).mp h), hnotu_inr false,
             Or.inr (by simp [Q, subPMap, subFlip, _z15])⟩
          have s_tf : Q.avoid (Sum.inl u) (Sum.inr true) (Sum.inr false) :=
            ⟨hnotu_inr true, hnotu_inr false, Or.inl (_z25 P true false)⟩
          have s_ft : Q.avoid (Sum.inl u) (Sum.inr false) (Sum.inr true) :=
            ⟨hnotu_inr false, hnotu_inr true, Or.inl (_z25 P false true)⟩
          cases b
          · exact ⟨Relation.ReflTransGen.single s_fd, Relation.ReflTransGen.single s_df⟩
          · exact ⟨(Relation.ReflTransGen.single s_tf).tail s_fd, (Relation.ReflTransGen.single s_df).tail s_ft⟩
      rcases hex_nb with ⟨z, huz, hz_conn⟩
      cases x with
      | inl d =>
        have hud : ¬ P.turn.SameCycle u d := fun h => hvx ((_z5 P u d).mpr h)
        cases y with
        | inl e => exact hall_inl d e hud (fun h => hvy ((_z5 P u e).mpr h))
        | inr b => exact (hall_inl d z hud huz).trans (hz_conn b).2
      | inr b =>
        cases y with
        | inl e => exact (hz_conn b).1.trans (hall_inl z e huz (fun h => hvy ((_z5 P u e).mpr h)))
        | inr b2 => exact Relation.ReflTransGen.single ⟨hnotu_inr b, hnotu_inr b2, Or.inl (_z25 P b b2)⟩
  ·
    change (porbits (subTurn P)).card + (porbits Q.face).card = Fintype.card (α ⊕ Bool) / 2 + 2
    rw [_z97, _z129 P hA1 d₀ hsep, Fintype.card_sum, Fintype.card_bool]
    omega
  ·
    intro x y hfxy htxy
    cases x with
    | inl d => cases y with
      | inr b => exact absurd htxy (_z7 P d b)
      | inl e =>
        exact congrArg Sum.inl (hA8 d e ((_z27 P hA1 d₀ d e).mp hfxy)
          ((_z5 P d e).mp htxy))
    | inr b1 => cases y with
      | inl e => exact absurd htxy.symm (_z7 P e b1)
      | inr b2 =>
        cases b1 <;> cases b2
        · rfl
        · exfalso
          have h1 : Q.face.SameCycle (Sum.inl e₀) (Sum.inr false) := ⟨1, _z53 P hA1 d₀⟩
          have h2 : Q.face.SameCycle (Sum.inl d₀) (Sum.inr true) := ⟨1, _z48 P hA1 d₀⟩
          exact hsep ((_z27 P hA1 d₀ d₀ e₀).mp ((h2.trans hfxy.symm).trans h1.symm))
        · exfalso
          have h1 : Q.face.SameCycle (Sum.inl e₀) (Sum.inr false) := ⟨1, _z53 P hA1 d₀⟩
          have h2 : Q.face.SameCycle (Sum.inl d₀) (Sum.inr true) := ⟨1, _z48 P hA1 d₀⟩
          exact hsep ((_z27 P hA1 d₀ d₀ e₀).mp ((h2.trans hfxy).trans h1.symm))
        · rfl
  ·
    intro x; cases x with
    | inl d =>
      rw [_z157]
      rcases hA9 d with h3 | ⟨h2, e, heout, htde⟩
      · exact Or.inl h3
      · refine Or.inr ⟨h2, Sum.inl e, ?_, (_z5 P d e).mpr htde⟩
        rw [hout]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, heout, rfl⟩)
    | inr b =>
      refine Or.inr ⟨_z240 P hA1 d₀ b, Sum.inr true, ?_, _z25 P b true⟩
      rw [hout]; exact Finset.mem_insert_self _ _
  ·
    intro F hFin
    rw [PMap.inside, Finset.mem_erase] at hFin
    rcases Finset.mem_image.mp hFin.2 with ⟨y, _, rfl⟩
    have hex : ∃ x : α, porbit Q.face y = porbit Q.face (Sum.inl x) := by
      cases y with
      | inl x => exact ⟨x, rfl⟩
      | inr b =>
        cases b with
        | false => exact ⟨e₀, _z6 (Equiv.Perm.SameCycle.symm ⟨1, _z53 P hA1 d₀⟩)⟩
        | true => exact ⟨d₀, _z6 (Equiv.Perm.SameCycle.symm ⟨1, _z48 P hA1 d₀⟩)⟩
    rcases hex with ⟨x, hx⟩
    rw [hx, _z57 P hA1 d₀ hsep x]
    have hnot_d0 : ¬ P.face.SameCycle x d₀ := fun h => by
      apply hFin.1; rw [hx, _z57 P hA1 d₀ hsep x, if_pos h, hout]
      congr 1; congr 1; exact _z6 (h.trans hsc0.symm)
    rw [if_neg hnot_d0]
    by_cases hxe : P.face.SameCycle x e₀
    · rw [if_pos hxe, Finset.card_insert_of_notMem, Finset.card_map, _z6 hxe, h5]
      · right; rfl
      · intro h; rcases Finset.mem_map.mp h with ⟨_, _, h2⟩; cases h2
    · rw [if_neg hxe, Finset.card_map]
      apply hA10
      rw [PMap.inside, Finset.mem_erase]
      refine ⟨fun h => ?_, _z21 P.face x⟩
      have hxout : x ∈ P.outside := h ▸ _z11 P.face x
      exact hnot_d0 ((mem_porbit.mp hxout).symm.trans hsc0)
private lemma _z306 (P : PMap α) (hP : P.IsBasePatch) (d₀ : α)
    (hd₀_out : d₀ ∈ P.outside) (hdeg1 : P.deg (P.face d₀) = 2) (hne_root : P.face d₀ ≠ P.root) :
    (subPMap P hP.1 d₀).Iso (subPMap P hP.1 (P.face d₀)) := by
  set d₁ := P.face d₀
  set e₀ := P.flip d₀
  set e₁ := P.flip d₁
  have ht_d1 : P.turn d₁ = e₀ ∧ P.turn e₀ = d₁ := by
    have hinv : P.turn (P.turn d₁) = d₁ := by
      have h2 := _z13 P.turn d₁
      change (P.turn ^ P.deg d₁) d₁ = d₁ at h2
      rw [hdeg1, pow_two, Equiv.Perm.mul_apply] at h2; exact h2
    have hte0 : P.turn e₀ = d₁ := rfl
    exact ⟨P.turn.injective (hinv.trans hte0.symm), hte0⟩
  have he0_ne_d1 : e₀ ≠ d₁ := fun h => PMap._z75 hP d₁ (h ▸ ht_d1.2)
  have hd0_ne_d1 : d₀ ≠ d₁ := fun h => by
    have hsc : P.turn.SameCycle d₁ e₀ := Equiv.Perm.SameCycle.symm ⟨1, ht_d1.2⟩
    rw [← h] at hsc; exact hP.2.1 d₀ hsc
  have hd0_ne_e1 : d₀ ≠ P.flip d₁ := fun h => by
    apply he0_ne_d1; dsimp only [e₀]; rw [h]; exact (hP.1 d₁).1
  have he0_ne_e1 : e₀ ≠ P.flip d₁ := fun h => hd0_ne_d1 (P.flip.injective h)
  have hd0_ne_e0 : d₀ ≠ e₀ := (hP.1 d₀).2.symm
  have hd1_ne_e1 : d₁ ≠ P.flip d₁ := (hP.1 d₁).2.symm
  have hroot_ne_e0 : P.root ≠ e₀ := fun h => by
    have hr : P.root ∈ P.outside := _z11 P.face P.root
    rw [h] at hr; exact PMap._z45 hP hd₀_out hr
  let sw : Equiv.Perm (α ⊕ Bool) :=
    Equiv.swap (Sum.inr false) (Sum.inl e₀) * Equiv.swap (Sum.inr true) (Sum.inl d₁)
  have hsw_fl : sw (Sum.inr false) = Sum.inl e₀ := by
    simp only [sw, Equiv.Perm.mul_apply]
    rw [show Equiv.swap (Sum.inr true) (Sum.inl d₁) (Sum.inr false) = Sum.inr false from
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), Equiv.swap_apply_left]
  have hsw_e0 : sw (Sum.inl e₀) = Sum.inr false := by
    simp only [sw, Equiv.Perm.mul_apply]
    rw [show Equiv.swap (Sum.inr true) (Sum.inl d₁) (Sum.inl e₀) = Sum.inl e₀ from
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [he0_ne_d1]), Equiv.swap_apply_right]
  have hsw_tr : sw (Sum.inr true) = Sum.inl d₁ := by
    simp only [sw, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [he0_ne_d1.symm])]
  have hsw_d1 : sw (Sum.inl d₁) = Sum.inr true := by
    simp only [sw, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
  have hsw_other : ∀ d : α, d ≠ e₀ → d ≠ d₁ → sw (Sum.inl d) = Sum.inl d := fun d h1 h2 => by
    simp only [sw, Equiv.Perm.mul_apply]
    rw [show Equiv.swap (Sum.inr true) (Sum.inl d₁) (Sum.inl d) = Sum.inl d from
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [h2]),
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [h1])]
  refine ⟨sw, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | inr b =>
      cases b with
      | false =>
        change sw (Sum.inl d₀) = _z15 P d₁ (sw (Sum.inr false))
        rw [hsw_other d₀ hd0_ne_e0 hd0_ne_d1, hsw_fl]
        simp only [_z15, he0_ne_d1, he0_ne_e1, ite_false]
        exact congrArg Sum.inl (hP.1 d₀).1.symm
      | true =>
        change sw (Sum.inl e₀) = _z15 P d₁ (sw (Sum.inr true))
        rw [hsw_e0, hsw_tr]
        simp only [_z15, ite_true]
    | inl d =>
      by_cases h1 : d = d₀
      · subst h1
        change sw (_z15 P d (Sum.inl d)) = _z15 P d₁ (sw (Sum.inl d))
        rw [hsw_other d hd0_ne_e0 hd0_ne_d1]
        simp only [_z15, ite_true, hd0_ne_d1, hd0_ne_e1, ite_false]
        exact hsw_fl
      · by_cases h2 : d = e₀
        · subst h2
          change sw (_z15 P d₀ (Sum.inl e₀)) = _z15 P d₁ (sw (Sum.inl e₀))
          rw [hsw_e0]
          have h1' : P.flip d₀ ≠ d₀ := (hP.1 d₀).2
          simp only [_z15, e₀, h1', ite_false, ite_true]
          exact hsw_tr
        · by_cases h3 : d = d₁
          · subst h3
            change sw (_z15 P d₀ (Sum.inl d₁)) = _z15 P d₁ (sw (Sum.inl d₁))
            rw [hsw_d1]
            have h2' : d₁ ≠ P.flip d₀ := h2
            simp only [_z15, h1, h2', ite_false]
            exact hsw_other (P.flip d₁) he0_ne_e1.symm hd1_ne_e1.symm
          · by_cases h4 : d = P.flip d₁
            · subst h4
              change sw (_z15 P d₀ (Sum.inl (P.flip d₁))) = _z15 P d₁ (sw (Sum.inl (P.flip d₁)))
              rw [hsw_other (P.flip d₁) he0_ne_e1.symm hd1_ne_e1.symm]
              have h2' : P.flip d₁ ≠ P.flip d₀ := h2
              simp only [_z15, h1, h2', hd1_ne_e1.symm, ite_false, ite_true, (hP.1 d₁).1]
              exact hsw_d1
            · have hf2 : P.flip d ≠ e₀ := fun h => h1 (P.flip.injective h)
              have hf3 : P.flip d ≠ d₁ := fun h => h4 ((hP.1 d).1.symm.trans (congrArg P.flip h))
              have h2' : d ≠ P.flip d₀ := h2
              change sw (_z15 P d₀ (Sum.inl d)) = _z15 P d₁ (sw (Sum.inl d))
              rw [hsw_other d h2 h3]
              simp only [_z15, h1, h2', h3, h4, ite_false]
              exact hsw_other (P.flip d) hf2 hf3
  · intro x
    cases x with
    | inr b =>
      cases b with
      | false =>
        change sw (Sum.inr true) = subTurn P (sw (Sum.inr false))
        rw [hsw_tr, hsw_fl]; simp [subTurn, ht_d1.2]
      | true =>
        change sw (Sum.inr false) = subTurn P (sw (Sum.inr true))
        rw [hsw_fl, hsw_tr]; simp [subTurn, ht_d1.1]
    | inl d =>
      by_cases h1 : d = e₀
      · subst h1
        change sw (Sum.inl (P.turn e₀)) = subTurn P (sw (Sum.inl e₀))
        rw [ht_d1.2, hsw_d1, hsw_e0]; simp [subTurn]
      · by_cases h2 : d = d₁
        · subst h2
          change sw (Sum.inl (P.turn d₁)) = subTurn P (sw (Sum.inl d₁))
          rw [ht_d1.1, hsw_e0, hsw_d1]; simp [subTurn]
        · have ht1 : P.turn d ≠ e₀ := fun h => h2 (P.turn.injective (h.trans ht_d1.1.symm))
          have ht2 : P.turn d ≠ d₁ := fun h => h1 (P.turn.injective (h.trans ht_d1.2.symm))
          change sw (Sum.inl (P.turn d)) = subTurn P (sw (Sum.inl d))
          rw [hsw_other (P.turn d) ht1 ht2, hsw_other d h1 h2]; simp [subTurn]
  · change sw (Sum.inl P.root) = Sum.inl P.root
    exact hsw_other P.root hroot_ne_e0 hne_root.symm
private lemma _z243 (k j : ℕ) (hj : j < (side k).length) :
    (side k)[j] = if j % 2 = 0 ∧ 0 < j then 3 else 2 := by
  induction k generalizing j with
  | zero =>
    simp only [side, List.replicate_zero, List.flatten_nil] at hj ⊢
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp
  | succ k ih =>
    have hsp : side (k + 1) = side k ++ [2, 3] := by
      simp only [side, List.replicate_succ', List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append]
    have hlen : (side k).length = 2 * k + 1 := PMap._z19 k
    refine (_z17 hsp rfl hj (by rw [← hsp]; exact hj)).trans ?_
    by_cases hlt : j < (side k).length
    · rw [List.getElem_append_left hlt]; exact ih j hlt
    · rw [List.getElem_append_right (by omega)]
      have hsub : j - (side k).length = 0 ∨ j - (side k).length = 1 := by
        rw [PMap._z19] at hj; omega
      rcases hsub with h0 | h1
      · have hj1 : j = 2 * k + 1 := by omega
        simp [h0, hlen, hj1]
      · have hj2 : j = 2 * k + 2 := by omega
        simp [h1, hlen, hj2]
private lemma _z148 : ∀ (sides : List ℕ) (h : 0 < (_z0 sides).length),
    (_z0 sides)[0] = 2
  | [], h => by simp [_z0] at h
  | a :: rest, h => by
    have hcat : _z0 (a :: rest) = side a ++ _z0 rest := by
      simp [_z0]
    refine (_z17 hcat rfl h (by rw [← hcat]; exact h)).trans ?_
    rw [List.getElem_append_left (by rw [PMap._z19]; omega)]
    rw [_z243]; simp
private lemma _z193 : ∀ (sides : List ℕ) (j : ℕ)
    (hj : j + 1 < (_z0 sides).length),
    ¬ ((_z0 sides)[j]'(by omega) = 3 ∧ (_z0 sides)[j + 1]'hj = 3)
  | [], j, hj => by simp [_z0] at hj
  | a :: rest, j, hj => by
    have hcat : _z0 (a :: rest) = side a ++ _z0 rest := by
      simp [_z0]
    intro ⟨h1, h2⟩
    have h1' : (side a ++ _z0 rest)[j]'(by rw [← hcat]; omega) = 3 :=
      (_z17 hcat rfl _ _).symm.trans h1
    have h2' : (side a ++ _z0 rest)[j + 1]'(by rw [← hcat]; exact hj) = 3 :=
      (_z17 hcat rfl _ _).symm.trans h2
    by_cases hlt : j + 1 < (side a).length
    · rw [List.getElem_append_left (by omega), _z243] at h1'
      rw [List.getElem_append_left hlt, _z243] at h2'
      split_ifs at h1' h2' <;> omega
    · by_cases heq : j + 1 = (side a).length
      · rw [List.getElem_append_right (by omega)] at h2'
        have hpos : 0 < (_z0 rest).length := by
          rw [hcat, List.length_append] at hj; omega
        have hhd := _z148 rest hpos
        have hsub : j + 1 - (side a).length = 0 := by omega
        have h2'' : (_z0 rest)[0]'hpos = 3 :=
          (_z17 rfl hsub _ hpos).symm.trans h2'
        omega
      · rw [List.getElem_append_right (by omega)] at h1' h2'
        have hsub : j + 1 - (side a).length = (j - (side a).length) + 1 := by omega
        have hjr : (j - (side a).length) + 1 < (_z0 rest).length := by
          rw [hcat, List.length_append] at hj; omega
        exact _z193 rest (j - (side a).length) hjr
          ⟨h1', (_z17 rfl hsub _ hjr).symm.trans h2'⟩
private lemma _z278 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    {d : α} (hd : d ∈ P.outside) : ¬ (P.deg d = 3 ∧ P.deg (P.face d) = 3) := by
  have hL : P.outside.card = (_z0 sides).length := _z49 hP
  obtain ⟨m, hm_lt, hm_eq⟩ := (_z42 P.face P.root).exists_pow_eq (_z11 P.face P.root) hd
  change m < P.outside.card at hm_lt
  have hdeg_m : P.deg ((P.face ^ m) P.root) = (_z0 sides)[m]'(by omega) := by
    have hget := congrArg (fun l => l[m]?) hP.2
    rw [List.getElem?_eq_getElem (by simp [PMap.bdyWord]; exact hm_lt),
      List.getElem?_eq_getElem (by omega)] at hget
    have := Option.some.inj hget
    simpa [PMap.bdyWord] using this
  have hnext : P.face ((P.face ^ m) P.root) = (P.face ^ ((m + 1) % P.outside.card)) P.root := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', _z8]
    exact (Nat.mod_modEq (m + 1) _).symm
  have hdeg_n : P.deg (P.face ((P.face ^ m) P.root)) =
      (_z0 sides)[(m + 1) % P.outside.card]'(by rw [← hL]; exact Nat.mod_lt _ (by omega)) := by
    rw [hnext]
    have hlt2 : (m + 1) % P.outside.card < P.outside.card := Nat.mod_lt _ (by omega)
    have hget := congrArg (fun l => l[(m + 1) % P.outside.card]?) hP.2
    rw [List.getElem?_eq_getElem (by simp [PMap.bdyWord]; exact hlt2),
      List.getElem?_eq_getElem (by omega)] at hget
    have := Option.some.inj hget
    simpa [PMap.bdyWord] using this
  rw [← hm_eq, hdeg_m, hdeg_n]
  by_cases hlast : m + 1 < P.outside.card
  · have hmod : (m + 1) % P.outside.card = m + 1 := Nat.mod_eq_of_lt hlast
    intro ⟨h1, h2⟩
    exact _z193 sides m (by omega)
      ⟨h1, (_z17 rfl hmod _ (by omega)).symm.trans h2⟩
  · have hmod : (m + 1) % P.outside.card = 0 := by
      have : m + 1 = P.outside.card := by omega
      rw [this, Nat.mod_self]
    intro ⟨_, h2⟩
    have h2' : (_z0 sides)[0]'(by omega) = 3 :=
      (_z17 rfl hmod _ (by omega)).symm.trans h2
    have hhd := _z148 sides (by omega)
    omega
private lemma _z262 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (p q : Fin sides.sum) (hqp : q ≠ p) (h5 : (PMap.bdyFace P sides p).card = 5) :
    PMap.bdyFace P sides q ≠ PMap.bdyFace P sides p := by
  classical
  have hL : P.outside.card = (_z0 sides).length := _z49 hP
  have hS_pos : 0 < sides.sum := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  have hstep_deg2 : ∀ d ∈ P.outside, P.deg (P.face d) = 2 → P.face (P.flip (P.face d)) = P.flip d := by
    intro d _ hdeg
    have hinv : P.turn (P.turn (P.face d)) = P.face d := by
      have h2 := _z13 P.turn (P.face d)
      change (P.turn ^ P.deg (P.face d)) (P.face d) = P.face d at h2
      rw [hdeg, pow_two, Equiv.Perm.mul_apply] at h2; exact h2
    have htf : P.turn (P.flip d) = P.face d := rfl
    have htf2 : P.turn (P.face d) = P.flip d :=
      P.turn.injective (by rw [hinv, htf])
    change P.turn (P.flip (P.flip (P.face d))) = P.flip d
    rw [(hP.1.1 _).1, htf2]
  let idx3 : Fin sides.sum → ℕ := fun r =>
    if h0 : r.val = 0 then
      (PMap._z3 sides)[sides.sum - 1]'(by rw [PMap._z2]; omega)
    else
      (PMap._z3 sides)[r.val - 1]'(by rw [PMap._z2]; omega)
  have hidx3_lt : ∀ r, idx3 r < P.outside.card := fun r => by
    dsimp only [idx3]; split_ifs
    · rw [hL]; exact _z35 _ _
    · rw [hL]; exact _z35 _ _
  have hidx3_deg : ∀ r, P.deg ((P.face ^ idx3 r) P.root) = 3 := fun r => by
    have hmem : idx3 r ∈ PMap._z3 sides := by
      dsimp only [idx3]; split_ifs <;> exact List.getElem_mem _
    obtain ⟨hlt, h3⟩ := (mem_threePositions_iff sides (idx3 r)).mp hmem
    have hget := congrArg (fun l => l[idx3 r]?) hP.2
    rw [List.getElem?_eq_getElem (by simp [PMap.bdyWord]; exact hidx3_lt r),
      List.getElem?_eq_getElem hlt] at hget
    have := Option.some.inj hget
    simpa [PMap.bdyWord, h3] using this
  have hidx3_inj : idx3 q ≠ idx3 p := by
    have hsorted := List.pairwise_iff_getElem.mp (PMap._z39 sides)
    intro heq
    dsimp only [idx3] at heq
    split_ifs at heq with hq0 hp0
    · exact hqp (Fin.ext (by omega))
    · have hp_lt : p.val - 1 < sides.sum - 1 := by omega
      have := hsorted (p.val - 1) (sides.sum - 1) (by rw [PMap._z2]; omega)
        (by rw [PMap._z2]; omega) hp_lt
      omega
    · have hq_lt : q.val - 1 < sides.sum - 1 := by omega
      have := hsorted (q.val - 1) (sides.sum - 1) (by rw [PMap._z2]; omega)
        (by rw [PMap._z2]; omega) hq_lt
      omega
    · by_cases hlt : q.val - 1 < p.val - 1
      · have := hsorted (q.val - 1) (p.val - 1) (by rw [PMap._z2]; omega)
          (by rw [PMap._z2]; omega) hlt
        omega
      · have hgt : p.val - 1 < q.val - 1 := by
          have : q.val ≠ p.val := fun h => hqp (Fin.ext h)
          omega
        have := hsorted (p.val - 1) (q.val - 1) (by rw [PMap._z2]; omega)
          (by rw [PMap._z2]; omega) hgt
        omega
  have hidx3_mem : ∀ r, P.flip ((P.face ^ idx3 r) P.root) ∈ PMap.bdyFace P sides r := by
    intro r
    rcases hr : r.val with _ | k
    ·
      set j0 := (PMap._z3 sides)[sides.sum - 1]'(by rw [PMap._z2]; omega)
      have hj0_eq : idx3 r = j0 := by dsimp only [idx3]; rw [dif_pos hr]
      rw [hj0_eq]
      have hwalk : ∀ m, j0 ≤ m → m ≤ P.outside.card →
          P.face.SameCycle (P.flip ((P.face ^ m) P.root)) (P.flip ((P.face ^ j0) P.root)) := by
        intro m hge hle
        induction m with
        | zero =>
          have : j0 = 0 := by omega
          rw [this]
        | succ m ih =>
          rcases eq_or_lt_of_le (show j0 ≤ m + 1 by omega) with heq | hgt
          · rw [← heq]
          · have hlt_L : m + 1 ≤ P.outside.card := hle
            have hdeg_succ : P.deg (P.face ((P.face ^ m) P.root)) = 2 := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ']
              by_cases hlast : m + 1 < P.outside.card
              · have hnot3 : m + 1 ∉ PMap._z3 sides := by
                  intro hmem
                  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem
                  have hi_le : i ≤ sides.sum - 1 := by rw [PMap._z2] at hi; omega
                  rcases eq_or_lt_of_le hi_le with rfl | hilt
                  · have : j0 = m + 1 := hi_eq; omega
                  · have hsorted := List.pairwise_iff_getElem.mp (PMap._z39 sides)
                    have := hsorted i (sides.sum - 1) hi (by rw [PMap._z2]; omega) hilt
                    have : j0 = (PMap._z3 sides)[sides.sum - 1]'(by rw [PMap._z2]; omega) := rfl
                    omega
                have hget := congrArg (fun l => l[m + 1]?) hP.2
                rw [List.getElem?_eq_getElem (by simp [PMap.bdyWord]; exact hlast),
                  List.getElem?_eq_getElem (by omega)] at hget
                have hd : P.deg ((P.face ^ (m + 1)) P.root) = (_z0 sides)[m + 1]'(by omega) := by
                  simpa [PMap.bdyWord] using Option.some.inj hget
                have hne3 : P.deg ((P.face ^ (m + 1)) P.root) ≠ 3 := fun h3 =>
                  hnot3 ((mem_threePositions_iff sides (m + 1)).mpr ⟨by omega, hd ▸ h3⟩)
                rcases hP.1.2.2.2.2.2.2.2.2.1 ((P.face ^ (m + 1)) P.root) with h3 | ⟨h2, _⟩
                · exact absurd h3 hne3
                · exact h2
              · have heqL : m + 1 = P.outside.card := by omega
                rw [heqL, show (P.face ^ P.outside.card) P.root = P.root from _z13 P.face P.root]
                have hget := congrArg (fun l => l[0]?) hP.2
                rw [List.getElem?_eq_getElem (by rw [PMap.bdyWord, List.length_map, List.length_range]; omega),
                  List.getElem?_eq_getElem (by rw [← hL]; omega)] at hget
                have hd : P.deg P.root = (_z0 sides)[0]'(by rw [← hL]; omega) := by
                  simpa [PMap.bdyWord] using Option.some.inj hget
                rw [hd, _z148 sides (by rw [← hL]; omega)]
            have hstep := hstep_deg2 ((P.face ^ m) P.root)
              (mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)) hdeg_succ
            have hpow_succ : P.face ((P.face ^ m) P.root) = (P.face ^ (m + 1)) P.root := by
              rw [pow_succ', Equiv.Perm.mul_apply]
            rw [hpow_succ] at hstep
            exact (Equiv.Perm.SameCycle.trans ⟨1, hstep⟩ (ih (by omega) (by omega)))
      have hsc := hwalk P.outside.card (le_of_lt (by rw [← hj0_eq]; exact hidx3_lt r)) le_rfl
      rw [show (P.face ^ P.outside.card) P.root = P.root from _z13 P.face P.root] at hsc
      have hbd0 : PMap.bdyDart P sides r = P.root := by
        unfold PMap.bdyDart; split
        · rfl
        · rename_i k' hk'; omega
      rw [PMap.bdyFace, hbd0, mem_porbit]
      exact hsc
    · have hbd : PMap.bdyDart P sides r = (P.face ^ idx3 r) P.root := by
        unfold PMap.bdyDart; split
        · omega
        · rename_i k' hk'
          dsimp only [idx3]; rw [dif_neg (by omega)]
          congr 2; exact _z17 rfl (by omega) _ _
      rw [PMap.bdyFace, hbd]; exact _z11 _ _
  intro hEq
  set F := PMap.bdyFace P sides p
  set B := F.filter (fun e => P.flip e ∈ P.outside)
  set d₁ := (P.face ^ idx3 p) P.root
  set d₂ := (P.face ^ idx3 q) P.root
  set e₁ := P.flip d₁
  set e₂ := P.flip d₂
  have hd₁_out : d₁ ∈ P.outside := mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  have hd₂_out : d₂ ∈ P.outside := mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  have hd_ne : d₁ ≠ d₂ := by
    intro h
    rw [_z8, Nat.ModEq] at h
    change idx3 p % P.outside.card = idx3 q % P.outside.card at h
    rw [Nat.mod_eq_of_lt (hidx3_lt p), Nat.mod_eq_of_lt (hidx3_lt q)] at h
    exact hidx3_inj h.symm
  have he_ne : e₁ ≠ e₂ := fun h => hd_ne (P.flip.injective h)
  have he₁_B : e₁ ∈ B := Finset.mem_filter.mpr ⟨hidx3_mem p, by rw [(hP.1.1 d₁).1]; exact hd₁_out⟩
  have he₂_B : e₂ ∈ B := Finset.mem_filter.mpr ⟨hEq ▸ hidx3_mem q, by rw [(hP.1.1 d₂).1]; exact hd₂_out⟩
  have hdeg3_props : ∀ d ∈ P.outside, P.deg d = 3 → P.flip d ∈ F →
      P.face (P.flip d) ∈ F ∧ P.face (P.flip d) ∉ B ∧ P.face⁻¹ (P.flip d) ∈ B := by
    intro d hd hdeg3 hmemF
    have hfcF : P.face (P.flip d) ∈ F := by
      dsimp only [F, PMap.bdyFace] at hmemF ⊢
      rw [mem_porbit] at hmemF ⊢
      exact hmemF.trans ⟨1, rfl⟩
    have hnotB : P.face (P.flip d) ∉ B := by
      intro hB
      have hd'_out : P.flip (P.face (P.flip d)) ∈ P.outside := (Finset.mem_filter.mp hB).2
      set d' := P.flip (P.face (P.flip d))
      have hfd' : P.face d' = P.turn (P.turn d) := by
        change P.turn (P.flip (P.flip (P.face (P.flip d)))) = _
        rw [(hP.1.1 _).1]; change P.turn (P.turn (P.flip (P.flip d))) = _; rw [(hP.1.1 _).1]
      have hsc_f : P.face.SameCycle d (P.face d') :=
        (mem_porbit.mp hd).symm.trans ((mem_porbit.mp hd'_out).trans ⟨1, rfl⟩)
      have hsc_t : P.turn.SameCycle d (P.face d') :=
        ⟨(2 : ℕ), by rw [zpow_natCast, pow_two, Equiv.Perm.mul_apply, hfd']⟩
      have heq_d : d = P.face d' := hP.1.2.2.2.2.2.2.2.1 d (P.face d') hsc_f hsc_t
      have h2 : (P.turn ^ 2) d = d := by rw [pow_two, Equiv.Perm.mul_apply, ← hfd', ← heq_d]
      have hle : P.deg d ≤ 2 := by
        have hmod : 2 ≡ 0 [MOD P.deg d] := (_z8 P.turn d (m := 2) (n := 0)).mp (by simpa using h2)
        have hdvd : P.deg d ∣ 2 := Nat.modEq_zero_iff_dvd.mp hmod
        exact Nat.le_of_dvd (by omega) hdvd
      omega
    have hinvB : P.face⁻¹ (P.flip d) ∈ B := by
      have hdeg_next : P.deg (P.face d) = 2 := by
        rcases hP.1.2.2.2.2.2.2.2.2.1 (P.face d) with h3 | ⟨h2, _⟩
        · exact absurd ⟨hdeg3, h3⟩ (_z278 hP hd)
        · exact h2
      have hstep := hstep_deg2 d hd hdeg_next
      have hinv : P.face⁻¹ (P.flip d) = P.flip (P.face d) := by
        apply P.face.injective; rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hstep]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · dsimp only [F, PMap.bdyFace] at hmemF ⊢
        rw [mem_porbit] at hmemF ⊢
        exact hmemF.trans ⟨-1, by simp⟩
      · rw [hinv, (hP.1.1 _).1]
        rw [PMap.outside, mem_porbit] at hd ⊢; exact hd.trans ⟨1, rfl⟩
    exact ⟨hfcF, hnotB, hinvB⟩
  obtain ⟨hf1F, hf1nB, hi1B⟩ := hdeg3_props d₁ hd₁_out (hidx3_deg p) (Finset.mem_filter.mp he₁_B).1
  obtain ⟨hf2F, hf2nB, hi2B⟩ := hdeg3_props d₂ hd₂_out (hidx3_deg q) (Finset.mem_filter.mp he₂_B).1
  have hne1 : e₁ ≠ P.face⁻¹ e₁ := fun h => hf1nB (by
    have := congrArg P.face h; simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    rw [this]; exact he₁_B)
  have hne2 : e₂ ≠ P.face⁻¹ e₂ := fun h => hf2nB (by
    have := congrArg P.face h; simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    rw [this]; exact he₂_B)
  have hne3 : e₁ ≠ P.face⁻¹ e₂ := fun h => hf1nB (by
    have h1 := congrArg P.face h; simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
    rw [h1]; exact he₂_B)
  have hne4 : e₂ ≠ P.face⁻¹ e₁ := fun h => hf2nB (by
    have := congrArg P.face h; simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    rw [this]; exact he₁_B)
  have hne5 : P.face⁻¹ e₁ ≠ P.face⁻¹ e₂ := fun h => he_ne (P.face⁻¹.injective h)
  have hne6 : P.face e₁ ≠ P.face e₂ := fun h => he_ne (P.face.injective h)
  have hsubB : ({e₁, e₂, P.face⁻¹ e₁, P.face⁻¹ e₂} : Finset α) ⊆ B := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hsubC : ({P.face e₁, P.face e₂} : Finset α) ⊆ F \ B := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hf1F, hf1nB⟩
    · exact Finset.mem_sdiff.mpr ⟨hf2F, hf2nB⟩
  have hcardB : 4 ≤ B.card := by
    have h4 : ({e₁, e₂, P.face⁻¹ e₁, P.face⁻¹ e₂} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨he_ne, hne1, hne3⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne4, hne2⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]; exact hne5),
        Finset.card_singleton]
    exact h4 ▸ Finset.card_le_card hsubB
  have hcardC : 2 ≤ (F \ B).card := by
    have h2 : ({P.face e₁, P.face e₂} : Finset α).card = 2 := by simp [hne6]
    exact h2 ▸ Finset.card_le_card hsubC
  have hsum : (F \ B).card + B.card = F.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ F)
  omega
private lemma _z151 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (p q : Fin sides.sum) :
    PMap.bdyDart (subPMap P hP.1.1 (PMap.bdyDart P sides p)) (_z14 sides p.val)
      (q.cast (_z28 sides p.val p.isLt).symm) =
    Sum.inl (PMap.bdyDart P sides q) := by
  set d₀ := PMap.bdyDart P sides p
  set Q := subPMap P hP.1.1 d₀
  have hsep : ¬ P.face.SameCycle d₀ (P.flip d₀) := PMap._z72 hP.1 d₀
  have hL : P.outside.card = (_z0 sides).length := _z49 hP
  set idx := if h0 : p.val = 0 then 0 else
    (PMap._z3 sides)[p.val - 1]'(by rw [PMap._z2]; omega)
  have hidx_lt : idx < P.outside.card := by
    rw [hL]; dsimp only [idx]; split_ifs
    · rw [PMap._z10]; have := p.isLt; omega
    · exact _z35 _ _
  have hd₀_eq : (P.face ^ idx) P.root = d₀ := by
    by_cases hp0 : p.val = 0
    · dsimp only [d₀, idx]; rw [dif_pos hp0]; unfold PMap.bdyDart; split
      · rfl
      · rename_i k hk; omega
    · dsimp only [d₀, idx]; rw [dif_neg hp0]; unfold PMap.bdyDart; split
      · rename_i h0; omega
      · rename_i k hk; congr 2; exact _z17 rfl (by omega) _ _
  obtain ⟨h1, _, h3⟩ := _z182 P hP.1.1 d₀ hsep idx hidx_lt hd₀_eq
  unfold PMap.bdyDart
  split
  · rename_i hq0; simp only [Fin.coe_cast] at hq0
    split
    · rfl
    · omega
  · rename_i k hqk; simp only [Fin.coe_cast] at hqk
    split
    · omega
    · rename_i k' hqk'
      have hkk : k = k' := by omega
      subst hkk
      have htp := _z122 sides p.val p.isLt k (by have := q.isLt; omega)
      rw [htp]
      by_cases hkp : k < p.val
      · rw [if_pos hkp]
        have hle_idx : (PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) ≤ idx := by
          dsimp only [idx]; rw [dif_neg (by omega)]
          rcases eq_or_lt_of_le (show k ≤ p.val - 1 by omega) with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (List.pairwise_iff_getElem.mp (PMap._z39 sides) k (p.val - 1)
              (by rw [PMap._z2]; omega) (by rw [PMap._z2]; omega) hlt)
        exact h1 _ hle_idx
      · rw [if_neg hkp]
        have hgt_idx : idx < (PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) := by
          dsimp only [idx]; split_ifs with hp0
          · have h0 : 0 ∉ PMap._z3 sides := by
              rw [mem_threePositions_iff]; rintro ⟨hlt, h3'⟩
              have := _z148 sides (by omega); omega
            by_contra hle0
            have hz : (PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) = 0 := by omega
            exact h0 (hz ▸ List.getElem_mem _)
          · exact List.pairwise_iff_getElem.mp (PMap._z39 sides) (p.val - 1) k
              (by rw [PMap._z2]; omega) (by rw [PMap._z2]; omega) (by omega)
        have hlt_L : (PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) < P.outside.card := by
          rw [hL]; exact _z35 _ _
        have := h3 ((PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) + 1) (by omega) (by omega)
        simpa using this
private lemma _z111 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (p : Fin sides.sum) :
    (PMap.bdyFace (subPMap P hP.1.1 (PMap.bdyDart P sides p)) (_z14 sides p.val)
      (p.cast (_z28 sides p.val p.isLt).symm)).card =
    (PMap.bdyFace P sides p).card + 1 := by
  set d₀ := PMap.bdyDart P sides p
  set Q := subPMap P hP.1.1 d₀
  have hsep : ¬ P.face.SameCycle d₀ (P.flip d₀) := PMap._z72 hP.1 d₀
  rw [PMap.bdyFace, _z151 hP p p]
  have hfl : Q.flip (Sum.inl d₀) = Sum.inr false := by simp [Q, subPMap, subFlip, _z15]
  rw [hfl]
  have hsc : porbit Q.face (Sum.inr false) = porbit Q.face (Sum.inl (P.flip d₀)) :=
    _z6 (Equiv.Perm.SameCycle.symm ⟨1, _z53 P hP.1.1 d₀⟩)
  rw [hsc, _z57 P hP.1.1 d₀ hsep (P.flip d₀),
    if_neg (fun h => hsep h.symm), if_pos Equiv.Perm.SameCycle.rfl,
    Finset.card_insert_of_notMem, Finset.card_map]
  · rfl
  · intro h; rcases Finset.mem_map.mp h with ⟨_, _, h2⟩; cases h2
private lemma _z228 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (p q : Fin sides.sum) (hqp : q ≠ p) (h5 : (PMap.bdyFace P sides p).card = 5) :
    (PMap.bdyFace (subPMap P hP.1.1 (PMap.bdyDart P sides p)) (_z14 sides p.val)
      (q.cast (_z28 sides p.val p.isLt).symm)).card =
    (PMap.bdyFace P sides q).card := by
  set d₀ := PMap.bdyDart P sides p
  set dq := PMap.bdyDart P sides q
  set Q := subPMap P hP.1.1 d₀
  have hsep : ¬ P.face.SameCycle d₀ (P.flip d₀) := PMap._z72 hP.1 d₀
  have hne_face : PMap.bdyFace P sides q ≠ PMap.bdyFace P sides p := _z262 hP p q hqp h5
  have hnot_sc_e0 : ¬ P.face.SameCycle (P.flip dq) (P.flip d₀) := fun h =>
    hne_face (_z6 h)
  have hne_d0 : dq ≠ d₀ := fun h => hnot_sc_e0 (by rw [h])
  have hne_e0 : dq ≠ P.flip d₀ := fun h =>
    PMap._z45 hP.1 (PMap._z63 P sides p) (h ▸ PMap._z63 P sides q)
  have hnot_sc_d0 : ¬ P.face.SameCycle (P.flip dq) d₀ := fun h =>
    PMap._z45 hP.1 (PMap._z63 P sides q)
      (mem_porbit.mpr ((mem_porbit.mp (PMap._z63 P sides p)).trans h.symm))
  rw [PMap.bdyFace, _z151 hP p q]
  have hfl : Q.flip (Sum.inl dq) = Sum.inl (P.flip dq) := by
    simp [Q, subPMap, subFlip, _z15, hne_d0, hne_e0]
  rw [hfl, _z57 P hP.1.1 d₀ hsep (P.flip dq),
    if_neg hnot_sc_d0, if_neg hnot_sc_e0, Finset.card_map]
  rfl
private lemma _z181 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (p : Fin sides.sum) (h5 : (PMap.bdyFace P sides p).card = 5) :
    (subPMap P hP.1.1 (PMap.bdyDart P sides p)).IsKPatch (_z14 sides p.val) := by
  set d₀ := PMap.bdyDart P sides p
  have hsep : ¬ P.face.SameCycle d₀ (P.flip d₀) := PMap._z72 hP.1 d₀
  have hL : P.outside.card = (_z0 sides).length := _z49 hP
  set idx := if h0 : p.val = 0 then 0 else
    (PMap._z3 sides)[p.val - 1]'(by rw [PMap._z2]; omega)
  have hidx_lt : idx < P.outside.card := by
    rw [hL]; dsimp only [idx]; split_ifs
    · rw [PMap._z10]; have := p.isLt; omega
    · exact _z35 _ _
  have hd₀_eq : (P.face ^ idx) P.root = d₀ := by
    by_cases hp0 : p.val = 0
    · dsimp only [d₀, idx]; rw [dif_pos hp0]; unfold PMap.bdyDart; split
      · rfl
      · rename_i k hk; omega
    · dsimp only [d₀, idx]; rw [dif_neg hp0]; unfold PMap.bdyDart; split
      · rename_i h0; omega
      · rename_i k hk; congr 2; exact _z17 rfl (by omega) _ _
  refine ⟨_z138 P hP.1 d₀ (PMap._z63 P sides p) h5, ?_⟩
  rw [_z241 P hP.1.1 d₀ hsep idx hidx_lt hd₀_eq, hP.2]
  exact (_z147 sides p.val p.isLt).symm
private lemma _z218 {β : Type} [Fintype β] [DecidableEq β]
    {P : PMap α} {Q : PMap β} (hP1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (hQ1 : ∀ d, Q.flip (Q.flip d) = d ∧ Q.flip d ≠ d) (d₀ : α)
    (e : α ≃ β) (hf : ∀ d, e (P.flip d) = Q.flip (e d)) (ht : ∀ d, e (P.turn d) = Q.turn (e d))
    (hr : e P.root = Q.root) :
    (subPMap P hP1 d₀).Iso (subPMap Q hQ1 (e d₀)) := by
  refine ⟨Equiv.sumCongr e (Equiv.refl Bool), ?_, ?_, by simp [subPMap, hr]⟩
  · intro x; cases x with
    | inr b => cases b <;> simp [subPMap, subFlip, _z15, hf]
    | inl d =>
      by_cases h1 : d = d₀
      · subst h1; simp [subPMap, subFlip, _z15]
      · by_cases h2 : d = P.flip d₀
        · subst h2; simp [subPMap, subFlip, _z15, h1, hf, (hQ1 (e d₀)).2]
        · have he1 : e d ≠ e d₀ := fun h => h1 (e.injective h)
          have he2 : e d ≠ Q.flip (e d₀) := fun h => h2 (e.injective (h.trans (hf d₀).symm))
          simp [subPMap, subFlip, _z15, h1, h2, he1, he2, hf]
  · intro x; cases x with
    | inr b => cases b <;> simp [subPMap, subTurn]
    | inl d => simp [subPMap, subTurn, ht]
private abbrev ConDart (Q : PMap α) (w₀ : α) : Type :=
  { d : α // d ≠ w₀ ∧ d ≠ Q.turn w₀ }
private lemma _z135 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hdeg : Q.deg w₀ = 2) :
    Q.turn (Q.turn w₀) = w₀ ∧
    Q.turn w₀ ≠ w₀ ∧
    Q.flip (Q.turn w₀) ≠ w₀ ∧
    Q.flip (Q.turn w₀) ≠ Q.turn w₀ ∧
    Q.flip w₀ ≠ w₀ ∧
    Q.flip w₀ ≠ Q.turn w₀ ∧
    Q.flip (Q.turn w₀) ≠ Q.flip w₀ ∧
    Q.root ≠ Q.turn w₀ ∧
    Q.face (Q.flip (Q.turn w₀)) = w₀ ∧
    Q.face (Q.flip w₀) = Q.turn w₀ ∧
    ¬ Q.turn.SameCycle (Q.flip (Q.turn w₀)) (Q.flip w₀) := by
  have hinv : Q.turn (Q.turn w₀) = w₀ := by
    have h2 := _z13 Q.turn w₀
    change (Q.turn ^ Q.deg w₀) w₀ = w₀ at h2
    rw [hdeg, pow_two, Equiv.Perm.mul_apply] at h2; exact h2
  have hw1_ne : Q.turn w₀ ≠ w₀ := PMap._z75 hQ w₀
  have hu0_ne0 : Q.flip (Q.turn w₀) ≠ w₀ := fun h => by
    have hfw : Q.flip w₀ = Q.turn w₀ := (congrArg Q.flip h).symm.trans (hQ.1 (Q.turn w₀)).1
    exact hQ.2.1 w₀ (by rw [hfw]; exact ⟨1, by simp⟩)
  have hu0_ne1 : Q.flip (Q.turn w₀) ≠ Q.turn w₀ := (hQ.1 (Q.turn w₀)).2
  have hv0_ne0 : Q.flip w₀ ≠ w₀ := (hQ.1 w₀).2
  have hv0_ne1 : Q.flip w₀ ≠ Q.turn w₀ := fun h =>
    hQ.2.1 w₀ (by rw [h]; exact ⟨1, by simp⟩)
  have hu0_ne_v0 : Q.flip (Q.turn w₀) ≠ Q.flip w₀ := fun h => hw1_ne (Q.flip.injective h)
  have hroot_ne1 : Q.root ≠ Q.turn w₀ := fun h => by
    have hsc_f : Q.face.SameCycle w₀ (Q.turn w₀) :=
      (mem_porbit.mp hw₀_out).symm.trans (h ▸ Equiv.Perm.SameCycle.rfl)
    have hsc_t : Q.turn.SameCycle w₀ (Q.turn w₀) := ⟨1, by simp⟩
    exact hw1_ne (hQ.2.2.2.2.2.2.2.1 w₀ (Q.turn w₀) hsc_f hsc_t).symm
  have hfu0 : Q.face (Q.flip (Q.turn w₀)) = w₀ := by
    change Q.turn (Q.flip (Q.flip (Q.turn w₀))) = w₀; rw [(hQ.1 _).1, hinv]
  have hfv0 : Q.face (Q.flip w₀) = Q.turn w₀ := by
    change Q.turn (Q.flip (Q.flip w₀)) = Q.turn w₀; rw [(hQ.1 _).1]
  have hnot_sc : ¬ Q.turn.SameCycle (Q.flip (Q.turn w₀)) (Q.flip w₀) := fun h =>
    hw1_ne (hQ.2.2.1 (Q.turn w₀) w₀ ⟨1, by simp [hinv]⟩ h)
  exact ⟨hinv, hw1_ne, hu0_ne0, hu0_ne1, hv0_ne0, hv0_ne1, hu0_ne_v0, hroot_ne1, hfu0, hfv0, hnot_sc⟩
private def _z34 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hdeg : Q.deg w₀ = 2) (x : ConDart Q w₀) : ConDart Q w₀ :=
  let hc := _z135 Q hQ w₀ hw₀_out hdeg
  if h1 : x.val = Q.flip (Q.turn w₀) then ⟨Q.flip w₀, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  else if h2 : x.val = Q.flip w₀ then ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩
  else ⟨Q.flip x.val,
    fun h => h2 ((hQ.1 x.val).1.symm.trans (congrArg Q.flip h)),
    fun h => h1 ((hQ.1 x.val).1.symm.trans (congrArg Q.flip h))⟩
private lemma _z236 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hdeg : Q.deg w₀ = 2) :
    ∀ x : ConDart Q w₀,
      _z34 Q hQ w₀ hw₀_out hdeg (_z34 Q hQ w₀ hw₀_out hdeg x) = x ∧
      _z34 Q hQ w₀ hw₀_out hdeg x ≠ x := by
  have hc := _z135 Q hQ w₀ hw₀_out hdeg
  have hu_ne_v : Q.flip (Q.turn w₀) ≠ Q.flip w₀ := hc.2.2.2.2.2.2.1
  intro x
  by_cases h1 : x.val = Q.flip (Q.turn w₀)
  · have hv : _z34 Q hQ w₀ hw₀_out hdeg x = ⟨Q.flip w₀, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩ := by
      simp [_z34, h1]
    rw [hv]
    refine ⟨Subtype.ext (by simp [_z34, hu_ne_v.symm, h1]),
      fun h => hu_ne_v (h1 ▸ (congrArg Subtype.val h).symm)⟩
  · by_cases h2 : x.val = Q.flip w₀
    · have hu : _z34 Q hQ w₀ hw₀_out hdeg x = ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩ := by
        simp [_z34, h1, h2]
      rw [hu]
      refine ⟨Subtype.ext (by simp [_z34, h2]),
        fun h => hu_ne_v ((congrArg Subtype.val h).trans h2)⟩
    · have hf : _z34 Q hQ w₀ hw₀_out hdeg x = ⟨Q.flip x.val,
          fun h => h2 ((hQ.1 x.val).1.symm.trans (congrArg Q.flip h)),
          fun h => h1 ((hQ.1 x.val).1.symm.trans (congrArg Q.flip h))⟩ := by
        simp [_z34, h1, h2]
      have hf1 : Q.flip x.val ≠ Q.flip (Q.turn w₀) := fun h => x.2.2 (Q.flip.injective h)
      have hf2 : Q.flip x.val ≠ Q.flip w₀ := fun h => x.2.1 (Q.flip.injective h)
      rw [hf]
      refine ⟨Subtype.ext (by simp [_z34, hf1, hf2, (hQ.1 x.val).1]),
        fun h => (hQ.1 x.val).2 (congrArg Subtype.val h)⟩
private def conFlip (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hdeg : Q.deg w₀ = 2) : Equiv.Perm (ConDart Q w₀) :=
  { toFun := _z34 Q hQ w₀ hw₀_out hdeg
    invFun := _z34 Q hQ w₀ hw₀_out hdeg
    left_inv := fun x => (_z236 Q hQ w₀ hw₀_out hdeg x).1
    right_inv := fun x => (_z236 Q hQ w₀ hw₀_out hdeg x).1 }
private def conTurn (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hdeg : Q.deg w₀ = 2) : Equiv.Perm (ConDart Q w₀) :=
  let hinv := (_z135 Q hQ w₀ hw₀_out hdeg).1
  { toFun := fun x => ⟨Q.turn x.val,
      fun h => x.2.2 (Q.turn.injective (h.trans hinv.symm)),
      fun h => x.2.1 (Q.turn.injective h)⟩
    invFun := fun x => ⟨Q.turn⁻¹ x.val,
      fun h => x.2.2 (by
        have h1 : Q.turn (Q.turn⁻¹ x.val) = x.val := by rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
        rw [h] at h1; exact h1.symm),
      fun h => x.2.1 (by
        have h1 : Q.turn (Q.turn⁻¹ x.val) = x.val := by rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
        rw [h, hinv] at h1; exact h1.symm)⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp) }
private def conPMap (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2) :
    PMap (ConDart Q w₀) :=
  { flip := conFlip Q hQ w₀ hw₀_out hdeg
    turn := conTurn Q hQ w₀ hw₀_out hdeg
    root := ⟨Q.root, hw₀_ne.symm, (_z135 Q hQ w₀ hw₀_out hdeg).2.2.2.2.2.2.2.1⟩ }
private lemma _z192 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2) :
    ∀ x, (conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).flip
        ((conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).flip x) = x ∧
      (conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).flip x ≠ x :=
  _z236 Q hQ w₀ hw₀_out hdeg
private lemma _z90 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2)
    (x y : ConDart Q w₀) :
    (conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).turn.SameCycle x y ↔ Q.turn.SameCycle x.val y.val := by
  have hzpow : ∀ (k : ℤ) (z : ConDart Q w₀),
      (((conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).turn ^ k) z).val = (Q.turn ^ k) z.val := by
    intro k z
    induction k using Int.induction_on generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ih ((conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).turn z)
    | pred n ih =>
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ih ((conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).turn⁻¹ z)
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, (hzpow k x).symm⟩
  · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext ((hzpow k x).trans hk)⟩
private lemma _z195 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2) :
    let hc := _z135 Q hQ w₀ hw₀_out hdeg
    let P := conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg
    (subPMap P (_z192 Q hQ w₀ hw₀_out hw₀_ne hdeg) ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩).Iso Q := by
  intro hc P
  set u₀ : ConDart Q w₀ := ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩
  set v₀ : ConDart Q w₀ := ⟨Q.flip w₀, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  have hflip_u0 : P.flip u₀ = v₀ := Subtype.ext (by simp [P, conPMap, conFlip, _z34, u₀, v₀])
  let e : ConDart Q w₀ ⊕ Bool ≃ α :=
    { toFun := fun x => match x with
        | Sum.inl d => d.val
        | Sum.inr false => Q.turn w₀
        | Sum.inr true => w₀
      invFun := fun d =>
        if h0 : d = w₀ then Sum.inr true
        else if h1 : d = Q.turn w₀ then Sum.inr false
        else Sum.inl ⟨d, h0, h1⟩
      left_inv := fun x => by
        cases x with
        | inl d => simp [d.2.1, d.2.2]
        | inr b => cases b <;> simp [hc.2.1]
      right_inv := fun d => by
        by_cases h0 : d = w₀
        · dsimp only; rw [dif_pos h0]; exact h0.symm
        · by_cases h1 : d = Q.turn w₀
          · dsimp only; rw [dif_neg h0, dif_pos h1]; exact h1.symm
          · dsimp only; rw [dif_neg h0, dif_neg h1] }
  refine ⟨e, ?_, ?_, rfl⟩
  · intro x; cases x with
    | inr b =>
      cases b with
      | false => change u₀.val = Q.flip (Q.turn w₀); rfl
      | true => change (P.flip u₀).val = Q.flip w₀; rw [hflip_u0]
    | inl d =>
      by_cases h1 : d = u₀
      · subst h1
        change e (_z15 P u₀ (Sum.inl u₀)) = Q.flip u₀.val
        rw [_z15, if_pos rfl]
        change Q.turn w₀ = Q.flip (Q.flip (Q.turn w₀)); exact (hQ.1 _).1.symm
      · by_cases h2 : d = P.flip u₀
        · subst h2
          change e (_z15 P u₀ (Sum.inl (P.flip u₀))) = Q.flip (P.flip u₀).val
          rw [_z15, if_neg h1, if_pos rfl, hflip_u0]
          change w₀ = Q.flip (Q.flip w₀); exact (hQ.1 w₀).1.symm
        · have hd1 : d.val ≠ Q.flip (Q.turn w₀) := fun h => h1 (Subtype.ext h)
          have hd2 : d.val ≠ Q.flip w₀ := fun h => h2 (by rw [hflip_u0]; exact Subtype.ext h)
          change e (_z15 P u₀ (Sum.inl d)) = Q.flip d.val
          rw [_z15, if_neg h1, if_neg h2]
          change (_z34 Q hQ w₀ hw₀_out hdeg d).val = Q.flip d.val
          simp [_z34, hd1, hd2]
  · intro x; cases x with
    | inr b =>
      cases b with
      | false => change w₀ = Q.turn (Q.turn w₀); exact hc.1.symm
      | true => rfl
    | inl d => rfl
private lemma _z254 (b2 : StageB2Ops) (Q : PMap α) (hQ : Q.IsBasePatch)
    (hL4 : 4 ≤ Q.outside.card) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2)
    (h6 : (porbit Q.face (Q.flip w₀)).card = 6) :
    let hc := _z135 Q hQ w₀ hw₀_out hdeg
    let P := conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg
    P.IsBasePatch ∧ (porbit P.face (P.flip ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩)).card = 5 := by
  intro hc P
  set d₀ : ConDart Q w₀ := ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩
  set e₀ : ConDart Q w₀ := P.flip d₀
  have he₀_val : e₀.val = Q.flip w₀ := by simp [e₀, P, conPMap, conFlip, _z34, d₀]
  have hA1 := _z192 Q hQ w₀ hw₀_out hw₀_ne hdeg
  set S := subPMap P hA1 d₀
  have hiso : S.Iso Q := _z195 Q hQ w₀ hw₀_out hw₀_ne hdeg
  have hS : S.IsBasePatch := PMap._z132 (PMap.iso_symm hiso) hQ
  have hsep : ¬ P.face.SameCycle d₀ e₀ := by
    intro h
    have hscS : S.face.SameCycle (Sum.inl d₀) (Sum.inl e₀) := (_z27 P hA1 d₀ d₀ e₀).mpr h
    rcases hiso with ⟨e, hf, ht, hr⟩
    have hfc := PMap._z71 hf ht
    have hscQ : Q.face.SameCycle (e (Sum.inl d₀)) (e (Sum.inl e₀)) := (_z23 e _ _ hfc _ _).mp hscS
    have h1 : S.face.SameCycle (Sum.inl d₀) (Sum.inr true) := ⟨1, _z48 P hA1 d₀⟩
    have h2 : S.face.SameCycle (Sum.inl e₀) (Sum.inr false) := ⟨1, _z53 P hA1 d₀⟩
    have hfl : S.flip (Sum.inr true) = Sum.inl e₀ := by simp [S, subPMap, subFlip, _z15, e₀]
    exact PMap._z72 hS (Sum.inr true) (h1.symm.trans hscS |> fun h' => hfl ▸ h')
  have hd₀_out : d₀ ∈ P.outside := by
    have hstepQ : ∀ x : ConDart Q w₀, x ≠ d₀ → x ≠ e₀ →
        (P.face x).val = Q.face x.val := by
      intro x hx1 hx2
      have h1 : x.val ≠ Q.flip (Q.turn w₀) := fun h => hx1 (Subtype.ext h)
      have h2 : x.val ≠ Q.flip w₀ := fun h => hx2 (Subtype.ext (h.trans he₀_val.symm))
      change Q.turn (_z34 Q hQ w₀ hw₀_out hdeg x).val = Q.turn (Q.flip x.val)
      simp [_z34, h1, h2]
    have hstep_d0 : (P.face d₀).val = Q.face w₀ := by
      change Q.turn e₀.val = Q.turn (Q.flip w₀); rw [he₀_val]
    have hQ_to_P : ∀ (m : ℕ), ∃ (z : ConDart Q w₀), P.face.SameCycle P.root z ∧
        ((Q.face ^ m) Q.root = z.val ∨ ((Q.face ^ m) Q.root = w₀ ∧ z = d₀)) := by
      intro m; induction m with
      | zero => exact ⟨P.root, Equiv.Perm.SameCycle.rfl, Or.inl rfl⟩
      | succ m ih =>
        rcases ih with ⟨z, hscz, hz | ⟨hwm, rfl⟩⟩
        · rw [pow_succ', Equiv.Perm.mul_apply, hz]
          by_cases hzd : z = d₀
          · subst hzd; exact ⟨d₀, hscz, Or.inr ⟨hc.2.2.2.2.2.2.2.2.1, rfl⟩⟩
          · by_cases hze : z = e₀
            · exfalso
              have hzm : (Q.face ^ m) Q.root = Q.flip w₀ := hz.trans (hze ▸ he₀_val)
              exact PMap._z45 hQ hw₀_out
                (hzm ▸ mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))
            · exact ⟨P.face z, hscz.trans ⟨1, rfl⟩, Or.inl (hstepQ z hzd hze).symm⟩
        · rw [pow_succ', Equiv.Perm.mul_apply, hwm]
          exact ⟨P.face d₀, hscz.trans ⟨1, rfl⟩, Or.inl hstep_d0.symm⟩
    obtain ⟨m, _, hm⟩ := (_z42 Q.face Q.root).exists_pow_eq (_z11 Q.face Q.root) hw₀_out
    rcases hQ_to_P m with ⟨z, hscz, hz | ⟨_, rfl⟩⟩
    · exfalso; exact z.2.1 (hz.symm.trans hm)
    · exact mem_porbit.mpr hscz
  have hcard_e0 : (porbit P.face e₀).card = 5 := by
    have hstepQ : ∀ x : ConDart Q w₀, x ≠ d₀ → x ≠ e₀ → (P.face x).val = Q.face x.val := by
      intro x hx1 hx2
      have h1 : x.val ≠ Q.flip (Q.turn w₀) := fun h => hx1 (Subtype.ext h)
      have h2 : x.val ≠ Q.flip w₀ := fun h => hx2 (Subtype.ext (h.trans he₀_val.symm))
      change Q.turn (_z34 Q hQ w₀ hw₀_out hdeg x).val = Q.turn (Q.flip x.val)
      simp [_z34, h1, h2]
    have hstep_e0 : (P.face e₀).val = Q.face (Q.turn w₀) := by
      change Q.turn (P.flip e₀).val = Q.turn (Q.flip (Q.turn w₀))
      rw [show P.flip e₀ = d₀ from (hA1 d₀).1]
    have hmem_map : porbit Q.face (Q.flip w₀) =
        insert (Q.turn w₀) ((porbit P.face e₀).map ⟨Subtype.val, Subtype.val_injective⟩) := by
      have hfwd : ∀ n : ℕ, ((P.face ^ n) e₀).val ∈ porbit Q.face (Q.flip w₀) := by
        intro n; induction n with
        | zero => simp only [pow_zero, Equiv.Perm.one_apply, he₀_val]; exact _z11 _ _
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          set z := (P.face ^ n) e₀
          by_cases hzd : z = d₀
          · exfalso
            have hsc1 : P.face.SameCycle e₀ d₀ := hzd ▸ (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
            exact hsep hsc1.symm
          · by_cases hze : z = e₀
            · rw [hze, hstep_e0]
              rw [mem_porbit]
              have : Q.face (Q.flip w₀) = Q.turn w₀ := hc.2.2.2.2.2.2.2.2.2.1
              exact ⟨(2 : ℕ), by rw [zpow_natCast, pow_two, Equiv.Perm.mul_apply, this]⟩
            · rw [hstepQ z hzd hze]
              rw [mem_porbit] at ih ⊢; exact ih.trans ⟨1, rfl⟩
      have hbwd : ∀ n : ℕ, (Q.face ^ n) (Q.flip w₀) = Q.turn w₀ ∨
          ∃ z ∈ porbit P.face e₀, (Q.face ^ n) (Q.flip w₀) = z.val := by
        intro n; induction n with
        | zero => exact Or.inr ⟨e₀, _z11 _ _, he₀_val.symm⟩
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h1 | ⟨z, hz, h2⟩
          · rw [h1]; exact Or.inr ⟨P.face e₀, mem_porbit.mpr ⟨1, rfl⟩, hstep_e0.symm⟩
          · rw [h2]
            by_cases hze : z = e₀
            · rw [hze, he₀_val]; exact Or.inl hc.2.2.2.2.2.2.2.2.2.1
            · by_cases hzd : z = d₀
              · subst hzd; exact absurd (mem_porbit.mp hz).symm hsep
              · exact Or.inr ⟨P.face z, mem_porbit.mpr ((mem_porbit.mp hz).trans ⟨1, rfl⟩), (hstepQ z hzd hze).symm⟩
      ext y
      simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hy
        obtain ⟨n, _, rfl⟩ := (_z42 Q.face (Q.flip w₀)).exists_pow_eq (_z11 _ _) hy
        exact hbwd n |> fun h => h.imp id (fun ⟨z, hz, hzy⟩ => ⟨z, hz, hzy.symm⟩)
      · rintro (rfl | ⟨z, hz, rfl⟩)
        · exact mem_porbit.mpr ⟨1, hc.2.2.2.2.2.2.2.2.2.1⟩
        · obtain ⟨n, _, rfl⟩ := (_z42 P.face e₀).exists_pow_eq (_z11 _ _) hz
          exact hfwd n
    have hnot : Q.turn w₀ ∉ (porbit P.face e₀).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro h; rcases Finset.mem_map.mp h with ⟨z, _, hz⟩; exact z.2.2 hz
    rw [hmem_map, Finset.card_insert_of_notMem hnot, Finset.card_map] at h6
    omega
  have hA2 : ∀ x, ¬ P.turn.SameCycle x (P.flip x) := by
    intro x
    rw [_z90]
    by_cases h1 : x = d₀
    · subst h1; rw [he₀_val]; exact hc.2.2.2.2.2.2.2.2.2.2
    · by_cases h2 : x = e₀
      · subst h2; rw [show P.flip e₀ = d₀ from (hA1 d₀).1, he₀_val]
        exact fun h => hc.2.2.2.2.2.2.2.2.2.2 h.symm
      · have hfl : (P.flip x).val = Q.flip x.val := by
          have hx1 : x.val ≠ Q.flip (Q.turn w₀) := fun h => h1 (Subtype.ext h)
          have hx2 : x.val ≠ Q.flip w₀ := fun h => h2 (Subtype.ext (h.trans he₀_val.symm))
          simp [P, conPMap, conFlip, _z34, hx1, hx2]
        rw [hfl]; exact hQ.2.1 x.val
  have hA3 : ∀ x y, P.turn.SameCycle x y → P.turn.SameCycle (P.flip x) (P.flip y) → x = y := by
    have hno_adj := b2.deg2_neighbors_not_adj Q hQ hL4 w₀ hw₀_out hdeg
    have hfl_other : ∀ z : ConDart Q w₀, z ≠ d₀ → z ≠ e₀ → (P.flip z).val = Q.flip z.val := by
      intro z hz1 hz2
      have h1 : z.val ≠ Q.flip (Q.turn w₀) := fun h => hz1 (Subtype.ext h)
      have h2 : z.val ≠ Q.flip w₀ := fun h => hz2 (Subtype.ext (h.trans he₀_val.symm))
      simp [P, conPMap, conFlip, _z34, h1, h2]
    intro x y hxy hfxy
    rw [_z90] at hxy hfxy
    by_cases hx1 : x = d₀
    · subst hx1
      by_cases hy1 : y = d₀
      · exact hy1.symm
      · by_cases hy2 : y = e₀
        · subst hy2; exact absurd ((_z90 Q hQ w₀ hw₀_out hw₀_ne hdeg d₀ e₀).mpr hxy) (hA2 d₀)
        · exfalso; rw [hfl_other y hy1 hy2, he₀_val] at hfxy
          exact hno_adj ⟨Q.flip y.val, hfxy.symm, by rw [(hQ.1 y.val).1]; exact hxy.symm⟩
    · by_cases hx2 : x = e₀
      · subst hx2
        by_cases hy2 : y = e₀
        · exact hy2.symm
        · by_cases hy1 : y = d₀
          · subst hy1; exact absurd ((_z90 Q hQ w₀ hw₀_out hw₀_ne hdeg d₀ e₀).mpr hxy.symm) (hA2 d₀)
          · exfalso; rw [show P.flip e₀ = d₀ from (hA1 d₀).1, hfl_other y hy1 hy2] at hfxy
            rw [he₀_val] at hxy
            exact hno_adj ⟨y.val, hxy.symm, hfxy.symm⟩
      · by_cases hy1 : y = d₀
        · subst hy1; exfalso; rw [hfl_other x hx1 hx2, he₀_val] at hfxy
          exact hno_adj ⟨Q.flip x.val, hfxy, by rw [(hQ.1 x.val).1]; exact hxy⟩
        · by_cases hy2 : y = e₀
          · subst hy2; exfalso; rw [hfl_other x hx1 hx2, show P.flip e₀ = d₀ from (hA1 d₀).1] at hfxy
            rw [he₀_val] at hxy
            exact hno_adj ⟨x.val, hxy, hfxy⟩
          · rw [hfl_other x hx1 hx2, hfl_other y hy1 hy2] at hfxy
            exact Subtype.ext (hQ.2.2.1 x.val y.val hxy hfxy)
  have hS_adj_inl : ∀ a b : ConDart Q w₀, S.adj (Sum.inl a) (Sum.inl b) → P.adj a b := by
    intro a b hadj
    rcases hadj with hturn | hfl
    · exact Or.inl ((_z5 P a b).mp hturn)
    · by_cases ha1 : a = d₀
      · subst ha1; simp [S, subPMap, subFlip, _z15] at hfl
      · by_cases ha2 : a = e₀
        · subst ha2; simp [S, subPMap, subFlip, _z15, ha1, e₀] at hfl
        · simp [S, subPMap, subFlip, _z15, ha1, ha2, e₀] at hfl
          exact Or.inr hfl
  have hA4 : ∀ x y : ConDart Q w₀, Relation.ReflTransGen P.adj x y := by
    intro x y
    have hwalk := hS.2.2.2.2.2.1 (Sum.inr true) (Sum.inl x) (Sum.inl y)
      (fun h => _z7 P x true h.symm)
      (fun h => _z7 P y true h.symm)
    have hgen : ∀ a b : ConDart Q w₀ ⊕ Bool, Relation.ReflTransGen (S.avoid (Sum.inr true)) a b →
        ∀ a' b', a = Sum.inl a' → b = Sum.inl b' → Relation.ReflTransGen P.adj a' b' := by
      intro a b hw
      induction hw with
      | refl => intro a' b' h1 h2; rw [Sum.inl.inj (h1.symm.trans h2)]
      | tail hw' hstep ih =>
        intro a' b' h1 h2
        rename_i u v
        cases u with
        | inr bb => exact absurd (_z25 P true bb) hstep.1
        | inl u' =>
          subst h2
          exact (ih a' u' h1 rfl).tail (hS_adj_inl u' b' hstep.2.2)
    exact hgen _ _ hwalk x y rfl rfl
  have hA5 : 3 ≤ (porbits P.turn).card := by
    have hcard_S : (porbits S.turn).card = (porbits Q.turn).card := by
      rcases hiso with ⟨e, _, ht, _⟩
      exact _z94 e S.turn Q.turn ht
    have hcard_P : (porbits S.turn).card = (porbits P.turn).card + 1 := _z97 P
    have hle : Q.outside.card ≤ (porbits Q.turn).card := by
      classical
      have hinj : Set.InjOn (porbit Q.turn) (Q.outside : Set α) := by
        intro a ha b hb hab
        have hsc_t : Q.turn.SameCycle a b := mem_porbit.mp (hab ▸ _z11 Q.turn b)
        have hsc_f : Q.face.SameCycle a b := (mem_porbit.mp ha).symm.trans (mem_porbit.mp hb)
        exact hQ.2.2.2.2.2.2.2.1 a b hsc_f hsc_t
      have hsub : Q.outside.image (porbit Q.turn) ⊆ porbits Q.turn := by
        intro O hO; rcases Finset.mem_image.mp hO with ⟨d, _, rfl⟩; exact _z21 Q.turn d
      calc Q.outside.card = (Q.outside.image (porbit Q.turn)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (porbits Q.turn).card := Finset.card_le_card hsub
    omega
  have hA6 : ∀ v x y : ConDart Q w₀, ¬ P.turn.SameCycle v x → ¬ P.turn.SameCycle v y →
      Relation.ReflTransGen (P.avoid v) x y := by
    intro v x y hvx hvy
    have hwalk := hS.2.2.2.2.2.1 (Sum.inl v) (Sum.inl x) (Sum.inl y)
      (fun h => hvx ((_z5 P v x).mp h))
      (fun h => hvy ((_z5 P v y).mp h))
    by_cases hvd : P.turn.SameCycle v d₀
    · have hve : ¬ P.turn.SameCycle v e₀ := fun h => hA2 d₀ (hvd.symm.trans h)
      let proj : ConDart Q w₀ ⊕ Bool → ConDart Q w₀
        | Sum.inl z => z
        | Sum.inr _ => e₀
      have hstep_proj : ∀ a b, S.avoid (Sum.inl v) a b →
          Relation.ReflTransGen (P.avoid v) (proj a) (proj b) := by
        intro a b ⟨ha, hb, hadj⟩
        cases a with
        | inl a' => cases b with
          | inl b' =>
            exact Relation.ReflTransGen.single
              ⟨fun h => ha ((_z5 P v a').mpr h),
               fun h => hb ((_z5 P v b').mpr h),
               hS_adj_inl a' b' hadj⟩
          | inr bb =>
            rcases hadj with hturn | hfl
            · exact absurd hturn (_z7 P a' bb)
            · by_cases ha1 : a' = d₀
              · subst ha1; exact absurd ((_z5 P v d₀).mpr hvd) ha
              · by_cases ha2 : a' = e₀
                · subst ha2; exact Relation.ReflTransGen.refl
                · simp [S, subPMap, subFlip, _z15, ha1, ha2, e₀] at hfl
        | inr bb => cases b with
          | inr bb2 => exact Relation.ReflTransGen.refl
          | inl b' =>
            rcases hadj with hturn | hfl
            · exact absurd hturn.symm (_z7 P b' bb)
            · cases bb
              · simp [S, subPMap, subFlip, _z15] at hfl; subst hfl
                exact absurd ((_z5 P v d₀).mpr hvd) hb
              · simp [S, subPMap, subFlip, _z15, e₀] at hfl; subst hfl
                exact Relation.ReflTransGen.refl
      have hgen : ∀ a b, Relation.ReflTransGen (S.avoid (Sum.inl v)) a b →
          Relation.ReflTransGen (P.avoid v) (proj a) (proj b) := by
        intro a b hw; induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact ih.trans (hstep_proj _ _ hs)
      exact hgen _ _ hwalk
    · let proj : ConDart Q w₀ ⊕ Bool → ConDart Q w₀
        | Sum.inl z => z
        | Sum.inr _ => d₀
      have hstep_proj : ∀ a b, S.avoid (Sum.inl v) a b →
          Relation.ReflTransGen (P.avoid v) (proj a) (proj b) := by
        intro a b ⟨ha, hb, hadj⟩
        cases a with
        | inl a' => cases b with
          | inl b' =>
            exact Relation.ReflTransGen.single
              ⟨fun h => ha ((_z5 P v a').mpr h),
               fun h => hb ((_z5 P v b').mpr h),
               hS_adj_inl a' b' hadj⟩
          | inr bb =>
            rcases hadj with hturn | hfl
            · exact absurd hturn (_z7 P a' bb)
            · by_cases ha1 : a' = d₀
              · subst ha1; exact Relation.ReflTransGen.refl
              · by_cases ha2 : a' = e₀
                · subst ha2
                  exact Relation.ReflTransGen.single
                    ⟨fun h => ha ((_z5 P v e₀).mpr h), hvd, Or.inr (hA1 d₀).1⟩
                · simp [S, subPMap, subFlip, _z15, ha1, ha2, e₀] at hfl
        | inr bb => cases b with
          | inr bb2 => exact Relation.ReflTransGen.refl
          | inl b' =>
            rcases hadj with hturn | hfl
            · exact absurd hturn.symm (_z7 P b' bb)
            · cases bb
              · simp [S, subPMap, subFlip, _z15] at hfl; subst hfl
                exact Relation.ReflTransGen.refl
              · simp [S, subPMap, subFlip, _z15, e₀] at hfl; subst hfl
                exact Relation.ReflTransGen.single
                  ⟨hvd, fun h => hb ((_z5 P v e₀).mpr h), Or.inr rfl⟩
      have hgen : ∀ a b, Relation.ReflTransGen (S.avoid (Sum.inl v)) a b →
          Relation.ReflTransGen (P.avoid v) (proj a) (proj b) := by
        intro a b hw; induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact ih.trans (hstep_proj _ _ hs)
      exact hgen _ _ hwalk
  have hA7 : (porbits P.turn).card + (porbits P.face).card = Fintype.card (ConDart Q w₀) / 2 + 2 := by
    have h7S := hS.2.2.2.2.2.2.1
    change (porbits (subTurn P)).card + (porbits S.face).card = Fintype.card (ConDart Q w₀ ⊕ Bool) / 2 + 2 at h7S
    rw [_z97, _z129 P hA1 d₀ hsep, Fintype.card_sum, Fintype.card_bool] at h7S
    omega
  have hA8 : ∀ x y : ConDart Q w₀, P.face.SameCycle x y → P.turn.SameCycle x y → x = y := fun x y hf ht =>
    Sum.inl.inj (hS.2.2.2.2.2.2.2.1 (Sum.inl x) (Sum.inl y)
      ((_z27 P hA1 d₀ x y).mpr hf) ((_z5 P x y).mpr ht))
  have hA9 : ∀ x : ConDart Q w₀, P.deg x = 3 ∨ (P.deg x = 2 ∧ ∃ y ∈ P.outside, P.turn.SameCycle x y) := by
    intro x
    have h9S := hS.2.2.2.2.2.2.2.2.1 (Sum.inl x)
    rw [_z157] at h9S
    rcases h9S with h3 | ⟨h2, y, hyout, hty⟩
    · exact Or.inl h3
    · cases y with
      | inr b => exact absurd hty (_z7 P x b)
      | inl z =>
        refine Or.inr ⟨h2, z, ?_, (_z5 P x z).mp hty⟩
        rw [PMap.outside, mem_porbit] at hyout ⊢
        exact (_z27 P hA1 d₀ P.root z).mp hyout
  have hA10 : ∀ F ∈ P.inside, F.card = 5 ∨ F.card = 6 := by
    intro F hFin
    rw [PMap.inside, Finset.mem_erase] at hFin
    rcases Finset.mem_image.mp hFin.2 with ⟨x, _, rfl⟩
    have hnot_root : ¬ P.face.SameCycle x P.root := fun h =>
      hFin.1 (_z6 h)
    have hnot_d0 : ¬ P.face.SameCycle x d₀ := fun h =>
      hnot_root (h.trans (mem_porbit.mp hd₀_out).symm)
    by_cases hxe : P.face.SameCycle x e₀
    · left; rw [_z6 hxe, hcard_e0]
    · have hSin : porbit S.face (Sum.inl x) ∈ S.inside := by
        rw [PMap.inside, Finset.mem_erase]
        refine ⟨fun h => ?_, _z21 S.face _⟩
        have hmem : Sum.inl x ∈ S.outside := h ▸ _z11 S.face (Sum.inl x)
        exact hnot_root ((_z27 P hA1 d₀ P.root x).mp (mem_porbit.mp hmem)).symm
      have h10S := hS.2.2.2.2.2.2.2.2.2 _ hSin
      rw [_z57 P hA1 d₀ hsep x, if_neg hnot_d0, if_neg hxe, Finset.card_map] at h10S
      exact h10S
  exact ⟨⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10⟩, hcard_e0⟩
private lemma _z252 {l₁ l₂ : List ℕ} {idx : ℕ}
    (hlen : l₁.length = l₂.length) (hidx : idx < l₁.length)
    (heq : l₁.take (idx + 1) ++ [2] ++ l₁.drop (idx + 1) =
      l₂.take (idx + 1) ++ [2] ++ l₂.drop (idx + 1)) : l₁ = l₂ := by
  have ht1 : (l₁.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
  have ht2 : (l₂.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
  refine List.ext_getElem hlen fun m hm1 hm2 => ?_
  by_cases hle : m ≤ idx
  · have h1 := congrArg (fun l => l[m]?) heq
    rw [List.getElem?_eq_getElem (by rw [List.length_append, List.length_append, ht1, List.length_singleton]; omega),
      List.getElem?_eq_getElem (by rw [List.length_append, List.length_append, ht2, List.length_singleton]; omega)] at h1
    have h2 := Option.some.inj h1
    rw [List.getElem_append_left (by rw [List.length_append, ht1, List.length_singleton]; omega),
      List.getElem_append_left (by rw [ht1]; omega), List.getElem_take,
      List.getElem_append_left (by rw [List.length_append, ht2, List.length_singleton]; omega),
      List.getElem_append_left (by rw [ht2]; omega), List.getElem_take] at h2
    exact h2
  · have h1 := congrArg (fun l => l[m + 1]?) heq
    have hl1 : (l₁.take (idx + 1) ++ [2] ++ l₁.drop (idx + 1)).length = l₁.length + 1 := by
      rw [List.length_append, List.length_append, ht1, List.length_singleton, List.length_drop]; omega
    have hl2 : (l₂.take (idx + 1) ++ [2] ++ l₂.drop (idx + 1)).length = l₂.length + 1 := by
      rw [List.length_append, List.length_append, ht2, List.length_singleton, List.length_drop]; omega
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    have h2 := Option.some.inj h1
    rw [List.getElem_append_right (by rw [List.length_append, ht1]; simp; omega),
      List.getElem_drop,
      List.getElem_append_right (by rw [List.length_append, ht2]; simp; omega),
      List.getElem_drop] at h2
    have hi1 : idx + 1 + (m + 1 - (l₁.take (idx + 1) ++ [2]).length) = m := by
      rw [List.length_append, ht1]; simp; omega
    have hi2 : idx + 1 + (m + 1 - (l₂.take (idx + 1) ++ [2]).length) = m := by
      rw [List.length_append, ht2]; simp; omega
    exact (_z17 rfl hi1 _ hm1).symm.trans (h2.trans (_z17 rfl hi2 _ hm2))
private lemma _z37 (b2 : StageB2Ops) {Q : PMap α} {sides : List ℕ}
    (hk : 3 ≤ sides.length) (p : Fin sides.sum)
    (hQ : Q.IsKPatch (_z14 sides p.val))
    (hnot5 : (PMap.bdyFace Q (_z14 sides p.val)
      (p.cast (_z28 sides p.val p.isLt).symm)).card ≠ 5) :
    let sides' := _z14 sides p.val
    let p' := p.cast (_z28 sides p.val p.isLt).symm
    let w₀ := Q.face (PMap.bdyDart Q sides' p')
    ∃ (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2),
      let P := conPMap Q hQ.1 w₀ hw₀_out hw₀_ne hdeg
      P.IsKPatch sides ∧
      (PMap.bdyFace P sides p).card = 5 ∧
      (subPMap P (_z192 Q hQ.1 w₀ hw₀_out hw₀_ne hdeg) (PMap.bdyDart P sides p)).Iso Q := by
  intro sides' p' w₀
  have hbw := _z147 sides p.val p.isLt
  dsimp only at hbw
  set idx := if h0 : p.val = 0 then 0 else
    (PMap._z3 sides)[p.val - 1]'(by rw [PMap._z2]; omega)
  have hidx_lt : idx < (_z0 sides).length := by
    dsimp only [idx]; split_ifs
    · rw [PMap._z10]; have := p.isLt; omega
    · exact _z35 _ _
  have hlen1 : ((_z0 sides).take (idx + 1)).length = idx + 1 :=
    List.length_take_of_le (by omega)
  have hLQ : Q.outside.card = (_z0 sides).length + 1 := by
    rw [_z49 hQ, hbw, List.length_append, List.length_append, hlen1,
      List.length_singleton, List.length_drop]; omega
  have hL4 : 4 ≤ Q.outside.card := by
    rw [hLQ, PMap._z10]; have := p.isLt; omega
  have hbd_eq : PMap.bdyDart Q sides' p' = (Q.face ^ idx) Q.root := by
    unfold PMap.bdyDart
    split
    · rename_i h0
      have hp0 : p.val = 0 := by simpa [p'] using h0
      dsimp only [idx]; rw [dif_pos hp0]; rfl
    · rename_i k hk'
      have hpk : p.val = k + 1 := by simpa [p'] using hk'
      dsimp only [idx]; rw [dif_neg (by omega)]
      have htp := _z122 sides p.val p.isLt k (by omega)
      rw [htp, if_pos (by omega)]
      congr 2; exact _z17 rfl (by omega) _ _
  have hw₀_pow : w₀ = (Q.face ^ (idx + 1)) Q.root := by
    dsimp only [w₀]; rw [hbd_eq, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hw₀_out : w₀ ∈ Q.outside := by
    rw [hw₀_pow, PMap.outside, mem_porbit]
    exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
  have hw₀_ne : w₀ ≠ Q.root := by
    intro h
    have h0 : (Q.face ^ (idx + 1)) Q.root = (Q.face ^ 0) Q.root := hw₀_pow.symm.trans h
    rw [_z8, Nat.ModEq] at h0
    change (idx + 1) % Q.outside.card = 0 % Q.outside.card at h0
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h0
    omega
  have hdeg : Q.deg w₀ = 2 := by
    rw [hw₀_pow]
    have hget := congrArg (fun l => l[idx + 1]?) hQ.2
    rw [List.getElem?_eq_getElem (by simp [PMap.bdyWord]; omega),
      List.getElem?_eq_getElem (by rw [← _z49 hQ]; omega)] at hget
    have hd : Q.deg ((Q.face ^ (idx + 1)) Q.root) = (_z0 sides')[idx + 1]'(by rw [← _z49 hQ]; omega) := by
      simpa [PMap.bdyWord] using Option.some.inj hget
    rw [hd]
    refine (_z17 hbw rfl _ (by rw [← hbw, ← _z49 hQ]; omega)).trans ?_
    rw [List.getElem_append_left (by rw [List.length_append, hlen1, List.length_singleton]; omega),
      List.getElem_append_right (by rw [hlen1])]
    simp [hlen1]
  have hface_w0 : porbit Q.face (Q.flip w₀) = PMap.bdyFace Q sides' p' := by
    have hinv : Q.turn (Q.turn w₀) = w₀ := (_z135 Q hQ.1 w₀ hw₀_out hdeg).1
    have htw0 : Q.turn w₀ = Q.flip (PMap.bdyDart Q sides' p') :=
      Q.turn.injective (hinv.trans (show w₀ = Q.turn (Q.flip (PMap.bdyDart Q sides' p')) from rfl))
    have hfc : Q.face (Q.flip w₀) = Q.flip (PMap.bdyDart Q sides' p') := by
      change Q.turn (Q.flip (Q.flip w₀)) = _; rw [(hQ.1.1 w₀).1, htw0]
    exact _z6 ⟨1, hfc⟩
  have h6 : (porbit Q.face (Q.flip w₀)).card = 6 := by
    rw [hface_w0]
    rcases hQ.1.2.2.2.2.2.2.2.2.2 _ (PMap._z156 hQ.1 p') with h5 | h6'
    · exact absurd h5 hnot5
    · exact h6'
  obtain ⟨hPbase, h5⟩ := _z254 b2 Q hQ.1 hL4 w₀ hw₀_out hw₀_ne hdeg h6
  set hc := _z135 Q hQ.1 w₀ hw₀_out hdeg
  set P := conPMap Q hQ.1 w₀ hw₀_out hw₀_ne hdeg
  set d₀ : ConDart Q w₀ := ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩
  have hA1 := _z192 Q hQ.1 w₀ hw₀_out hw₀_ne hdeg
  set S := subPMap P hA1 d₀
  have hiso : S.Iso Q := _z195 Q hQ.1 w₀ hw₀_out hw₀_ne hdeg
  have hsep : ¬ P.face.SameCycle d₀ (P.flip d₀) := PMap._z72 hPbase d₀
  have hd₀_val : d₀.val = PMap.bdyDart Q sides' p' := by
    apply Q.face.injective
    exact hc.2.2.2.2.2.2.2.2.1
  have hPout_card : P.outside.card = (_z0 sides).length := by
    have hd₀_out : d₀ ∈ P.outside := by
      have hSout_card : S.outside.card = Q.outside.card := by
        rcases hiso with ⟨e, hf, ht, hr⟩
        have hfc := PMap._z71 hf ht
        rw [PMap.outside, PMap.outside, ← hr]
        exact _z64 e S.face Q.face hfc S.root
      have hpow_le : ∀ m ≤ idx, ((P.face ^ m) P.root).val = (Q.face ^ m) Q.root := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih (by omega)]
          set z := (P.face ^ m) P.root
          have hzm : z.val = (Q.face ^ m) Q.root := ih (by omega)
          have hne_d0 : z.val ≠ Q.flip (Q.turn w₀) := by
            intro h
            have heq : (Q.face ^ m) Q.root = (Q.face ^ idx) Q.root := hzm.symm.trans (h.trans (hd₀_val.trans hbd_eq))
            rw [_z8, Nat.ModEq] at heq
            change m % Q.outside.card = idx % Q.outside.card at heq
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
          have hne_e0 : z.val ≠ Q.flip w₀ := fun h =>
            PMap._z45 hQ.1 hw₀_out
              (h ▸ hzm.symm ▸ mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))
          change Q.turn (_z34 Q hQ.1 w₀ hw₀_out hdeg z).val = Q.turn (Q.flip z.val)
          simp [_z34, hne_d0, hne_e0]
      have hidx_eq : (P.face ^ idx) P.root = d₀ :=
        Subtype.ext ((hpow_le idx le_rfl).trans (hbd_eq.symm.trans hd₀_val.symm))
      rw [PMap.outside, mem_porbit, ← hidx_eq]
      exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
    have hSout : S.outside = insert (Sum.inr true) (P.outside.map ⟨Sum.inl, Sum.inl_injective⟩) := by
      change porbit S.face (Sum.inl P.root) = _
      rw [_z57 P hA1 d₀ hsep P.root, if_pos (mem_porbit.mp hd₀_out)]; rfl
    have hSout_card : S.outside.card = Q.outside.card := by
      rcases hiso with ⟨e, hf, ht, hr⟩
      have hfc := PMap._z71 hf ht
      rw [PMap.outside, PMap.outside, ← hr]
      exact _z64 e S.face Q.face hfc S.root
    rw [hSout, Finset.card_insert_of_notMem, Finset.card_map] at hSout_card
    · omega
    · intro h; rcases Finset.mem_map.mp h with ⟨_, _, h2⟩; cases h2
  have hd₀_pow : (P.face ^ idx) P.root = d₀ := by
    have hpow_le : ∀ m ≤ idx, ((P.face ^ m) P.root).val = (Q.face ^ m) Q.root := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih (by omega)]
        set z := (P.face ^ m) P.root
        have hzm : z.val = (Q.face ^ m) Q.root := ih (by omega)
        have hne_d0 : z.val ≠ Q.flip (Q.turn w₀) := by
          intro h
          have heq : (Q.face ^ m) Q.root = (Q.face ^ idx) Q.root := hzm.symm.trans (h.trans (hd₀_val.trans hbd_eq))
          rw [_z8, Nat.ModEq] at heq
          change m % Q.outside.card = idx % Q.outside.card at heq
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        have hne_e0 : z.val ≠ Q.flip w₀ := fun h =>
          PMap._z45 hQ.1 hw₀_out
            (h ▸ hzm.symm ▸ mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))
        change Q.turn (_z34 Q hQ.1 w₀ hw₀_out hdeg z).val = Q.turn (Q.flip z.val)
        simp [_z34, hne_d0, hne_e0]
    exact Subtype.ext ((hpow_le idx le_rfl).trans (hbd_eq.symm.trans hd₀_val.symm))
  have hPbdy : P.bdyWord P.root = _z0 sides := by
    have hSbdy := _z241 P hA1 d₀ hsep idx (by omega) hd₀_pow
    have hSQ := PMap._z283 hiso
    have hmid : (P.bdyWord P.root).take (idx + 1) ++ [2] ++ (P.bdyWord P.root).drop (idx + 1) =
        (_z0 sides).take (idx + 1) ++ [2] ++ (_z0 sides).drop (idx + 1) := by
      rw [← hSbdy, hSQ, hQ.2, hbw]
    exact _z252 (by simp [PMap.bdyWord, hPout_card]) (by simp [PMap.bdyWord]; omega) hmid
  have hd₀_bdy : PMap.bdyDart P sides p = d₀ := by
    rw [← hd₀_pow]; dsimp only [idx]; unfold PMap.bdyDart; split
    · rename_i h0; simp [h0]
    · rename_i k hk'; rw [dif_neg (by omega)]; congr 2; exact _z17 rfl (by omega) _ _
  refine ⟨hw₀_out, hw₀_ne, hdeg, ⟨hPbase, hPbdy⟩, ?_, ?_⟩
  · rw [PMap.bdyFace, hd₀_bdy]; exact h5
  · rw [hd₀_bdy]; exact hiso
private lemma _z253 (P : PMap α) (hP : P.IsBasePatch) (d₀ : α)
    (hd₀_out : d₀ ∈ P.outside) (h5 : (porbit P.face (P.flip d₀)).card = 5)
    (hw₀_out : (Sum.inr true : α ⊕ Bool) ∈ (subPMap P hP.1 d₀).outside)
    (hw₀_ne : (Sum.inr true : α ⊕ Bool) ≠ (subPMap P hP.1 d₀).root)
    (hdeg : (subPMap P hP.1 d₀).deg (Sum.inr true) = 2) :
    (conPMap (subPMap P hP.1 d₀) (_z138 P hP d₀ hd₀_out h5)
      (Sum.inr true) hw₀_out hw₀_ne hdeg).Iso P := by
  have hturn_tr : (subPMap P hP.1 d₀).turn (Sum.inr true) = Sum.inr false := rfl
  have hne_tr : ∀ d : α, (Sum.inl d : α ⊕ Bool) ≠ (subPMap P hP.1 d₀).turn (Sum.inr true) := fun d => by
    rw [hturn_tr]; simp
  let e : ConDart (subPMap P hP.1 d₀) (Sum.inr true) ≃ α :=
    { toFun := fun x => match hx : x.val with
        | Sum.inl d => d
        | Sum.inr true => absurd hx x.2.1
        | Sum.inr false => absurd (hx.trans hturn_tr.symm) x.2.2
      invFun := fun d => ⟨Sum.inl d, by simp, hne_tr d⟩
      left_inv := fun x => by
        rcases x with ⟨v, h1, h2⟩
        cases v with
        | inl d => rfl
        | inr b =>
          cases b with
          | false => exact absurd hturn_tr.symm h2
          | true => exact absurd rfl h1
      right_inv := fun _ => rfl }
  have he_eq : ∀ (x : ConDart (subPMap P hP.1 d₀) (Sum.inr true)) (d : α),
      x.val = Sum.inl d → e x = d := by
    rintro ⟨v, h1, h2⟩ d rfl; rfl
  have hu : (subPMap P hP.1 d₀).flip ((subPMap P hP.1 d₀).turn (Sum.inr true)) = Sum.inl d₀ := rfl
  have hv : (subPMap P hP.1 d₀).flip (Sum.inr true) = Sum.inl (P.flip d₀) := rfl
  refine ⟨e, ?_, ?_, rfl⟩
  · intro x
    rcases x with ⟨v, h1, h2⟩
    cases v with
    | inr b =>
      cases b with
      | false => exact absurd hturn_tr.symm h2
      | true => exact absurd rfl h1
    | inl d =>
      rw [he_eq ⟨Sum.inl d, h1, h2⟩ d rfl]
      apply he_eq
      change (_z34 (subPMap P hP.1 d₀) (_z138 P hP d₀ hd₀_out h5) (Sum.inr true) hw₀_out hdeg ⟨Sum.inl d, h1, h2⟩).val = Sum.inl (P.flip d)
      dsimp only [_z34]
      by_cases hd1 : d = d₀
      · rw [dif_pos (by rw [hu, hd1])]; exact hv.trans (by rw [hd1])
      · by_cases hd2 : d = P.flip d₀
        · rw [dif_neg (by rw [hu]; simp [hd1]), dif_pos (by rw [hv, hd2])]
          exact hu.trans (by rw [hd2, (hP.1 d₀).1])
        · rw [dif_neg (by rw [hu]; simp [hd1]), dif_neg (by rw [hv]; simp [hd2])]
          change _z15 P d₀ (Sum.inl d) = Sum.inl (P.flip d)
          simp [_z15, hd1, hd2]
  · intro x
    rcases x with ⟨v, h1, h2⟩
    cases v with
    | inr b =>
      cases b with
      | false => exact absurd hturn_tr.symm h2
      | true => exact absurd rfl h1
    | inl d => rfl
private lemma _z222 (Q : PMap α) (hQ : Q.IsBasePatch) {w₁ w₂ : α} (hw : w₁ = w₂)
    (h1 : w₁ ∈ Q.outside) (h2 : w₁ ≠ Q.root) (h3 : Q.deg w₁ = 2)
    (h1' : w₂ ∈ Q.outside) (h2' : w₂ ≠ Q.root) (h3' : Q.deg w₂ = 2) :
    (conPMap Q hQ w₁ h1 h2 h3).Iso (conPMap Q hQ w₂ h1' h2' h3') := by
  subst hw; exact PMap.iso_refl _
private lemma _z223 {β : Type} [Fintype β] [DecidableEq β]
    {Q₁ : PMap α} {Q₂ : PMap β} (hQ₁ : Q₁.IsBasePatch) (hQ₂ : Q₂.IsBasePatch)
    (w₁ : α) (hw₁_out : w₁ ∈ Q₁.outside) (hw₁_ne : w₁ ≠ Q₁.root) (hdeg₁ : Q₁.deg w₁ = 2)
    (e : α ≃ β) (hf : ∀ d, e (Q₁.flip d) = Q₂.flip (e d)) (ht : ∀ d, e (Q₁.turn d) = Q₂.turn (e d))
    (hr : e Q₁.root = Q₂.root)
    (hw₂_out : e w₁ ∈ Q₂.outside) (hw₂_ne : e w₁ ≠ Q₂.root) (hdeg₂ : Q₂.deg (e w₁) = 2) :
    (conPMap Q₁ hQ₁ w₁ hw₁_out hw₁_ne hdeg₁).Iso (conPMap Q₂ hQ₂ (e w₁) hw₂_out hw₂_ne hdeg₂) := by
  let e' : ConDart Q₁ w₁ ≃ ConDart Q₂ (e w₁) :=
    { toFun := fun x => ⟨e x.val, fun h => x.2.1 (e.injective h),
        fun h => x.2.2 (e.injective (h.trans (ht w₁).symm))⟩
      invFun := fun y => ⟨e.symm y.val,
        fun h => y.2.1 ((e.apply_symm_apply y.val).symm.trans (congrArg e h)),
        fun h => y.2.2 ((e.apply_symm_apply y.val).symm.trans ((congrArg e h).trans (ht w₁)))⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  refine ⟨e', ?_, ?_, Subtype.ext hr⟩
  · intro x; apply Subtype.ext
    change e (_z34 Q₁ hQ₁ w₁ hw₁_out hdeg₁ x).val =
      (_z34 Q₂ hQ₂ (e w₁) hw₂_out hdeg₂ (e' x)).val
    have he'_val : (e' x).val = e x.val := rfl
    by_cases h1 : x.val = Q₁.flip (Q₁.turn w₁)
    · have h1' : (e' x).val = Q₂.flip (Q₂.turn (e w₁)) := by rw [he'_val, h1, hf, ht]
      dsimp only [_z34]
      rw [dif_pos h1, dif_pos h1']; exact hf w₁
    · by_cases h2 : x.val = Q₁.flip w₁
      · have h1' : (e' x).val ≠ Q₂.flip (Q₂.turn (e w₁)) := fun h => h1 (e.injective (h.trans (by rw [← ht, ← hf])))
        have h2' : (e' x).val = Q₂.flip (e w₁) := by rw [he'_val, h2, hf]
        dsimp only [_z34]
        rw [dif_neg h1, dif_pos h2, dif_neg h1', dif_pos h2']; rw [hf, ht]
      · have h1' : (e' x).val ≠ Q₂.flip (Q₂.turn (e w₁)) := fun h => h1 (e.injective (h.trans (by rw [← ht, ← hf])))
        have h2' : (e' x).val ≠ Q₂.flip (e w₁) := fun h => h2 (e.injective (h.trans (hf w₁).symm))
        dsimp only [_z34]
        rw [dif_neg h1, dif_neg h2, dif_neg h1', dif_neg h2']; exact hf x.val
  · intro x; exact Subtype.ext (ht x.val)
private noncomputable def promoteFwdMap (sides : List ℕ) (p : Fin sides.sum)
    (M : { M : MapData // IsKPatch sides M })
    (h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5) :
    { N : MapData // IsKPatch (_z14 sides p.val) N } :=
  ⟨(subPMap (PMap.toPMap M.val) M.property.1.1 (PMap.bdyDart (PMap.toPMap M.val) sides p)).toMapData,
   PMap._z55 (PMap._z38 _) (_z181 M.property p h5)⟩
private noncomputable def promoteFwd (sides : List ℕ) (p : Fin sides.sum) :
    { x : _z18 sides // _z58 x p } →
    { y : _z18 (_z14 sides p.val) //
      ¬ _z58 y (p.cast (_z28 sides p.val p.isLt).symm) }
  | ⟨x, hx⟩ =>
    let fallback : _z18 (_z14 sides p.val) :=
      Quotient.mk (_z9 (_z14 sides p.val))
        (promoteFwdMap sides p x.out (by have hx' := hx; rw [← Quotient.out_eq x] at hx'; exact hx'))
    ⟨Quotient.liftOn x
      (fun M =>
        if h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5 then
          Quotient.mk (_z9 (_z14 sides p.val)) (promoteFwdMap sides p M h5)
        else fallback)
      (fun M N hMN => by
        have hiso : (PMap.toPMap M.val).Iso (PMap.toPMap N.val) := (PMap._z41 M.val N.val).mpr hMN
        have hcard := PMap.iso_bdyFace_card hiso sides p
        by_cases h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5
        · have h5' : (PMap.bdyFace (PMap.toPMap N.val) sides p).card = 5 := hcard ▸ h5
          erw [dif_pos h5, dif_pos h5']
          apply Quotient.sound
          dsimp only [promoteFwdMap]
          rcases hiso with ⟨e, hf, ht, hr⟩
          have hfc := PMap._z71 hf ht
          have hbd : e (PMap.bdyDart (PMap.toPMap M.val) sides p) = PMap.bdyDart (PMap.toPMap N.val) sides p := by
            unfold PMap.bdyDart; split
            · exact hr
            · rw [_z30 e _ _ hfc _ _, hr]
          have hsub : (subPMap (PMap.toPMap M.val) M.property.1.1 (PMap.bdyDart (PMap.toPMap M.val) sides p)).Iso
              (subPMap (PMap.toPMap N.val) N.property.1.1 (PMap.bdyDart (PMap.toPMap N.val) sides p)) :=
            hbd ▸ _z218 M.property.1.1 N.property.1.1 _ e hf ht hr
          exact (PMap._z41 _ _).mp
            (PMap.iso_trans (PMap.iso_symm (PMap._z38 _)) (PMap.iso_trans hsub (PMap._z38 _)))
        · have h5' : (PMap.bdyFace (PMap.toPMap N.val) sides p).card ≠ 5 := fun h => h5 (hcard.trans h)
          erw [dif_neg h5, dif_neg h5']),
     by
      rcases Quotient.exists_rep x with ⟨M, rfl⟩
      have h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5 := hx
      simp only [Quotient.liftOn_mk]
      erw [dif_pos h5]
      change (PMap.bdyFace (PMap.toPMap (promoteFwdMap sides p M h5).val) (_z14 sides p.val)
        (p.cast (_z28 sides p.val p.isLt).symm)).card ≠ 5
      dsimp only [promoteFwdMap]
      erw [← PMap.iso_bdyFace_card (PMap._z38 _)]
      rw [_z111 M.property p, h5]
      omega⟩
private lemma _z232 (sides : List ℕ) (p : Fin sides.sum)
    (M : { M : MapData // IsKPatch sides M })
    (hx : _z58 (Quotient.mk (_z9 sides) M) p) :
    (promoteFwd sides p ⟨Quotient.mk (_z9 sides) M, hx⟩).val =
      Quotient.mk (_z9 (_z14 sides p.val))
        ⟨(subPMap (PMap.toPMap M.val) M.property.1.1 (PMap.bdyDart (PMap.toPMap M.val) sides p)).toMapData,
         PMap._z55 (PMap._z38 _) (_z181 M.property p hx)⟩ := by
  have h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5 := hx
  dsimp only [promoteFwd]; simp only [Quotient.liftOn_mk]; erw [dif_pos h5]; rfl
private noncomputable def promoteBwdMap (b2 : StageB2Ops) (sides : List ℕ) (hk : 3 ≤ sides.length)
    (p : Fin sides.sum) (N : { N : MapData // IsKPatch (_z14 sides p.val) N })
    (hnot5 : (PMap.bdyFace (PMap.toPMap N.val) (_z14 sides p.val)
      (p.cast (_z28 sides p.val p.isLt).symm)).card ≠ 5) :
    { M : MapData // IsKPatch sides M } :=
  let hdem := _z37 b2 hk p N.property hnot5
  ⟨(conPMap (PMap.toPMap N.val) N.property.1
    ((PMap.toPMap N.val).face (PMap.bdyDart (PMap.toPMap N.val) (_z14 sides p.val)
      (p.cast (_z28 sides p.val p.isLt).symm)))
    hdem.choose hdem.choose_spec.choose hdem.choose_spec.choose_spec.choose).toMapData,
   PMap._z55 (PMap._z38 _) hdem.choose_spec.choose_spec.choose_spec.1⟩
private noncomputable def promoteBwd (b2 : StageB2Ops) (sides : List ℕ) (hk : 3 ≤ sides.length)
    (p : Fin sides.sum) :
    { y : _z18 (_z14 sides p.val) //
      ¬ _z58 y (p.cast (_z28 sides p.val p.isLt).symm) } →
    { x : _z18 sides // _z58 x p }
  | ⟨y, hy⟩ =>
    let sides' := _z14 sides p.val
    let p' := p.cast (_z28 sides p.val p.isLt).symm
    let fallback : _z18 sides :=
      Quotient.mk (_z9 sides)
        (promoteBwdMap b2 sides hk p y.out (by have hy' := hy; rw [← Quotient.out_eq y] at hy'; exact hy'))
    ⟨Quotient.liftOn y
      (fun N =>
        if hnot5 : (PMap.bdyFace (PMap.toPMap N.val) sides' p').card ≠ 5 then
          Quotient.mk (_z9 sides) (promoteBwdMap b2 sides hk p N hnot5)
        else fallback)
      (fun N₁ N₂ hN => by
        have hiso : (PMap.toPMap N₁.val).Iso (PMap.toPMap N₂.val) := (PMap._z41 N₁.val N₂.val).mpr hN
        have hcard := PMap.iso_bdyFace_card hiso sides' p'
        by_cases hnot5 : (PMap.bdyFace (PMap.toPMap N₁.val) sides' p').card ≠ 5
        · have hnot5' : (PMap.bdyFace (PMap.toPMap N₂.val) sides' p').card ≠ 5 := fun h => hnot5 (hcard.trans h)
          erw [dif_pos hnot5, dif_pos hnot5']
          apply Quotient.sound
          dsimp only [promoteBwdMap]
          rcases hiso with ⟨e, hf, ht, hr⟩
          have hfc := PMap._z71 hf ht
          have hw : e ((PMap.toPMap N₁.val).face (PMap.bdyDart (PMap.toPMap N₁.val) sides' p')) =
              (PMap.toPMap N₂.val).face (PMap.bdyDart (PMap.toPMap N₂.val) sides' p') := by
            rw [hfc]; congr 1
            unfold PMap.bdyDart; split
            · exact hr
            · rw [_z30 e _ _ hfc _ _, hr]
          let hdem1 := _z37 b2 hk p N₁.property hnot5
          let hdem2 := _z37 b2 hk p N₂.property hnot5'
          have hcon := _z223 N₁.property.1 N₂.property.1
            ((PMap.toPMap N₁.val).face (PMap.bdyDart (PMap.toPMap N₁.val) sides' p'))
            hdem1.choose hdem1.choose_spec.choose hdem1.choose_spec.choose_spec.choose e hf ht hr
            (hw ▸ hdem2.choose)
            (hw ▸ hdem2.choose_spec.choose)
            (hw ▸ hdem2.choose_spec.choose_spec.choose)
          have hcon' := PMap.iso_trans hcon
            (_z222 (PMap.toPMap N₂.val) N₂.property.1 hw
              (hw ▸ hdem2.choose) (hw ▸ hdem2.choose_spec.choose) (hw ▸ hdem2.choose_spec.choose_spec.choose)
              hdem2.choose hdem2.choose_spec.choose hdem2.choose_spec.choose_spec.choose)
          exact (PMap._z41 _ _).mp
            (PMap.iso_trans (PMap.iso_symm (PMap._z38 _)) (PMap.iso_trans hcon' (PMap._z38 _)))
        · have hnot5' : ¬ (PMap.bdyFace (PMap.toPMap N₂.val) sides' p').card ≠ 5 := fun h => hnot5 (hcard ▸ h)
          erw [dif_neg hnot5, dif_neg hnot5']),
     by
      rcases Quotient.exists_rep y with ⟨N, rfl⟩
      have hnot5 : (PMap.bdyFace (PMap.toPMap N.val) sides' p').card ≠ 5 := hy
      simp only [Quotient.liftOn_mk]
      erw [dif_pos hnot5]
      change (PMap.bdyFace (PMap.toPMap (promoteBwdMap b2 sides hk p N hnot5).val) sides p).card = 5
      dsimp only [promoteBwdMap]
      erw [← PMap.iso_bdyFace_card (PMap._z38 _)]
      exact (_z37 b2 hk p N.property hnot5).choose_spec.choose_spec.choose_spec.2.1⟩
private lemma _z264 (b2 : StageB2Ops) (sides : List ℕ) (hk : 3 ≤ sides.length)
    (p : Fin sides.sum) (N : { N : MapData // IsKPatch (_z14 sides p.val) N })
    (hy : ¬ _z58 (Quotient.mk (_z9 (_z14 sides p.val)) N)
      (p.cast (_z28 sides p.val p.isLt).symm)) :
    (promoteBwd b2 sides hk p ⟨Quotient.mk (_z9 (_z14 sides p.val)) N, hy⟩).val =
      Quotient.mk (_z9 sides)
        ⟨(conPMap (PMap.toPMap N.val) N.property.1
          ((PMap.toPMap N.val).face (PMap.bdyDart (PMap.toPMap N.val) (_z14 sides p.val)
            (p.cast (_z28 sides p.val p.isLt).symm)))
          (_z37 b2 hk p N.property hy).choose
          (_z37 b2 hk p N.property hy).choose_spec.choose
          (_z37 b2 hk p N.property hy).choose_spec.choose_spec.choose).toMapData,
         PMap._z55 (PMap._z38 _)
          (_z37 b2 hk p N.property hy).choose_spec.choose_spec.choose_spec.1⟩ := by
  have hnot5 : (PMap.bdyFace (PMap.toPMap N.val) (_z14 sides p.val)
      (p.cast (_z28 sides p.val p.isLt).symm)).card ≠ 5 := hy
  dsimp only [promoteBwd]; simp only [Quotient.liftOn_mk]; erw [dif_pos hnot5]; rfl
private noncomputable def _z272 (b2 : StageB2Ops) (sides : List ℕ)
    (hk : 3 ≤ sides.length ∧ sides.length ≤ 5) (p : Fin sides.sum) :
    { x : _z18 sides // _z58 x p } ≃
      { y : _z18 (_z14 sides p.val) //
        ¬ _z58 y (p.cast (_z28 sides p.val p.isLt).symm) } where
  toFun := promoteFwd sides p
  invFun := promoteBwd b2 sides hk.1 p
  left_inv := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    rcases Quotient.exists_rep x with ⟨M, rfl⟩
    have h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5 := hx
    set P := PMap.toPMap M.val
    set d₀ := PMap.bdyDart P sides p
    set Q := subPMap P M.property.1.1 d₀
    set sides' := _z14 sides p.val
    set p' := p.cast (_z28 sides p.val p.isLt).symm
    have hQ : Q.IsKPatch sides' := _z181 M.property p h5
    have hQdata : IsKPatch sides' Q.toMapData := PMap._z55 (PMap._z38 Q) hQ
    have hfwd : (promoteFwd sides p ⟨Quotient.mk (_z9 sides) M, hx⟩).val =
        Quotient.mk (_z9 sides') ⟨Q.toMapData, hQdata⟩ := _z232 sides p M hx
    have hnot5 : ¬ _z58 (Quotient.mk (_z9 sides') ⟨Q.toMapData, hQdata⟩) p' := by
      change (PMap.bdyFace (PMap.toPMap Q.toMapData) sides' p').card ≠ 5
      rw [← PMap.iso_bdyFace_card (PMap._z38 Q), _z111 M.property p, h5]; omega
    have hsub_eq : promoteFwd sides p ⟨Quotient.mk (_z9 sides) M, hx⟩ =
        ⟨Quotient.mk (_z9 sides') ⟨Q.toMapData, hQdata⟩, hnot5⟩ := Subtype.ext hfwd
    rw [hsub_eq, _z264 b2 sides hk.1 p ⟨Q.toMapData, hQdata⟩ hnot5]
    apply Quotient.sound
    rcases PMap._z38 Q with ⟨e, hf, ht, hr⟩
    have hfc := PMap._z71 hf ht
    have hbdQ : PMap.bdyDart Q sides' p' = Sum.inl d₀ := _z151 M.property p p
    have hwQ : Q.face (PMap.bdyDart Q sides' p') = Sum.inr true := by
      rw [hbdQ]; exact _z48 P M.property.1.1 d₀
    have hew : e (Sum.inr true) = (PMap.toPMap Q.toMapData).face (PMap.bdyDart (PMap.toPMap Q.toMapData) sides' p') := by
      rw [← hwQ, hfc]; congr 1
      unfold PMap.bdyDart; split
      · exact hr
      · rw [_z30 e _ _ hfc _ _, hr]
    have hnot5Q : (PMap.bdyFace Q sides' p').card ≠ 5 := by
      rw [_z111 M.property p, h5]; omega
    have hdemQ := _z37 b2 hk.1 p hQ hnot5Q
    have htr_out : (Sum.inr true : Fin M.val.size ⊕ Bool) ∈ Q.outside := hwQ ▸ hdemQ.choose
    have htr_ne : (Sum.inr true : Fin M.val.size ⊕ Bool) ≠ Q.root := hwQ ▸ hdemQ.choose_spec.choose
    have htr_deg : Q.deg (Sum.inr true) = 2 := hwQ ▸ hdemQ.choose_spec.choose_spec.choose
    let hdemD := _z37 b2 hk.1 p hQdata hnot5
    have hcon1 : (conPMap Q hQ.1 (Sum.inr true) htr_out htr_ne htr_deg).Iso
        (conPMap (PMap.toPMap Q.toMapData) hQdata.1
          ((PMap.toPMap Q.toMapData).face (PMap.bdyDart (PMap.toPMap Q.toMapData) sides' p'))
          hdemD.choose hdemD.choose_spec.choose hdemD.choose_spec.choose_spec.choose) :=
      PMap.iso_trans
        (_z223 hQ.1 hQdata.1 (Sum.inr true) htr_out htr_ne htr_deg e hf ht hr
          (hew ▸ hdemD.choose) (hew ▸ hdemD.choose_spec.choose) (hew ▸ hdemD.choose_spec.choose_spec.choose))
        (_z222 (PMap.toPMap Q.toMapData) hQdata.1 hew
          (hew ▸ hdemD.choose) (hew ▸ hdemD.choose_spec.choose) (hew ▸ hdemD.choose_spec.choose_spec.choose)
          hdemD.choose hdemD.choose_spec.choose hdemD.choose_spec.choose_spec.choose)
    have hcon2 : (conPMap Q hQ.1 (Sum.inr true) htr_out htr_ne htr_deg).Iso P :=
      _z253 P M.property.1 d₀ (PMap._z63 P sides p) h5 htr_out htr_ne htr_deg
    exact (PMap._z41 _ _).mp
      (PMap.iso_trans (PMap.iso_symm (PMap._z38 _)) (PMap.iso_trans (PMap.iso_symm hcon1) hcon2))
  right_inv := by
    rintro ⟨y, hy⟩
    apply Subtype.ext
    revert hy
    refine Quotient.inductionOn y (fun N hy => ?_)
    let sides' := _z14 sides p.val
    let p' := p.cast (_z28 sides p.val p.isLt).symm
    have hnot5 : (PMap.bdyFace (PMap.toPMap N.val) sides' p').card ≠ 5 := hy
    have hdem := _z37 b2 hk.1 p N.property hnot5
    let Q := PMap.toPMap N.val
    let w₀ := Q.face (PMap.bdyDart Q sides' p')
    let P := conPMap Q N.property.1 w₀ hdem.choose hdem.choose_spec.choose hdem.choose_spec.choose_spec.choose
    have hP : P.IsKPatch sides := hdem.choose_spec.choose_spec.choose_spec.1
    have hP5 : (PMap.bdyFace P sides p).card = 5 := hdem.choose_spec.choose_spec.choose_spec.2.1
    have hsubQ : (subPMap P (_z192 Q N.property.1 w₀ _ _ _) (PMap.bdyDart P sides p)).Iso Q :=
      hdem.choose_spec.choose_spec.choose_spec.2.2
    have hPdata : IsKPatch sides P.toMapData := PMap._z55 (PMap._z38 P) hP
    have hbwd : (promoteBwd b2 sides hk.1 p ⟨Quotient.mk (_z9 sides') N, hy⟩).val =
        Quotient.mk (_z9 sides) ⟨P.toMapData, hPdata⟩ :=
      _z264 b2 sides hk.1 p N hy
    have hPdata5 : _z58 (Quotient.mk (_z9 sides) ⟨P.toMapData, hPdata⟩) p := by
      change (PMap.bdyFace (PMap.toPMap P.toMapData) sides p).card = 5
      rw [← PMap.iso_bdyFace_card (PMap._z38 P)]; exact hP5
    have hsub_eq : promoteBwd b2 sides hk.1 p ⟨Quotient.mk (_z9 sides') N, hy⟩ =
        ⟨Quotient.mk (_z9 sides) ⟨P.toMapData, hPdata⟩, hPdata5⟩ := Subtype.ext hbwd
    rw [hsub_eq, _z232 sides p ⟨P.toMapData, hPdata⟩ hPdata5]
    apply Quotient.sound
    rcases PMap._z38 P with ⟨e, hf, ht, hr⟩
    have hfc := PMap._z71 hf ht
    have hbd : e (PMap.bdyDart P sides p) = PMap.bdyDart (PMap.toPMap P.toMapData) sides p := by
      unfold PMap.bdyDart; split
      · exact hr
      · rw [_z30 e _ _ hfc _ _, hr]
    have hsub1 : (subPMap P (_z192 Q N.property.1 w₀ _ _ _) (PMap.bdyDart P sides p)).Iso
        (subPMap (PMap.toPMap P.toMapData) hPdata.1.1 (PMap.bdyDart (PMap.toPMap P.toMapData) sides p)) :=
      hbd ▸ _z218 (_z192 Q N.property.1 w₀ _ _ _) hPdata.1.1 _ e hf ht hr
    exact (PMap._z41 _ _).mp
      (PMap.iso_trans (PMap.iso_symm (PMap._z38 _)) (PMap.iso_trans (PMap.iso_symm hsub1) hsubQ))
lemma _z209 (b2 : StageB2Ops) (sides : List ℕ)
    (hk : 3 ≤ sides.length ∧ sides.length ≤ 5)
    (p q : Fin sides.sum) (hpq : q ≠ p) (x : _z18 sides) (hx : _z58 x p) :
    _z58 (_z272 b2 sides hk p ⟨x, hx⟩).val
      (q.cast (_z28 sides p.val p.isLt).symm) ↔ _z58 x q := by
  refine Quotient.inductionOn x (fun M hx => ?_) hx
  change _z58 (promoteFwd sides p ⟨Quotient.mk (_z9 sides) M, hx⟩).val _ ↔ _
  rw [_z232 sides p M hx]
  change (PMap.bdyFace (PMap.toPMap _) (_z14 sides p.val) _).card = 5 ↔
    (PMap.bdyFace (PMap.toPMap M.val) sides q).card = 5
  rw [← PMap.iso_bdyFace_card (PMap._z38 _), _z228 M.property p q hpq hx]
end SubdivideContract
end NanoPatch
namespace NanoPatch
section FlatHex
noncomputable section
end
end FlatHex
end NanoPatch
namespace NanoPatch
private def _z269 : StageB2Ops where
  deg2_neighbors_not_adj P hP hL4 w hw hw2 :=
    PMap._z213 (PMap._z202 hP) hL4 hw hw2
private lemma _z141 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch)
    (hrim : (PMap.toPMap M).HasRimPent) : (PMap.toPMap (reflectMap k M)).HasRimPent := by
  have hflip : ∀ e, M.flip (M.flip e) = e := fun e => (hM.1 e).1
  rcases hrim with ⟨e, heout, F, hFin, hF5, hfeF⟩
  have hfc := _z51 k M hflip
  have hout_map := _z73 k M hflip
  refine ⟨M.flip e, ?_, F.map M.flip.toEmbedding, ?_, by rw [Finset.card_map]; exact hF5, ?_⟩
  · rw [← hout_map, Finset.mem_map] at heout
    rcases heout with ⟨z, hz, hfz⟩
    have hze : z = M.flip e := by change M.flip z = e at hfz; rw [← hfz, hflip]
    exact hze ▸ hz
  · rw [PMap.inside, Finset.mem_erase] at hFin ⊢
    rcases Finset.mem_image.mp hFin.2 with ⟨z, _, rfl⟩
    have hFm : (porbit (face M) z).map M.flip.toEmbedding = porbit (face (reflectMap k M)) (M.flip z) := by
      have h1 := _z124 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc (M.flip z)
      rw [hflip, _z142] at h1
      have h1' : (porbit (face (reflectMap k M)) (M.flip z)).map M.flip.toEmbedding = porbit (face M) z := h1
      ext y; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [← h1', Finset.mem_map] at hw
        rcases hw with ⟨u, hu, hfu⟩
        change M.flip u = w at hfu
        have : M.flip w = u := by rw [← hfu, hflip]
        exact this ▸ hu
      · intro hy
        refine ⟨M.flip y, ?_, hflip y⟩
        rw [← h1', Finset.mem_map]; exact ⟨y, hy, rfl⟩
    refine ⟨fun heq => hFin.1 ?_, ?_⟩
    · have hmem : M.flip z ∈ (PMap.toPMap (reflectMap k M)).outside := by
        have hsub : porbit (face (reflectMap k M)) (M.flip z) = (PMap.toPMap (reflectMap k M)).outside :=
          hFm.symm.trans heq
        exact hsub ▸ _z11 (face (reflectMap k M)) (M.flip z)
      have hz_out : z ∈ (PMap.toPMap M).outside := by
        rw [← hout_map, Finset.mem_map]; exact ⟨M.flip z, hmem, hflip z⟩
      exact _z6 (mem_porbit.mp hz_out).symm
    · change (porbit (face M) z).map M.flip.toEmbedding ∈ porbits (face (reflectMap k M))
      rw [hFm]; exact _z21 (face (reflectMap k M)) (M.flip z)
  · rw [Finset.mem_map]; exact ⟨M.flip e, hfeF, rfl⟩
private lemma _z196 (n : ℕ) (x : _z18 [n, n, n]) :
    _z66 (_z26 n n x) ↔ _z66 x := by
  have hmp : ∀ y : _z18 [n, n, n], _z66 y → _z66 (_z26 n n y) := by
    intro y hy
    induction y using Quotient.inductionOn with
    | _ P =>
      change HasRimPent (reflectMap (2 * n + 1) P.val)
      rw [← PMap._z29]
      exact _z141 (2 * n + 1) P.val P.property.1 ((PMap._z29 P.val).mpr hy)
  exact ⟨fun h => by rw [← _z116 n n x]; exact hmp _ h, hmp x⟩
private abbrev MarkedRim3PentN (n : ℕ) : Type :=
  { x : _z18 [n, n, n] // _z66 x }
private noncomputable def rotate3RimH3 (n : ℕ) :
    MarkedRim3PentN n ≃ MarkedRim3PentN n where
  toFun x := ⟨_z16 n [n, n] x.1, (_z219 n [n, n] x.1).mpr x.2⟩
  invFun x := ⟨(_z16 n [n, n]).symm x.1, by
    have happ : _z16 n [n, n] ((_z16 n [n, n]).symm x.1) = x.1 :=
      (_z16 n [n, n]).apply_symm_apply x.1
    exact (_z219 n [n, n] _).mp (happ.symm ▸ x.2)⟩
  left_inv x := Subtype.ext ((_z16 n [n, n]).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((_z16 n [n, n]).apply_symm_apply x.1)
private noncomputable def reflect3RimH3 (n : ℕ) :
    MarkedRim3PentN n ≃ MarkedRim3PentN n where
  toFun x := ⟨_z26 n n x.1, (_z196 n x.1).mpr x.2⟩
  invFun x := ⟨_z26 n n x.1, (_z196 n x.1).mpr x.2⟩
  left_inv x := Subtype.ext (_z116 n n x.1)
  right_inv x := Subtype.ext (_z116 n n x.1)
private def _z1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def _z4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private noncomputable def d3SmulH3 (n : ℕ) (g : Equiv.Perm (Fin 3)) (x : MarkedRim3PentN n) :
    MarkedRim3PentN n :=
  let ρ := rotate3RimH3 n
  let τ := reflect3RimH3 n
  if g = 1 then x
  else if g = _z1 then ρ x
  else if g = _z1 * _z1 then ρ (ρ x)
  else if g = _z4 then τ x
  else if g = _z4 * _z1 then τ (ρ x)
  else τ (ρ (ρ x))
private lemma _z179 (n : ℕ) :
    (∀ x, d3SmulH3 n 1 x = x) ∧
    (∀ x, d3SmulH3 n _z1 x = rotate3RimH3 n x) ∧
    (∀ x, d3SmulH3 n (_z1 * _z1) x = rotate3RimH3 n (rotate3RimH3 n x)) ∧
    (∀ x, d3SmulH3 n _z4 x = reflect3RimH3 n x) ∧
    (∀ x, d3SmulH3 n (_z4 * _z1) x = reflect3RimH3 n (rotate3RimH3 n x)) ∧
    (∀ x, d3SmulH3 n (_z4 * (_z1 * _z1)) x =
      reflect3RimH3 n (rotate3RimH3 n (rotate3RimH3 n x))) := by
  have h1 : _z1 ≠ 1 := by decide
  have h2 : _z1 * _z1 ≠ 1 := by decide
  have h3 : _z1 * _z1 ≠ _z1 := by decide
  have h4 : _z4 ≠ 1 := by decide
  have h5 : _z4 ≠ _z1 := by decide
  have h6 : _z4 ≠ _z1 * _z1 := by decide
  have h7 : _z4 * _z1 ≠ 1 := by decide
  have h8 : _z4 * _z1 ≠ _z1 := by decide
  have h9 : _z4 * _z1 ≠ _z1 * _z1 := by decide
  have h10 : _z4 * _z1 ≠ _z4 := by decide
  have h11 : _z4 * (_z1 * _z1) ≠ 1 := by decide
  have h12 : _z4 * (_z1 * _z1) ≠ _z1 := by decide
  have h13 : _z4 * (_z1 * _z1) ≠ _z1 * _z1 := by decide
  have h14 : _z4 * (_z1 * _z1) ≠ _z4 := by decide
  have h15 : _z4 * (_z1 * _z1) ≠ _z4 * _z1 := by decide
  refine ⟨fun _ => by simp [d3SmulH3],
    fun _ => by simp [d3SmulH3, h1],
    fun _ => by simp [d3SmulH3, h2, h3],
    fun _ => by simp [d3SmulH3, h4, h5, h6],
    fun _ => by simp [d3SmulH3, h7, h8, h9, h10],
    fun _ => by simp [d3SmulH3, h11, h12, h13, h14, h15]⟩
private noncomputable def action3H3 (n : ℕ) :
    MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) where
  smul := d3SmulH3 n
  one_smul x := (_z179 n).1 x
  mul_smul g₁ g₂ x := by
    have h6 : ∀ g : Equiv.Perm (Fin 3),
        g = 1 ∨ g = _z1 ∨ g = _z1 * _z1 ∨
        g = _z4 ∨ g = _z4 * _z1 ∨ g = _z4 * (_z1 * _z1) := by decide
    have hρ3 : ∀ y, rotate3RimH3 n (rotate3RimH3 n (rotate3RimH3 n y)) = y := fun y =>
      Subtype.ext (_z271 n y.1)
    have hτ2 : ∀ y, reflect3RimH3 n (reflect3RimH3 n y) = y := fun y =>
      Subtype.ext (_z116 n n y.1)
    have hτρτ : ∀ y, reflect3RimH3 n (rotate3RimH3 n (reflect3RimH3 n y)) =
        rotate3RimH3 n (rotate3RimH3 n y) := fun y =>
      Subtype.ext (_z184 n y.1)
    have hρτ : ∀ y, rotate3RimH3 n (reflect3RimH3 n y) =
        reflect3RimH3 n (rotate3RimH3 n (rotate3RimH3 n y)) := fun y => by
      have h := congrArg (reflect3RimH3 n) (hτρτ y); rwa [hτ2] at h
    have hρ2τ : ∀ y, rotate3RimH3 n (rotate3RimH3 n (reflect3RimH3 n y)) =
        reflect3RimH3 n (rotate3RimH3 n y) := fun y => by
      have h := hτρτ (reflect3RimH3 n y); rw [hτ2] at h; exact h.symm
    obtain ⟨he1, he2, he3, he4, he5, he6⟩ := _z179 n
    change d3SmulH3 n (g₁ * g₂) x = d3SmulH3 n g₁ (d3SmulH3 n g₂ x)
    rcases h6 g₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h6 g₂ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [he1]
    · simp [he1, he2]
    · simp [he1, he3]
    · simp [he1, he4]
    · simp [he1, he5]
    · simp [he1, he6]
    · simp [he1, he2]
    · simp [he2, he3]
    · rw [show _z1 * (_z1 * _z1) = 1 by decide]; simp [he1, he2, he3, hρ3]
    · rw [show _z1 * _z4 = _z4 * (_z1 * _z1) by decide]; simp [he2, he4, he6, hρτ]
    · rw [show _z1 * (_z4 * _z1) = _z4 by decide]; simp [he2, he4, he5, hρτ, hρ3]
    · rw [show _z1 * (_z4 * (_z1 * _z1)) = _z4 * _z1 by decide]; simp [he2, he5, he6, hρτ, hρ3]
    · simp [he1, he3]
    · rw [show (_z1 * _z1) * _z1 = 1 by decide]; simp [he1, he2, he3, hρ3]
    · rw [show (_z1 * _z1) * (_z1 * _z1) = _z1 by decide]; simp [he2, he3, hρ3]
    · rw [show (_z1 * _z1) * _z4 = _z4 * _z1 by decide]; simp [he3, he4, he5, hρ2τ]
    · rw [show (_z1 * _z1) * (_z4 * _z1) = _z4 * (_z1 * _z1) by decide]; simp [he3, he5, he6, hρ2τ]
    · rw [show (_z1 * _z1) * (_z4 * (_z1 * _z1)) = _z4 by decide]; simp [he3, he4, he6, hρ2τ, hρ3]
    · simp [he1, he4]
    · simp [he2, he4, he5]
    · simp [he3, he4, he6]
    · rw [show _z4 * _z4 = 1 by decide]; simp [he1, he4, hτ2]
    · rw [show _z4 * (_z4 * _z1) = _z1 by decide]; simp [he2, he4, he5, hτ2]
    · rw [show _z4 * (_z4 * (_z1 * _z1)) = _z1 * _z1 by decide]; simp [he3, he4, he6, hτ2]
    · simp [he1, he5]
    · rw [show (_z4 * _z1) * _z1 = _z4 * (_z1 * _z1) by decide]; simp [he2, he5, he6]
    · rw [show (_z4 * _z1) * (_z1 * _z1) = _z4 by decide]; simp [he3, he4, he5, hρ3]
    · rw [show (_z4 * _z1) * _z4 = _z1 * _z1 by decide]; simp [he3, he4, he5, hτρτ]
    · rw [show (_z4 * _z1) * (_z4 * _z1) = 1 by decide]; simp [he1, he5, hτρτ, hρ3]
    · rw [show (_z4 * _z1) * (_z4 * (_z1 * _z1)) = _z1 by decide]; simp [he2, he5, he6, hτρτ, hρ3]
    · simp [he1, he6]
    · rw [show (_z4 * (_z1 * _z1)) * _z1 = _z4 by decide]; simp [he2, he4, he6, hρ3]
    · rw [show (_z4 * (_z1 * _z1)) * (_z1 * _z1) = _z4 * _z1 by decide]; simp [he3, he5, he6, hρ3]
    · rw [show (_z4 * (_z1 * _z1)) * _z4 = _z1 by decide]; simp [he2, he4, he6, hρ2τ, hτ2]
    · rw [show (_z4 * (_z1 * _z1)) * (_z4 * _z1) = _z1 * _z1 by decide]; simp [he3, he5, he6, hρ2τ, hτ2]
    · rw [show (_z4 * (_z1 * _z1)) * (_z4 * (_z1 * _z1)) = 1 by decide]; simp [he1, he6, hρ2τ, hτ2, hρ3]
private lemma _z33 (n : ℕ) (x : _z18 [n, n, n]) (hx : _z66 x) :
    IsPatch (_z0 [n, n, n]) x.out.val := by
  have h1 := x.out.property
  have hgb := PMap._z107 h1
  simp only [List.length_cons, List.length_nil] at hgb
  have hpc : (PMap.toPMap x.out.val).pentCount = 3 := by omega
  have hrim : HasRimPent x.out.val := by
    have hq := hx; rw [← Quotient.out_eq x] at hq; exact hq
  rw [PMap._z91]
  exact ⟨h1.1, hpc, (PMap._z29 _).mpr hrim, x.out.val.root,
    _z11 _ _, Or.inl h1.2⟩
private lemma _z307 {w : List ℕ} {M : MapData} (hM : IsPatch w M) : _z54 M M :=
  (_z113 w).refl ⟨M, hM⟩
private lemma _z260 {w : List ℕ} {M N : MapData} (hM : IsPatch w M) (hN : IsPatch w N)
    (h : _z54 M N) : _z54 N M :=
  (_z113 w).symm (x := ⟨M, hM⟩) (y := ⟨N, hN⟩) h
private lemma _z153 {w : List ℕ} {M N K : MapData}
    (hM : IsPatch w M) (hN : IsPatch w N) (hK : IsPatch w K)
    (h1 : _z54 M N) (h2 : _z54 N K) : _z54 M K :=
  (_z113 w).trans (x := ⟨M, hM⟩) (y := ⟨N, hN⟩) (z := ⟨K, hK⟩) h1 h2
private noncomputable def classesEquivOrbits3H3 (n : ℕ) (hn : 0 < n) :
    letI := action3H3 n
    Classes (_z0 [n, n, n]) ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) := by
  letI : MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) := action3H3 n
  have hsmul_iso : ∀ (g : Equiv.Perm (Fin 3)) (x : MarkedRim3PentN n),
      _z54 x.1.out.val (g • x).1.out.val := by
    intro g x
    obtain ⟨he1, he2, he3, he4, he5, he6⟩ := _z179 n
    have h6 : ∀ g : Equiv.Perm (Fin 3),
        g = 1 ∨ g = _z1 ∨ g = _z1 * _z1 ∨
        g = _z4 ∨ g = _z4 * _z1 ∨ g = _z4 * (_z1 * _z1) := by decide
    have hP := fun y : MarkedRim3PentN n => _z33 n y.1 y.2
    have hrot := fun y : MarkedRim3PentN n => _z257 n y.1
    have href := fun y : MarkedRim3PentN n => _z248 n n y.1
    rcases h6 g with rfl | rfl | rfl | rfl | rfl | rfl
    · change _z54 x.1.out.val (d3SmulH3 n 1 x).1.out.val; rw [he1]; exact _z307 (hP x)
    · change _z54 x.1.out.val (d3SmulH3 n _z1 x).1.out.val; rw [he2]; exact hrot x
    · change _z54 x.1.out.val (d3SmulH3 n (_z1 * _z1) x).1.out.val; rw [he3]
      exact _z153 (hP x) (hP (rotate3RimH3 n x)) (hP (rotate3RimH3 n (rotate3RimH3 n x)))
        (hrot x) (hrot (rotate3RimH3 n x))
    · change _z54 x.1.out.val (d3SmulH3 n _z4 x).1.out.val; rw [he4]; exact href x
    · change _z54 x.1.out.val (d3SmulH3 n (_z4 * _z1) x).1.out.val; rw [he5]
      exact _z153 (hP x) (hP (rotate3RimH3 n x)) (hP (reflect3RimH3 n (rotate3RimH3 n x)))
        (hrot x) (href (rotate3RimH3 n x))
    · change _z54 x.1.out.val (d3SmulH3 n (_z4 * (_z1 * _z1)) x).1.out.val; rw [he6]
      exact _z153 (hP x) (hP (rotate3RimH3 n (rotate3RimH3 n x)))
        (hP (reflect3RimH3 n (rotate3RimH3 n (rotate3RimH3 n x))))
        (_z153 (hP x) (hP (rotate3RimH3 n x)) (hP (rotate3RimH3 n (rotate3RimH3 n x)))
          (hrot x) (hrot (rotate3RimH3 n x)))
        (href (rotate3RimH3 n (rotate3RimH3 n x)))
  have horb : ∀ (x y : MarkedRim3PentN n), _z54 x.1.out.val y.1.out.val →
      MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) x y := fun x y hxy => by
    obtain ⟨he1, he2, he3, he4, he5, he6⟩ := _z179 n
    have hex : ∃ g : Equiv.Perm (Fin 3), g • x = y := by
      rcases _z233 n hn x.1 y.1 hxy with h | h | h | h | h | h
      · exact ⟨1, (one_smul (Equiv.Perm (Fin 3)) x).trans (Subtype.ext h.symm)⟩
      · exact ⟨_z1, Subtype.ext (by change (d3SmulH3 n _z1 x).1 = y.1; rw [he2]; exact h.symm)⟩
      · exact ⟨_z1 * _z1, Subtype.ext (by change (d3SmulH3 n _ x).1 = y.1; rw [he3]; exact h.symm)⟩
      · exact ⟨_z4, Subtype.ext (by change (d3SmulH3 n _ x).1 = y.1; rw [he4]; exact h.symm)⟩
      · exact ⟨_z4 * _z1, Subtype.ext (by change (d3SmulH3 n _ x).1 = y.1; rw [he5]; exact h.symm)⟩
      · exact ⟨_z4 * (_z1 * _z1), Subtype.ext (by change (d3SmulH3 n _ x).1 = y.1; rw [he6]; exact h.symm)⟩
    obtain ⟨g, hg⟩ := hex
    exact ⟨g⁻¹, (congrArg (g⁻¹ • ·) hg.symm).trans (inv_smul_smul g x)⟩
  exact
    { toFun := Quot.lift (fun P =>
        let h := _z68 n n n P.val P.property
        @Quotient.mk _ (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n))
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩) (fun P Q hPQ => by
        let hx := Classical.choose_spec (_z68 n n n P.val P.property)
        let hy := Classical.choose_spec (_z68 n n n Q.val Q.property)
        exact Quotient.sound (horb _ _ (_z153 (_z33 n _ hx.1) Q.property (_z33 n _ hy.1)
          (_z153 (_z33 n _ hx.1) P.property Q.property hx.2 hPQ)
          (_z260 (_z33 n _ hy.1) Q.property hy.2))))
      invFun := Quotient.lift (fun x => Quot.mk _ ⟨x.1.out.val, _z33 n x.1 x.2⟩) (by
        rintro x y ⟨g, hg⟩
        have hiso := hsmul_iso g y
        have hgy : (g • y).1 = x.1 := congrArg Subtype.val (hg : g • y = x)
        rw [hgy] at hiso
        exact Quot.sound (_z260 (_z33 n y.1 y.2) (_z33 n x.1 x.2) hiso))
      left_inv := fun q => by
        rcases Quot.exists_rep q with ⟨P, rfl⟩
        exact Quot.sound (Classical.choose_spec (_z68 n n n P.val P.property)).2
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ x =>
          let h := _z68 n n n x.1.out.val (_z33 n x.1 x.2)
          exact Quotient.sound (horb ⟨Classical.choose h, (Classical.choose_spec h).1⟩ x (Classical.choose_spec h).2) }
private def RimAtH3 {sides : List ℕ} (x : _z18 sides) (p : ℕ) : Prop :=
  ∃ hp : p < sides.sum, _z58 x ⟨p, hp⟩
private lemma _z50 {s t : List ℕ} (hst : s = t) (x : _z18 s) (p : ℕ) :
    RimAtH3 (_z56 hst x) p ↔ RimAtH3 x p := by subst hst; exact Iff.rfl
private lemma _z162 (sides : List ℕ) (hlen : sides.length = 6)
    (w : _z18 sides) (q : ℕ) : ¬ RimAtH3 w q := by
  rintro ⟨hq, h5⟩
  induction w using Quotient.inductionOn with
  | _ M =>
    have hgb := PMap._z107 M.property
    rw [hlen] at hgb
    have hpc0 : (PMap.toPMap M.val).pentCount = 0 := by omega
    have hmem : PMap.bdyFace (PMap.toPMap M.val) sides ⟨q, hq⟩ ∈
        (PMap.toPMap M.val).inside.filter (fun F => F.card = 5) :=
      Finset.mem_filter.mpr ⟨PMap._z156 M.property.1 ⟨q, hq⟩, h5⟩
    have hpos : 0 < (PMap.toPMap M.val).pentCount := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
private lemma _z134 {sides : List ℕ} (hsum : 0 < sides.sum)
    (x : _z18 sides) : _z66 x ↔ ∃ p, RimAtH3 x p := by
  induction x using Quotient.inductionOn with
  | _ M =>
    change HasRimPent M.val ↔ ∃ p, ∃ hp : p < sides.sum, (PMap.bdyFace (PMap.toPMap M.val) sides ⟨p, hp⟩).card = 5
    rw [← PMap._z29, PMap._z178 M.property hsum]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p.isLt, hp⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
private noncomputable def promListH3 (sides : List ℕ) (hk : 3 ≤ sides.length ∧ sides.length ≤ 5)
    (p : ℕ) (hp : p < sides.sum) :
    { x : _z18 sides // RimAtH3 x p } ≃
      { y : _z18 (_z14 sides p) // ¬ RimAtH3 y p } :=
  let e0 := _z272 _z269 sides hk ⟨p, hp⟩
  let hp' : p < (_z14 sides p).sum := (_z28 sides p hp).symm ▸ hp
  { toFun := fun x =>
      let r := e0 ⟨x.1, x.2.2⟩
      ⟨r.1, fun h => r.2 h.2⟩
    invFun := fun y =>
      let r := e0.symm ⟨y.1, fun h => y.2 ⟨hp', h⟩⟩
      ⟨r.1, ⟨hp, r.2⟩⟩
    left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
      change (e0.symm (e0 ⟨x, hx.2⟩)).1 = x
      exact congrArg Subtype.val (e0.left_inv ⟨x, hx.2⟩))
    right_inv := fun ⟨y, hy⟩ => Subtype.ext (by
      change (e0 (e0.symm ⟨y, fun h => hy ⟨hp', h⟩⟩)).1 = y
      exact congrArg Subtype.val (e0.right_inv ⟨y, fun h => hy ⟨hp', h⟩⟩)) }
private lemma _z32 (sides : List ℕ) (hk : 3 ≤ sides.length ∧ sides.length ≤ 5)
    (p q : ℕ) (hp : p < sides.sum) (hpq : q ≠ p) (x : _z18 sides) (hx : RimAtH3 x p) :
    RimAtH3 (promListH3 sides hk p hp ⟨x, hx⟩).1 q ↔ RimAtH3 x q := by
  constructor
  · rintro ⟨hq', hrim⟩
    have hq : q < sides.sum := (_z28 sides p hp) ▸ hq'
    exact ⟨hq, (_z209 _z269 sides hk ⟨p, hp⟩ ⟨q, hq⟩
      (fun h => hpq (congrArg Fin.val h)) x hx.2).mp hrim⟩
  · rintro ⟨hq, hrim⟩
    have hq' : q < (_z14 sides p).sum := (_z28 sides p hp).symm ▸ hq
    exact ⟨hq', (_z209 _z269 sides hk ⟨p, hp⟩ ⟨q, hq⟩
      (fun h => hpq (congrArg Fin.val h)) x hx.2).mpr hrim⟩
private noncomputable def orbit_sigma_fixedBy_equiv
    {G C X : Type*} [Group G] [MulAction G X]
    (e : C ≃ Quotient (MulAction.orbitRel G X))
    (S : C → Subgroup G)
    (hstab : ∀ c : C, ∃ x : X, e c = Quotient.mk (MulAction.orbitRel G X) x ∧
      S c = MulAction.stabilizer G x)
    (g : G) :
    (Σ c : C, MulAction.fixedBy (G ⧸ S c) g) ≃ MulAction.fixedBy X g := by
  let rep (c : C) : X := Classical.choose (hstab c)
  have hrep_e (c : C) : e c = Quotient.mk (MulAction.orbitRel G X) (rep c) :=
    (Classical.choose_spec (hstab c)).1
  have hrep_S (c : C) : S c = MulAction.stabilizer G (rep c) :=
    (Classical.choose_spec (hstab c)).2
  let act (c : C) : G ⧸ S c → X :=
    Quotient.lift (fun a : G => a • rep c) (fun a b hab => by
      have hmem : a⁻¹ * b ∈ S c := (QuotientGroup.leftRel_apply).mp hab
      rw [hrep_S c, MulAction.mem_stabilizer_iff] at hmem
      have : b • rep c = (a * (a⁻¹ * b)) • rep c := by rw [mul_inv_cancel_left]
      rw [this, mul_smul, hmem])
  have hact_smul (c : C) (a : G) (q : G ⧸ S c) : act c (a • q) = a • act c q := by
    induction q using Quotient.inductionOn with
    | _ b => exact mul_smul a b (rep c)
  have hrep_orb (y : X) : ∃ a : G, a • rep (e.symm (Quotient.mk (MulAction.orbitRel G X) y)) = y := by
    have hq : Quotient.mk (MulAction.orbitRel G X) (rep (e.symm (Quotient.mk (MulAction.orbitRel G X) y))) =
        Quotient.mk (MulAction.orbitRel G X) y := by
      rw [← hrep_e, e.apply_symm_apply]
    obtain ⟨b, hb⟩ := Quotient.exact hq
    exact ⟨b⁻¹, by rw [← hb, inv_smul_smul]⟩
  refine
    { toFun := fun ⟨c, ⟨q, hq⟩⟩ => ⟨act c q, by change g • act c q = act c q; rw [← hact_smul, hq]⟩
      invFun := fun ⟨y, hy⟩ =>
        let c := e.symm (Quotient.mk (MulAction.orbitRel G X) y)
        let a := Classical.choose (hrep_orb y)
        ⟨c, ⟨(a : G ⧸ S c), by
          have ha : a • rep c = y := Classical.choose_spec (hrep_orb y)
          change (QuotientGroup.mk (g * a) : G ⧸ S c) = QuotientGroup.mk a
          rw [QuotientGroup.eq, hrep_S c, MulAction.mem_stabilizer_iff]
          have hgy : g • y = y := hy
          have hginv : g⁻¹ • y = y := by
            have := congrArg (g⁻¹ • ·) hgy; rw [inv_smul_smul] at this; exact this.symm
          calc ((g * a)⁻¹ * a) • rep c
              = (a⁻¹ * g⁻¹ * a) • rep c := by rw [mul_inv_rev, mul_assoc]
            _ = a⁻¹ • (g⁻¹ • (a • rep c)) := by rw [mul_smul, mul_smul]
            _ = a⁻¹ • (g⁻¹ • y) := by rw [ha]
            _ = a⁻¹ • y := by rw [hginv]
            _ = a⁻¹ • (a • rep c) := by rw [ha]
            _ = rep c := inv_smul_smul a (rep c)⟩⟩
      left_inv := fun ⟨c, ⟨q, hq⟩⟩ => by
        induction q using Quotient.inductionOn with
        | _ b =>
          have hy_eq : Quotient.mk (MulAction.orbitRel G X) (b • rep c) = e c := by
            rw [hrep_e c]
            exact Quotient.sound ⟨b, rfl⟩
          have hc_eq : e.symm (Quotient.mk (MulAction.orbitRel G X) (b • rep c)) = c := by
            rw [hy_eq, e.symm_apply_apply]
          have hgen : ∀ (c' : C) (hc' : c' = c) (a : G) (ha : a • rep c' = b • rep c)
              (hfix : (QuotientGroup.mk a : G ⧸ S c') ∈ MulAction.fixedBy (G ⧸ S c') g),
              (⟨c', ⟨(a : G ⧸ S c'), hfix⟩⟩ : Σ c : C, MulAction.fixedBy (G ⧸ S c) g) =
              ⟨c, ⟨QuotientGroup.mk b, hq⟩⟩ := by
            rintro c' rfl a ha hfix
            refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
            rw [QuotientGroup.eq, hrep_S c', MulAction.mem_stabilizer_iff, mul_smul, ← ha, inv_smul_smul]
          exact hgen _ hc_eq _ (Classical.choose_spec (hrep_orb (b • rep c))) _
      right_inv := fun ⟨y, hy⟩ => Subtype.ext (Classical.choose_spec (hrep_orb y)) }
open scoped Pointwise in
private lemma _z244 {n : ℕ} (hn : 0 < n) {M : MapData}
    (hM : IsPatch (_z0 [n, n, n]) M) (h : Equiv.Perm (Fin M.size)) :
    (h ∈ Subgroup.centralizer ({M.flip} : Set (Equiv.Perm (Fin M.size))) ⊓
      (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn, M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}) ↔
    ((∀ z, h (M.flip z) = M.flip (h z)) ∧
     (((∀ z, h (M.turn z) = M.turn (h z)) ∧ (face M).SameCycle (h M.root) M.root) ∨
      ((∀ z, h (M.turn z) = M.turn⁻¹ (h z)) ∧ (face M).SameCycle (M.flip (h M.root)) M.root))) := by
  have hbase := (PMap._z91 _ M).mp hM
  have hflip : ∀ z, M.flip (M.flip z) = z := fun z => (hbase.1.1 z).1
  have hL : (outside M).card = 6 * n + 3 := by
    rcases hbase.2.2.2 with ⟨d0, hd0, hw | hw⟩
    · have hlen := congrArg List.length hw
      simp only [PMap.bdyWord, List.length_map, List.length_range, PMap._z10,
        List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hlen
      rw [← PMap._z31]; omega
    · have hlen := congrArg List.length hw
      simp only [PMap.bdyWord, List.length_map, List.length_range, List.length_reverse,
        PMap._z10, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil] at hlen
      rw [← PMap._z31]; omega
  have hcent : h ∈ Subgroup.centralizer ({M.flip} : Set (Equiv.Perm (Fin M.size))) ↔
      ∀ z, h (M.flip z) = M.flip (h z) := by
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro hc z
      have h1 := Equiv.Perm.ext_iff.mp (hc M.flip rfl) z
      exact h1.symm
    · intro hf y hy
      rw [Set.mem_singleton_iff.mp hy]
      ext z; simp [Equiv.Perm.mul_apply, hf]
  have hconj : h ∈ (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn, M.turn⁻¹} : Set _)).comap
      (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ↔
      (∀ z, h (M.turn z) = M.turn (h z)) ∨ (∀ z, h (M.turn z) = M.turn⁻¹ (h z)) := by
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
    constructor
    · intro hs
      have hmem : ConjAct.toConjAct h • M.turn ∈ ({M.turn, M.turn⁻¹} : Set _) := by
        rw [← hs]; exact Set.smul_mem_smul_set (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at hmem
      rcases hmem with ht | ht
      · left; intro z
        have := Equiv.Perm.ext_iff.mp ht (h z)
        simpa [Equiv.Perm.mul_apply] using this
      · right; intro z
        have := Equiv.Perm.ext_iff.mp ht (h z)
        simpa [Equiv.Perm.mul_apply] using this
    · intro htr
      have hact : ∀ x : Equiv.Perm (Fin M.size),
          ConjAct.toConjAct h • x = h * x * h⁻¹ := fun _ => rfl
      rcases htr with ht | ht
      · have h1 : h * M.turn * h⁻¹ = M.turn := by ext z; simp [Equiv.Perm.mul_apply, ht]
        have h2 : h * M.turn⁻¹ * h⁻¹ = M.turn⁻¹ := by
          have := congrArg Inv.inv h1; simpa [mul_inv_rev, mul_assoc] using this
        ext y; simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff, hact]
        constructor
        · rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inl h1; exact Or.inr h2
        · rintro (rfl | rfl); exact ⟨M.turn, Or.inl rfl, h1⟩; exact ⟨M.turn⁻¹, Or.inr rfl, h2⟩
      · have h1 : h * M.turn * h⁻¹ = M.turn⁻¹ := by ext z; simp [Equiv.Perm.mul_apply, ht]
        have h2 : h * M.turn⁻¹ * h⁻¹ = M.turn := by
          have := congrArg Inv.inv h1; simpa [mul_inv_rev, mul_assoc] using this
        ext y; simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff, hact]
        constructor
        · rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inr h1; exact Or.inl h2
        · rintro (rfl | rfl); exact ⟨M.turn⁻¹, Or.inr rfl, h2⟩; exact ⟨M.turn, Or.inl rfl, h1⟩
  have hstab_iff : h ∈ MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M} ↔
      ∀ z, (h z ∈ outside M ∨ M.flip (h z) ∈ outside M) ↔ (z ∈ outside M ∨ M.flip z ∈ outside M) := by
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro hs z
      have hm : h z ∈ h • ({w | w ∈ outside M ∨ M.flip w ∈ outside M} : Set _) ↔
          h z ∈ {w | w ∈ outside M ∨ M.flip w ∈ outside M} := by rw [hs]
      simpa [Set.mem_smul_set_iff_inv_smul_mem] using hm.symm
    · intro hiff
      ext w
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_setOf_eq]
      have := hiff (h⁻¹ w)
      simpa [Equiv.Perm.smul_def] using this.symm
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hcent, hconj, hstab_iff]
  constructor
  · rintro ⟨⟨hf, ht | ht⟩, hst⟩
    · refine ⟨hf, Or.inl ⟨ht, ?_⟩⟩
      have hfc : ∀ z, h (face M z) = face M (h z) := fun z => by simp [face, hf, ht]
      have hrt : h M.root ∈ outside M ∨ M.flip (h M.root) ∈ outside M :=
        (hst M.root).mpr (Or.inl (by rw [← PMap._z31]; exact _z11 _ _))
      rcases hrt with hout | hflout
      · rw [← PMap._z31] at hout; exact (mem_porbit.mp hout).symm
      · exfalso
        rw [← PMap._z31] at hflout
        have hin : porbit (face M) (M.flip (M.flip (h M.root))) ∈ (PMap.toPMap M).inside :=
          PMap._z104 hbase.1 hflout
        rw [hflip] at hin
        have hcard1 : (porbit (face M) (h M.root)).card = (porbit (face M) M.root).card :=
          (_z64 h (face M) (face M) hfc M.root).symm
        have hcard2 : (porbit (face M) (h M.root)).card = 5 ∨ (porbit (face M) (h M.root)).card = 6 :=
          hbase.1.2.2.2.2.2.2.2.2.2 _ hin
        have hcard_out : (porbit (face M) M.root).card = 6 * n + 3 := by
          rw [← PMap._z31] at hL; exact hL
        omega
    · refine ⟨hf, Or.inr ⟨ht, ?_⟩⟩
      have hfinv : M.flip⁻¹ = M.flip := by
        apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
      have hfc : ∀ z, (h.trans M.flip) (face M z) = (face M)⁻¹ ((h.trans M.flip) z) := fun z => by
        change M.flip (h (M.turn (M.flip z))) = (M.turn * M.flip)⁻¹ (M.flip (h z))
        rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
      have hrt : h M.root ∈ outside M ∨ M.flip (h M.root) ∈ outside M :=
        (hst M.root).mpr (Or.inl (by rw [← PMap._z31]; exact _z11 _ _))
      rcases hrt with hout | hflout
      · exfalso
        rw [← PMap._z31] at hout
        have hin := PMap._z104 hbase.1 hout
        have hcard1 : (porbit (face M) (M.flip (h M.root))).card = (porbit (face M) M.root).card := by
          rw [← _z142]
          exact (_z64 (h.trans M.flip) (face M) (face M)⁻¹ hfc M.root).symm
        have hcard2 : (porbit (face M) (M.flip (h M.root))).card = 5 ∨
            (porbit (face M) (M.flip (h M.root))).card = 6 :=
          hbase.1.2.2.2.2.2.2.2.2.2 _ hin
        have hcard_out : (porbit (face M) M.root).card = 6 * n + 3 := by
          rw [← PMap._z31] at hL; exact hL
        omega
      · rw [← PMap._z31] at hflout; exact (mem_porbit.mp hflout).symm
  · rintro ⟨hf, ⟨ht, hsc⟩ | ⟨ht, hsc⟩⟩
    · refine ⟨⟨hf, Or.inl ht⟩, fun z => ?_⟩
      have hfc : ∀ x, h (face M x) = face M (h x) := fun x => by simp [face, hf, ht]
      have hout_iff : ∀ x, h x ∈ outside M ↔ x ∈ outside M := fun x => by
        rw [← PMap._z31, PMap.outside, mem_porbit, mem_porbit]
        constructor
        · intro hx
          have h1 := (_z23 h (face M) (face M) hfc M.root x).mpr (hsc.trans hx)
          exact h1
        · intro hx
          have h1 := (_z23 h (face M) (face M) hfc M.root x).mp hx
          exact hsc.symm.trans h1
      rw [← hf z, hout_iff z, hout_iff (M.flip z)]
    · refine ⟨⟨hf, Or.inr ht⟩, fun z => ?_⟩
      have hfinv : M.flip⁻¹ = M.flip := by
        apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
      have hfc : ∀ x, (h.trans M.flip) (face M x) = (face M)⁻¹ ((h.trans M.flip) x) := fun x => by
        change M.flip (h (M.turn (M.flip x))) = (M.turn * M.flip)⁻¹ (M.flip (h x))
        rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
      have hout_iff : ∀ x, M.flip (h x) ∈ outside M ↔ x ∈ outside M := fun x => by
        rw [← PMap._z31, PMap.outside, mem_porbit, mem_porbit]
        constructor
        · intro hx
          have h1 : (face M)⁻¹.SameCycle ((h.trans M.flip) M.root) ((h.trans M.flip) x) :=
            Equiv.Perm.sameCycle_inv.mpr (hsc.trans hx)
          exact (_z23 (h.trans M.flip) (face M) (face M)⁻¹ hfc M.root x).mpr h1
        · intro hx
          have h1 := Equiv.Perm.sameCycle_inv.mp
            ((_z23 (h.trans M.flip) (face M) (face M)⁻¹ hfc M.root x).mp hx)
          exact hsc.symm.trans h1
      have h1 := hout_iff z
      have h2 := hout_iff (M.flip z)
      rw [hf z, hflip] at h2
      exact ⟨fun h => h.elim (fun ha => Or.inr (h2.mp ha)) (fun hb => Or.inl (h1.mp hb)),
        fun h => h.elim (fun ha => Or.inr (h1.mpr ha)) (fun hb => Or.inl (h2.mpr hb))⟩
open scoped Pointwise in
private lemma _z191 {n : ℕ} (hn : 0 < n) {M0 : MapData}
    (hK : IsKPatch [n, n, n] M0) (hrim : HasRimPent M0) :
    letI := action3H3 n
    let x0 : MarkedRim3PentN n := ⟨Quotient.mk (_z9 [n, n, n]) ⟨M0, hK⟩, hrim⟩
    let corners (i : Fin 3) : Set (Fin M0.size) :=
      let z := (face M0 ^ ((2 * n + 1) * i.val)) M0.root
      {z, M0.flip z}
    let D : Subgroup (Equiv.Perm (Fin M0.size)) :=
      Subgroup.centralizer {M0.flip} ⊓
      (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M0.size))) ({M0.turn, M0.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M0.size) ≃* _).toMonoidHom ⊓
      MulAction.stabilizer (Equiv.Perm (Fin M0.size)) {z | z ∈ outside M0 ∨ M0.flip z ∈ outside M0}
    Subgroup.closure {s : Equiv.Perm (Fin 3) | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)} =
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (_z4 • x0) := by
  letI : MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) := action3H3 n
  intro x0 corners D
  have hflip : ∀ z, M0.flip (M0.flip z) = z := fun z => (hK.1.1 z).1
  have hL : (porbit (face M0) M0.root).card = 6 * n + 3 := by
    have h0 := _z49 hK
    simp only [PMap._z10, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil] at h0
    change (porbit (face M0) M0.root).card = _ at h0; omega
  have hP0 : IsPatch (_z0 [n, n, n]) M0 := by
    have hgb := PMap._z107 hK
    simp only [List.length_cons, List.length_nil] at hgb
    rw [PMap._z91]
    exact ⟨hK.1, by omega, (PMap._z29 _).mpr hrim, M0.root, _z11 _ _, Or.inl hK.2⟩
  let zc (i : Fin 3) : Fin M0.size := (face M0 ^ ((2 * n + 1) * i.val)) M0.root
  have hzc_out : ∀ i : Fin 3, zc i ∈ (PMap.toPMap M0).outside := fun i =>
    mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  have hzc_flip_not_out : ∀ i : Fin 3, M0.flip (zc i) ∉ (PMap.toPMap M0).outside := fun i =>
    PMap._z45 hK.1 (hzc_out i)
  have hzc_inj : Function.Injective zc := fun i j hij => by
    have hmod := (_z8 (face M0) M0.root).mp hij
    rw [hL] at hmod
    change (2 * n + 1) * i.val % (6 * n + 3) = (2 * n + 1) * j.val % (6 * n + 3) at hmod
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; simp only [Fin.zero_eta, Fin.val_zero, mul_zero, Nat.zero_mod, Fin.mk_one, Fin.val_one, mul_one] at hmod
      rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · exfalso; simp only [Fin.zero_eta, Fin.val_zero, mul_zero, Nat.zero_mod, Fin.reduceFinMk, Fin.val_two] at hmod
      rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · exfalso; simp only [Fin.zero_eta, Fin.val_zero, mul_zero, Nat.zero_mod, Fin.mk_one, Fin.val_one, mul_one] at hmod
      rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rfl
    · exfalso; simp only [Fin.mk_one, Fin.val_one, mul_one, Fin.reduceFinMk, Fin.val_two] at hmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · exfalso; simp only [Fin.zero_eta, Fin.val_zero, mul_zero, Nat.zero_mod, Fin.reduceFinMk, Fin.val_two] at hmod
      rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · exfalso; simp only [Fin.mk_one, Fin.val_one, mul_one, Fin.reduceFinMk, Fin.val_two] at hmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rfl
  have hzc_step : ∀ i : Fin 3, (face M0 ^ (2 * n + 1)) (zc i) = zc (_z1 i) := fun i => by
    dsimp only [zc]
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    rw [_z8, hL]
    fin_cases i
    · change (2 * n + 1 + (2 * n + 1) * 0) % (6 * n + 3) = (2 * n + 1) * (_z1 0).val % (6 * n + 3)
      have h0 : (_z1 0).val = 1 := by decide
      rw [h0]; congr 1; omega
    · change (2 * n + 1 + (2 * n + 1) * 1) % (6 * n + 3) = (2 * n + 1) * (_z1 1).val % (6 * n + 3)
      have h1 : (_z1 1).val = 2 := by decide
      rw [h1]; congr 1; omega
    · change (2 * n + 1 + (2 * n + 1) * 2) % (6 * n + 3) = (2 * n + 1) * (_z1 2).val % (6 * n + 3)
      have h2 : (_z1 2).val = 0 := by decide
      rw [h2, show 2 * n + 1 + (2 * n + 1) * 2 = 6 * n + 3 by omega, Nat.mod_self]; simp
  have hzc_step_inv : ∀ i : Fin 3, ((face M0)⁻¹ ^ (2 * n + 1)) (zc i) = zc (_z1⁻¹ i) := fun i => by
    apply (face M0 ^ (2 * n + 1)).injective
    rw [inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hzc_step]
    simp
  have hzc_pow : ∀ (k i : Fin 3), (face M0 ^ ((2 * n + 1) * i.val)) (zc k) = zc ((_z1 ^ i.val) k) := fun k i => by
    fin_cases i
    · simp
    · change (face M0 ^ ((2 * n + 1) * 1)) (zc k) = zc ((_z1 ^ 1) k)
      rw [mul_one, pow_one, hzc_step]
    · change (face M0 ^ ((2 * n + 1) * 2)) (zc k) = zc ((_z1 ^ 2) k)
      rw [show (2 * n + 1) * 2 = (2 * n + 1) + (2 * n + 1) by omega, pow_add, Equiv.Perm.mul_apply,
        hzc_step, hzc_step, pow_two, Equiv.Perm.mul_apply]
  have hzc_pow_inv : ∀ (k i : Fin 3), ((face M0)⁻¹ ^ ((2 * n + 1) * i.val)) (zc k) = zc ((_z1⁻¹ ^ i.val) k) := fun k i => by
    fin_cases i
    · simp
    · change ((face M0)⁻¹ ^ ((2 * n + 1) * 1)) (zc k) = zc ((_z1⁻¹ ^ 1) k)
      rw [mul_one, pow_one, hzc_step_inv]
    · change ((face M0)⁻¹ ^ ((2 * n + 1) * 2)) (zc k) = zc ((_z1⁻¹ ^ 2) k)
      rw [show (2 * n + 1) * 2 = (2 * n + 1) + (2 * n + 1) by omega, pow_add, Equiv.Perm.mul_apply,
        hzc_step_inv, hzc_step_inv, pow_two, Equiv.Perm.mul_apply]
  have hstab_equiv : ∀ s : Equiv.Perm (Fin 3),
      s ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (_z4 • x0) ↔
      (_z4 * s⁻¹ * _z4) • x0 = x0 := fun s => by
    rw [MulAction.mem_stabilizer_iff]
    have htau2 : _z4 * _z4 = 1 := by decide
    constructor
    · intro h
      have h1 : (_z4 * s * _z4) • x0 = x0 := by
        rw [mul_smul, mul_smul, h, ← mul_smul, htau2, one_smul]
      have h2 := congrArg ((_z4 * s * _z4)⁻¹ • ·) h1
      rw [inv_smul_smul] at h2
      have hinv : (_z4 * s * _z4)⁻¹ = _z4 * s⁻¹ * _z4 := by
        rw [mul_inv_rev, mul_inv_rev, show _z4⁻¹ = _z4 by decide, mul_assoc]
      rw [hinv] at h2; exact h2.symm
    · intro h
      have h1 := congrArg ((_z4 * s⁻¹ * _z4)⁻¹ • ·) h
      rw [inv_smul_smul] at h1
      have hinv : (_z4 * s⁻¹ * _z4)⁻¹ = _z4 * s * _z4 := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, show _z4⁻¹ = _z4 by decide, mul_assoc]
      rw [hinv] at h1
      have h2 := congrArg (_z4 • ·) h1.symm
      rw [← mul_smul, ← mul_assoc, ← mul_assoc, htau2, one_mul, mul_smul] at h2
      exact h2
  obtain ⟨he1, he2, he3, he4, he5, he6⟩ := _z179 n
  have hmk_rot : _z16 n [n, n] x0.1 =
      Quotient.mk (_z9 [n, n, n]) ⟨rotateMap n M0, _z36 n [n, n] M0 hK⟩ := rfl
  have hmk_rot2 : _z16 n [n, n] (_z16 n [n, n] x0.1) =
      Quotient.mk (_z9 [n, n, n])
        ⟨rotateMap n (rotateMap n M0), _z36 n [n, n] _ (_z36 n [n, n] M0 hK)⟩ := rfl
  have hmk_ref : _z26 n n x0.1 =
      Quotient.mk (_z9 [n, n, n])
        ⟨reflectMap (2 * n + 1) M0, _z44 [n, n, n] (2 * n + 1) (sym_3 n n) M0 hK⟩ := rfl
  have hmk_ref_rot : _z26 n n (_z16 n [n, n] x0.1) =
      Quotient.mk (_z9 [n, n, n])
        ⟨reflectMap (2 * n + 1) (rotateMap n M0),
          _z44 [n, n, n] (2 * n + 1) (sym_3 n n) _ (_z36 n [n, n] M0 hK)⟩ := rfl
  have hmk_ref_rot2 : _z26 n n (_z16 n [n, n] (_z16 n [n, n] x0.1)) =
      Quotient.mk (_z9 [n, n, n])
        ⟨reflectMap (2 * n + 1) (rotateMap n (rotateMap n M0)),
          _z44 [n, n, n] (2 * n + 1) (sym_3 n n) _
            (_z36 n [n, n] _ (_z36 n [n, n] M0 hK))⟩ := rfl
  have hset_eq : {s : Equiv.Perm (Fin 3) | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)} =
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (_z4 • x0) : Set (Equiv.Perm (Fin 3))) := by
    ext s
    rw [Set.mem_setOf_eq, SetLike.mem_coe, hstab_equiv s]
    constructor
    · rintro ⟨h, hD, hcorn⟩
      obtain ⟨hf, ⟨ht, hsc⟩ | ⟨ht, hsc⟩⟩ := (_z244 hn hP0 h).mp hD
      · have hfc : ∀ d, h (face M0 d) = face M0 (h d) := fun d => by simp [face, hf, ht]
        have hout_h : ∀ d, d ∈ (PMap.toPMap M0).outside → h d ∈ (PMap.toPMap M0).outside := fun d hd => by
          rw [PMap.outside, mem_porbit] at hd ⊢
          exact hsc.symm.trans ((_z23 h (face M0) (face M0) hfc M0.root d).mp hd)
        have hhz : ∀ i : Fin 3, h (zc i) = zc (s i) := fun i => by
          have hmem : h (zc i) ∈ corners (s i) := by
            rw [← hcorn i]; exact Set.smul_mem_smul_set (by simp [corners, zc])
          rcases hmem with heq | heq
          · exact heq
          · exact absurd (heq ▸ hout_h (zc i) (hzc_out i)) (hzc_flip_not_out (s i))
        have hstep_s : ∀ i : Fin 3, s (_z1 i) = _z1 (s i) := fun i => hzc_inj (by
          rw [← hhz, ← hzc_step, _z30 h _ _ hfc, hhz, hzc_step])
        have hs_cases : s = 1 ∨ s = _z1 ∨ s = _z1 * _z1 := by
          have hfin : ∀ t : Equiv.Perm (Fin 3), (∀ i, t (_z1 i) = _z1 (t i)) →
              t = 1 ∨ t = _z1 ∨ t = _z1 * _z1 := by decide
          exact hfin s hstep_s
        rcases hs_cases with rfl | rfl | rfl
        · rw [show _z4 * (1 : Equiv.Perm (Fin 3))⁻¹ * _z4 = 1 by decide, one_smul]
        · rw [show _z4 * _z1⁻¹ * _z4 = _z1 by decide]
          apply Subtype.ext; change (d3SmulH3 n _z1 x0).1 = x0.1; rw [he2]
          change _z16 n [n, n] x0.1 = x0.1; rw [hmk_rot]
          exact (Quotient.sound (show MarkedIso M0 (rotateMap n M0) from ⟨h, hf, ht, by
            have := hhz 0
            have h0 : (_z1 0).val = 1 := by decide
            simpa [zc, h0, rotateMap, rerootMap] using this⟩)).symm
        · rw [show _z4 * (_z1 * _z1)⁻¹ * _z4 = _z1 * _z1 by decide]
          apply Subtype.ext; change (d3SmulH3 n (_z1 * _z1) x0).1 = x0.1; rw [he3]
          change _z16 n [n, n] (_z16 n [n, n] x0.1) = x0.1; rw [hmk_rot2]
          exact (Quotient.sound (show MarkedIso M0 (rotateMap n (rotateMap n M0)) from ⟨h, hf, ht, by
            have hroot2 : (rotateMap n (rotateMap n M0)).root = zc 2 := by
              change (face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root) = (face M0 ^ ((2 * n + 1) * 2)) M0.root
              calc (face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root)
                  = (face M0 ^ ((2 * n + 1) + (2 * n + 1))) M0.root := by simp only [pow_add, Equiv.Perm.mul_apply]
                _ = (face M0 ^ ((2 * n + 1) * 2)) M0.root := by congr 2; omega
            have hz0 : zc 0 = M0.root := by simp [zc]
            rw [hroot2, ← hz0]; convert hhz 0 using 2; decide⟩)).symm
      · have hfinv : M0.flip⁻¹ = M0.flip := by
          apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
        have hfc : ∀ d, (h.trans M0.flip) (face M0 d) = (face M0)⁻¹ ((h.trans M0.flip) d) := fun d => by
          change M0.flip (h (M0.turn (M0.flip d))) = (M0.turn * M0.flip)⁻¹ (M0.flip (h d))
          rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
        have hout_h : ∀ d, d ∈ (PMap.toPMap M0).outside → M0.flip (h d) ∈ (PMap.toPMap M0).outside := fun d hd => by
          rw [PMap.outside, mem_porbit] at hd ⊢
          have h1 := Equiv.Perm.sameCycle_inv.mp
            ((_z23 (h.trans M0.flip) (face M0) (face M0)⁻¹ hfc M0.root d).mp hd)
          exact hsc.symm.trans h1
        have hhz : ∀ i : Fin 3, h (zc i) = M0.flip (zc (s i)) := fun i => by
          have hmem : h (zc i) ∈ corners (s i) := by
            rw [← hcorn i]; exact Set.smul_mem_smul_set (by simp [corners, zc])
          rcases hmem with heq | heq
          · exfalso
            have h1 := hout_h (zc i) (hzc_out i)
            rw [heq] at h1
            exact hzc_flip_not_out (s i) h1
          · exact heq
        have hstep_s : ∀ i : Fin 3, s (_z1 i) = _z1⁻¹ (s i) := fun i => hzc_inj (by
          have h1 : M0.flip (h (zc (_z1 i))) = zc (s (_z1 i)) := by rw [hhz, hflip]
          rw [← h1, ← hzc_step]
          have h2 := _z30 (h.trans M0.flip) (face M0) (face M0)⁻¹ hfc (2 * n + 1) (zc i)
          change M0.flip (h ((face M0 ^ (2 * n + 1)) (zc i))) = ((face M0)⁻¹ ^ (2 * n + 1)) (M0.flip (h (zc i))) at h2
          rw [h2, hhz, hflip, hzc_step_inv])
        have hs_cases : s = _z4 ∨ s = _z4 * _z1 ∨ s = _z4 * (_z1 * _z1) := by
          have hfin : ∀ t : Equiv.Perm (Fin 3), (∀ i, t (_z1 i) = _z1⁻¹ (t i)) →
              t = _z4 ∨ t = _z4 * _z1 ∨ t = _z4 * (_z1 * _z1) := by decide
          exact hfin s hstep_s
        rcases hs_cases with rfl | rfl | rfl
        · rw [show _z4 * _z4⁻¹ * _z4 = _z4 by decide]
          apply Subtype.ext; change (d3SmulH3 n _z4 x0).1 = x0.1; rw [he4]
          change _z26 n n x0.1 = x0.1; rw [hmk_ref]
          exact (Quotient.sound (show MarkedIso M0 (reflectMap (2 * n + 1) M0) from ⟨h, hf, ht, by
            have := hhz 0; have h0 : (_z4 0).val = 1 := by decide
            simpa [zc, h0, reflectMap] using this⟩)).symm
        · rw [show _z4 * (_z4 * _z1)⁻¹ * _z4 =
              _z4 * (_z1 * _z1) by decide]
          apply Subtype.ext; change (d3SmulH3 n _ x0).1 = x0.1; rw [he6]
          change _z26 n n (_z16 n [n, n] (_z16 n [n, n] x0.1)) = x0.1; rw [hmk_ref_rot2]
          exact (Quotient.sound (show MarkedIso M0 (reflectMap (2 * n + 1) (rotateMap n (rotateMap n M0))) from ⟨h, hf, ht, by
            have hroot3 : (reflectMap (2 * n + 1) (rotateMap n (rotateMap n M0))).root = M0.flip (zc 0) := by
              change M0.flip ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root))) =
                M0.flip ((face M0 ^ 0) M0.root)
              congr 1
              calc (face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root))
                  = (face M0 ^ ((2 * n + 1) + ((2 * n + 1) + (2 * n + 1)))) M0.root := by
                      simp only [pow_add, Equiv.Perm.mul_apply]
                _ = (face M0 ^ (porbit (face M0) M0.root).card) M0.root := by congr 2; omega
                _ = M0.root := _z13 _ _
                _ = (face M0 ^ 0) M0.root := rfl
            have hz0 : zc 0 = M0.root := by simp [zc]
            rw [hroot3, ← hz0]; convert hhz 0 using 3; decide⟩)).symm
        · rw [show _z4 * (_z4 * (_z1 * _z1))⁻¹ * _z4 =
              _z4 * _z1 by decide]
          apply Subtype.ext; change (d3SmulH3 n _ x0).1 = x0.1; rw [he5]
          change _z26 n n (_z16 n [n, n] x0.1) = x0.1; rw [hmk_ref_rot]
          exact (Quotient.sound (show MarkedIso M0 (reflectMap (2 * n + 1) (rotateMap n M0)) from ⟨h, hf, ht, by
            have hroot3 : (reflectMap (2 * n + 1) (rotateMap n M0)).root = M0.flip (zc 2) := by
              change M0.flip ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root)) =
                M0.flip ((face M0 ^ ((2 * n + 1) * 2)) M0.root)
              congr 1
              calc (face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root)
                  = (face M0 ^ ((2 * n + 1) + (2 * n + 1))) M0.root := by simp only [pow_add, Equiv.Perm.mul_apply]
                _ = (face M0 ^ ((2 * n + 1) * 2)) M0.root := by congr 2; omega
            have hz0 : zc 0 = M0.root := by simp [zc]
            rw [hroot3, ← hz0]; convert hhz 0 using 3; decide⟩)).symm
    · intro hfix
      have h6 : ∀ t : Equiv.Perm (Fin 3),
          t = 1 ∨ t = _z1 ∨ t = _z1 * _z1 ∨
          t = _z4 ∨ t = _z4 * _z1 ∨ t = _z4 * (_z1 * _z1) := by decide
      have hpair_op : ∀ (h : Equiv.Perm (Fin M0.size)) (t : Equiv.Perm (Fin 3)),
          (∀ z, h (M0.flip z) = M0.flip (h z)) → (∀ z, h (M0.turn z) = M0.turn (h z)) →
          (∀ i, h (zc i) = zc (t i)) → h ∈ D ∧ ∀ i, h • corners i = corners (t i) := fun h t hf ht hhz => by
        refine ⟨(_z244 hn hP0 h).mpr ⟨hf, Or.inl ⟨ht, ?_⟩⟩, fun i => ?_⟩
        · have h0 := hhz 0; simp only [zc, Fin.val_zero, mul_zero, pow_zero, Equiv.Perm.one_apply] at h0
          rw [h0]; exact (mem_porbit.mp (hzc_out (t 0))).symm
        · ext w; simp only [Set.mem_smul_set, corners, zc, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, rfl | rfl, rfl⟩
            · exact Or.inl (hhz i)
            · exact Or.inr (by rw [Equiv.Perm.smul_def, hf, hhz i])
          · rintro (rfl | rfl)
            · exact ⟨zc i, Or.inl rfl, hhz i⟩
            · exact ⟨M0.flip (zc i), Or.inr rfl, by rw [Equiv.Perm.smul_def, hf, hhz i]⟩
      have hpair_rev : ∀ (h : Equiv.Perm (Fin M0.size)) (t : Equiv.Perm (Fin 3)),
          (∀ z, h (M0.flip z) = M0.flip (h z)) → (∀ z, h (M0.turn z) = M0.turn⁻¹ (h z)) →
          (∀ i, h (zc i) = M0.flip (zc (t i))) → h ∈ D ∧ ∀ i, h • corners i = corners (t i) := fun h t hf ht hhz => by
        refine ⟨(_z244 hn hP0 h).mpr ⟨hf, Or.inr ⟨ht, ?_⟩⟩, fun i => ?_⟩
        · have h0 := hhz 0; simp only [zc, Fin.val_zero, mul_zero, pow_zero, Equiv.Perm.one_apply] at h0
          rw [h0, hflip]; exact (mem_porbit.mp (hzc_out (t 0))).symm
        · ext w; simp only [Set.mem_smul_set, corners, zc, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, rfl | rfl, rfl⟩
            · exact Or.inr (hhz i)
            · exact Or.inl (by rw [Equiv.Perm.smul_def, hf, hhz i, hflip])
          · rintro (rfl | rfl)
            · exact ⟨M0.flip (zc i), Or.inr rfl, by rw [Equiv.Perm.smul_def, hf, hhz i, hflip]⟩
            · exact ⟨zc i, Or.inl rfl, hhz i⟩
      rcases h6 s with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, hpair_op 1 1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
      · rw [show _z4 * _z1⁻¹ * _z4 = _z1 by decide] at hfix
        have hq : x0.1 = _z16 n [n, n] x0.1 := by
          have hv := congrArg Subtype.val hfix; change (d3SmulH3 n _z1 x0).1 = x0.1 at hv
          rw [he2] at hv; exact hv.symm
        rw [hmk_rot] at hq
        rcases Quotient.exact hq with ⟨h, hf, ht, hr⟩
        have hfc : ∀ d, h (face M0 d) = face M0 (h d) := fun d => by simp [face, hf, ht]
        have hr1 : h M0.root = zc 1 := by
          rw [hr]; change (face M0 ^ (2 * n + 1)) M0.root = (face M0 ^ ((2 * n + 1) * 1)) M0.root; rw [mul_one]
        refine ⟨h, hpair_op h _z1 hf ht fun i => ?_⟩
        change h ((face M0 ^ ((2 * n + 1) * i.val)) M0.root) = zc (_z1 i)
        rw [_z30 h _ _ hfc, hr1, hzc_pow]
        congr 1; fin_cases i <;> decide
      · rw [show _z4 * (_z1 * _z1)⁻¹ * _z4 = _z1 * _z1 by decide] at hfix
        have hq : x0.1 = _z16 n [n, n] (_z16 n [n, n] x0.1) := by
          have hv := congrArg Subtype.val hfix; change (d3SmulH3 n _ x0).1 = x0.1 at hv
          rw [he3] at hv; exact hv.symm
        rw [hmk_rot2] at hq
        rcases Quotient.exact hq with ⟨h, hf, ht, hr⟩
        have hfc : ∀ d, h (face M0 d) = face M0 (h d) := fun d => by simp [face, hf, ht]
        have hr2 : h M0.root = zc 2 := by
          rw [hr]; change (face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root) = (face M0 ^ ((2 * n + 1) * 2)) M0.root
          rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
        refine ⟨h, hpair_op h (_z1 * _z1) hf ht fun i => ?_⟩
        change h ((face M0 ^ ((2 * n + 1) * i.val)) M0.root) = zc ((_z1 * _z1) i)
        rw [_z30 h _ _ hfc, hr2, hzc_pow]
        congr 1; fin_cases i <;> decide
      · rw [show _z4 * _z4⁻¹ * _z4 = _z4 by decide] at hfix
        have hq : x0.1 = _z26 n n x0.1 := by
          have hv := congrArg Subtype.val hfix; change (d3SmulH3 n _ x0).1 = x0.1 at hv
          rw [he4] at hv; exact hv.symm
        rw [hmk_ref] at hq
        rcases Quotient.exact hq with ⟨h, hf, ht, hr⟩
        have hfinv : M0.flip⁻¹ = M0.flip := by
          apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
        have hfc : ∀ d, (h.trans M0.flip) (face M0 d) = (face M0)⁻¹ ((h.trans M0.flip) d) := fun d => by
          change M0.flip (h (M0.turn (M0.flip d))) = (M0.turn * M0.flip)⁻¹ (M0.flip (h d))
          rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
        have hr1 : M0.flip (h M0.root) = zc 1 := by
          rw [hr, reflectMap_root, hflip]; change (face M0 ^ (2 * n + 1)) M0.root = (face M0 ^ ((2 * n + 1) * 1)) M0.root; rw [mul_one]
        refine ⟨h, hpair_rev h _z4 hf ht fun i => ?_⟩
        have h2 := _z30 (h.trans M0.flip) (face M0) (face M0)⁻¹ hfc ((2 * n + 1) * i.val) M0.root
        change M0.flip (h (zc i)) = ((face M0)⁻¹ ^ ((2 * n + 1) * i.val)) (M0.flip (h M0.root)) at h2
        rw [hr1, hzc_pow_inv] at h2
        apply M0.flip.injective; rw [h2, hflip]
        congr 1; fin_cases i <;> decide
      · rw [show _z4 * (_z4 * _z1)⁻¹ * _z4 =
            _z4 * (_z1 * _z1) by decide] at hfix
        have hq : x0.1 = _z26 n n (_z16 n [n, n] (_z16 n [n, n] x0.1)) := by
          have hv := congrArg Subtype.val hfix; change (d3SmulH3 n _ x0).1 = x0.1 at hv
          rw [he6] at hv; exact hv.symm
        rw [hmk_ref_rot2] at hq
        rcases Quotient.exact hq with ⟨h, hf, ht, hr⟩
        have hfinv : M0.flip⁻¹ = M0.flip := by
          apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
        have hfc : ∀ d, (h.trans M0.flip) (face M0 d) = (face M0)⁻¹ ((h.trans M0.flip) d) := fun d => by
          change M0.flip (h (M0.turn (M0.flip d))) = (M0.turn * M0.flip)⁻¹ (M0.flip (h d))
          rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
        have hr0 : M0.flip (h M0.root) = zc 0 := by
          rw [hr]; change M0.flip (M0.flip ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root)))) = zc 0
          rw [hflip, ← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add,
            show (2 * n + 1) + (2 * n + 1) + (2 * n + 1) = (porbit (face M0) M0.root).card by omega,
            _z13]; simp [zc]
        refine ⟨h, hpair_rev h (_z4 * _z1) hf ht fun i => ?_⟩
        have h2 := _z30 (h.trans M0.flip) (face M0) (face M0)⁻¹ hfc ((2 * n + 1) * i.val) M0.root
        change M0.flip (h (zc i)) = ((face M0)⁻¹ ^ ((2 * n + 1) * i.val)) (M0.flip (h M0.root)) at h2
        rw [hr0, hzc_pow_inv] at h2
        apply M0.flip.injective; rw [h2, hflip]
        congr 1; fin_cases i <;> decide
      · rw [show _z4 * (_z4 * (_z1 * _z1))⁻¹ * _z4 =
            _z4 * _z1 by decide] at hfix
        have hq : x0.1 = _z26 n n (_z16 n [n, n] x0.1) := by
          have hv := congrArg Subtype.val hfix; change (d3SmulH3 n _ x0).1 = x0.1 at hv
          rw [he5] at hv; exact hv.symm
        rw [hmk_ref_rot] at hq
        rcases Quotient.exact hq with ⟨h, hf, ht, hr⟩
        have hfinv : M0.flip⁻¹ = M0.flip := by
          apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
        have hfc : ∀ d, (h.trans M0.flip) (face M0 d) = (face M0)⁻¹ ((h.trans M0.flip) d) := fun d => by
          change M0.flip (h (M0.turn (M0.flip d))) = (M0.turn * M0.flip)⁻¹ (M0.flip (h d))
          rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
        have hr2 : M0.flip (h M0.root) = zc 2 := by
          rw [hr]; change M0.flip (M0.flip ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root))) = zc 2
          rw [hflip, ← Equiv.Perm.mul_apply, ← pow_add]; simp only [zc]; congr 2; omega
        refine ⟨h, hpair_rev h (_z4 * (_z1 * _z1)) hf ht fun i => ?_⟩
        have h2 := _z30 (h.trans M0.flip) (face M0) (face M0)⁻¹ hfc ((2 * n + 1) * i.val) M0.root
        change M0.flip (h (zc i)) = ((face M0)⁻¹ ^ ((2 * n + 1) * i.val)) (M0.flip (h M0.root)) at h2
        rw [hr2, hzc_pow_inv] at h2
        apply M0.flip.injective; rw [h2, hflip]
        congr 1; fin_cases i <;> decide
  rw [hset_eq, Subgroup.closure_eq]
private def toNP88 (M : OMA.S_oeis_a197988.MapData) : MapData :=
  ⟨M.size, M.flip, M.turn, M.root⟩
private def ofNP88 (M : MapData) : OMA.S_oeis_a197988.MapData :=
  ⟨M.size, M.flip, M.turn, M.root⟩
private lemma _z76 (n : ℕ) :
    OMA.S_oeis_a197988.boundary n = _z0 [n, n, n] := by
  simp only [OMA.S_oeis_a197988.boundary, OMA.S_oeis_a197988.side,
    _z0, side, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
private noncomputable def S88_classes_equiv_NP (n : ℕ) :
    OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n) ≃
      Classes (_z0 [n, n, n]) where
  toFun := Quot.lift
    (fun P => Quot.mk _ ⟨toNP88 P.val, _z76 n ▸ P.property⟩)
    (fun _ _ h => Quot.sound h)
  invFun := Quot.lift
    (fun P => Quot.mk _ ⟨ofNP88 P.val, (_z76 n).symm ▸ P.property⟩)
    (fun _ _ h => Quot.sound h)
  left_inv q := by rcases Quot.exists_rep q with ⟨P, rfl⟩; rfl
  right_inv q := by rcases Quot.exists_rep q with ⟨P, rfl⟩; rfl
end NanoPatch

namespace A197988Arith

/-- Two-pentagon count on `[a, b, a+b, a+b]` (hypothesis H4). -/
private def F (a b : ℕ) : ℕ := ((a + b) ^ 2 + 2 * a * b + 3 * (a + b) + 3) / 6

/-- `S1 n = Σ_{j<n} F j (n-j)` (one third of the single-position sum). -/
private def S (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, F j (n - j)

end A197988Arith

namespace A197988GFD
open PowerSeries

/-- The reflection count `r n = n - [3 ∣ n] + [2 ∣ n] (n - 1)` (as an integer). -/
private def rZ (n : ℕ) : ℤ := (n : ℤ) - (if n % 3 = 0 then 1 else 0) + (if n % 2 = 0 then (n : ℤ) - 1 else 0)

/-- Natural-number version used in the series; `rN 0 = 0`. -/
private def rN (n : ℕ) : ℕ := if n = 0 then 0 else n - (if n % 3 = 0 then 1 else 0) + (if n % 2 = 0 then n - 1 else 0)

lemma rN_eq (n : ℕ) (hn : n ≠ 0) : (rN n : ℤ) = rZ n := by
  unfold rN rZ
  rw [if_neg hn]
  split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ n by omega)] <;> ring_nf <;> omega

lemma rZ6 (n : ℕ) : rZ (n + 6) = rZ n + 6 + (if n % 2 = 0 then 6 else 0) := by
  unfold rZ
  rw [show (n + 6) % 3 = n % 3 by omega, show (n + 6) % 2 = n % 2 by omega]
  split_ifs <;> push_cast <;> ring

lemma rec7 (j : ℕ) :
    rZ (j + 7) + rZ (j + 6) - rZ (j + 5) - 2 * rZ (j + 4) - rZ (j + 3) + rZ (j + 2) + rZ (j + 1) = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases (show j < 6 ∨ 6 ≤ j by omega) with h | h
    · interval_cases j <;> decide
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 6 := ⟨j - 6, by omega⟩
      have hi := ih i (by omega)
      rw [show i + 6 + 7 = (i + 7) + 6 by ring, show i + 6 + 6 = (i + 6) + 6 by ring,
        show i + 6 + 5 = (i + 5) + 6 by ring, show i + 6 + 4 = (i + 4) + 6 by ring,
        show i + 6 + 3 = (i + 3) + 6 by ring, show i + 6 + 2 = (i + 2) + 6 by ring,
        show i + 6 + 1 = (i + 1) + 6 by ring]
      rw [rZ6 (i + 1), rZ6 (i + 2), rZ6 (i + 3), rZ6 (i + 4), rZ6 (i + 5), rZ6 (i + 6), rZ6 (i + 7)]
      rcases Nat.mod_two_eq_zero_or_one i with hp | hp
      · rw [if_neg (show ¬ (i + 7) % 2 = 0 by omega), if_pos (show (i + 6) % 2 = 0 by omega), if_neg (show ¬ (i + 5) % 2 = 0 by omega), if_pos (show (i + 4) % 2 = 0 by omega), if_neg (show ¬ (i + 3) % 2 = 0 by omega), if_pos (show (i + 2) % 2 = 0 by omega), if_neg (show ¬ (i + 1) % 2 = 0 by omega)]; linarith
      · rw [if_pos (show (i + 7) % 2 = 0 by omega), if_neg (show ¬ (i + 6) % 2 = 0 by omega), if_pos (show (i + 5) % 2 = 0 by omega), if_neg (show ¬ (i + 4) % 2 = 0 by omega), if_pos (show (i + 3) % 2 = 0 by omega), if_neg (show ¬ (i + 2) % 2 = 0 by omega), if_pos (show (i + 1) % 2 = 0 by omega)]; linarith

theorem series_r :
    (PowerSeries.mk fun n : ℕ => if n = 0 then 0 else ((rN n : ℕ) : ℚ)) *
      ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X + X ^ 2)) =
      X * (2 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 4 * X + 1) := by
  set f : PowerSeries ℚ := PowerSeries.mk fun n : ℕ => if n = 0 then 0 else ((rN n : ℕ) : ℚ)
  have hf : ∀ k, coeff k f = if k = 0 then 0 else (rZ k : ℚ) := by
    intro k; simp only [f, coeff_mk]
    split_ifs with h
    · rfl
    · have := rN_eq k h; exact_mod_cast this
  have hP : ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X + X ^ 2) : PowerSeries ℚ) =
      1 + X - X ^ 2 - 2 * X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6 := by ring
  rw [hP]
  ext k
  have hX : ∀ i, coeff k (f * X ^ i) = if i ≤ k then (if k - i = 0 then 0 else (rZ (k - i) : ℚ)) else 0 := by
    intro i; rw [coeff_mul_X_pow']; split_ifs <;> simp [hf, *]
  have expand : f * (1 + X - X ^ 2 - 2 * X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6) +
      (f * X ^ 2 + 2 • (f * X ^ 3) + f * X ^ 4) =
      f * X ^ 0 + f * X ^ 1 + f * X ^ 5 + f * X ^ 6 := by
    simp only [nsmul_eq_mul]; push_cast; ring
  have rhs : (X * (2 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 4 * X + 1) : PowerSeries ℚ) =
      2 • X ^ 6 + 3 • X ^ 5 + 4 • X ^ 4 + 4 • X ^ 3 + 4 • X ^ 2 + X ^ 1 := by
    simp only [nsmul_eq_mul]; push_cast; ring
  rw [rhs]
  have key := congrArg (coeff k) expand
  simp only [map_add, map_nsmul, hX] at key
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at key
  simp only [map_add, map_nsmul, coeff_X_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rcases (show k < 7 ∨ 7 ≤ k by omega) with hk | hk
  · interval_cases k <;> simp [rZ] at key ⊢ <;> norm_num at key ⊢ <;> linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
    have r := rec7 j
    have rq : (rZ (j + 7) : ℚ) + rZ (j + 6) - rZ (j + 5) - 2 * rZ (j + 4) - rZ (j + 3) + rZ (j + 2)
        + rZ (j + 1) = 0 := by exact_mod_cast r
    simp only [show ∀ i, i ≤ 6 → i ≤ j + 7 from fun i hi => by omega, if_true,
      show j + 7 - 0 = j + 7 by omega, show j + 7 - 1 = j + 6 by omega, show j + 7 - 2 = j + 5 by omega,
      show j + 7 - 3 = j + 4 by omega, show j + 7 - 4 = j + 3 by omega, show j + 7 - 5 = j + 2 by omega,
      show j + 7 - 6 = j + 1 by omega] at key
    simp only [show j + 7 ≠ 6 by omega, show j + 7 ≠ 5 by omega, show j + 7 ≠ 4 by omega,
      show j + 7 ≠ 3 by omega, show j + 7 ≠ 2 by omega, show j + 7 ≠ 1 by omega, if_false]
    simp only [le_refl, show (1:ℕ) ≤ j + 7 by omega, show (2:ℕ) ≤ j + 7 by omega,
      show (3:ℕ) ≤ j + 7 by omega, show (4:ℕ) ≤ j + 7 by omega, show (5:ℕ) ≤ j + 7 by omega,
      show (0:ℕ) ≤ j + 7 by omega, show (6:ℕ) ≤ j + 7 by omega, if_true,
      show j + 7 ≠ 0 by omega, show j + 6 ≠ 0 by omega, show j + 5 ≠ 0 by omega,
      show j + 4 ≠ 0 by omega, show j + 3 ≠ 0 by omega, show j + 2 ≠ 0 by omega,
      show j + 1 ≠ 0 by omega, if_false] at key
    linarith

end A197988GFD

namespace NanoPatch
open scoped Pointwise
private noncomputable def cornerSym (n : ℕ) (c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) :
    Subgroup (Equiv.Perm (Fin 3)) := by
  classical
  let M := c.out.val
  let d := if h : ∃ z ∈ OMA.S_oeis_a197988.outside M, OMA.S_oeis_a197988.boundaryWord M z = OMA.S_oeis_a197988.boundary n ∨
      OMA.S_oeis_a197988.boundaryWord M z = (OMA.S_oeis_a197988.boundary n).reverse then Classical.choose h else M.root
  let corners (i : Fin 3) : Set (Fin M.size) :=
    let j := (2 * n + 1) * i.val
    let k := if OMA.S_oeis_a197988.boundaryWord M d = OMA.S_oeis_a197988.boundary n then j else (OMA.S_oeis_a197988.boundary n).length - 2 - j
    let z := (OMA.S_oeis_a197988.face M ^ k) d
    {z, M.flip z}
  let D : Subgroup (Equiv.Perm (Fin M.size)) :=
    Subgroup.centralizer {M.flip} ⊓
    (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn, M.turn⁻¹} : Set _)).comap
      (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
    MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ OMA.S_oeis_a197988.outside M ∨ M.flip z ∈ OMA.S_oeis_a197988.outside M}
  exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}

theorem sigma_fixed (n : ℕ) (hn : 0 < n) (g : Equiv.Perm (Fin 3)) :
    letI : MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) := action3H3 n
    Nonempty ((Σ c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n),
      MulAction.fixedBy (Equiv.Perm (Fin 3) ⧸ cornerSym n c) g) ≃
        MulAction.fixedBy (MarkedRim3PentN n) g) := by
  classical
  letI : MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) := action3H3 n
  let symm (c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ OMA.S_oeis_a197988.outside M, OMA.S_oeis_a197988.boundaryWord M z = OMA.S_oeis_a197988.boundary n ∨
        OMA.S_oeis_a197988.boundaryWord M z = (OMA.S_oeis_a197988.boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2 * n + 1) * i.val
      let k := if OMA.S_oeis_a197988.boundaryWord M d = OMA.S_oeis_a197988.boundary n then j else (OMA.S_oeis_a197988.boundary n).length - 2 - j
      let z := (OMA.S_oeis_a197988.face M ^ k) d
      {z, M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn, M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ OMA.S_oeis_a197988.outside M ∨ M.flip z ∈ OMA.S_oeis_a197988.outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let eC : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n) ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) :=
    (S88_classes_equiv_NP n).trans (classesEquivOrbits3H3 n hn)
  have hstab : ∀ c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n),
      ∃ x : MarkedRim3PentN n, eC c = Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) x ∧
        symm c = MulAction.stabilizer (Equiv.Perm (Fin 3)) x := by
    intro c
    let M : MapData := toNP88 c.out.val
    have hM_patch : IsPatch (_z0 [n, n, n]) M :=
      _z76 n ▸ c.out.property
    have hbase := (PMap._z91 _ M).mp hM_patch
    have hflip : ∀ z, M.flip (M.flip z) = z := fun z => (hbase.1.1 z).1
    have hex_d : ∃ z ∈ OMA.S_oeis_a197988.outside c.out.val,
        OMA.S_oeis_a197988.boundaryWord c.out.val z = OMA.S_oeis_a197988.boundary n ∨
        OMA.S_oeis_a197988.boundaryWord c.out.val z = (OMA.S_oeis_a197988.boundary n).reverse :=
      c.out.property.2.2.2.2.2.2.2.2.2.2.2.2
    let d : Fin M.size := Classical.choose hex_d
    have hd_spec := Classical.choose_spec hex_d
    have hd_out : d ∈ (PMap.toPMap M).outside := by
      rw [PMap._z31]; exact hd_spec.1
    obtain ⟨k0, _, hk0⟩ := (_z42 (face M) M.root).exists_pow_eq (_z11 _ _) hd_out
    have hsymm_eq : symm c = Subgroup.closure {s : Equiv.Perm (Fin 3) |
        ∃ h ∈ (Subgroup.centralizer ({M.flip} : Set (Equiv.Perm (Fin M.size))) ⊓
          (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn, M.turn⁻¹} : Set _)).comap
            (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
          MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}),
        ∀ i : Fin 3,
          let j := (2 * n + 1) * i.val
          let k := if boundaryWord M d = _z0 [n, n, n] then j else (_z0 [n, n, n]).length - 2 - j
          let z := (face M ^ k) d
          let cs : Set (Fin M.size) := {z, M.flip z}
          h • cs =
            (let j' := (2 * n + 1) * (s i).val
             let k' := if boundaryWord M d = _z0 [n, n, n] then j' else (_z0 [n, n, n]).length - 2 - j'
             let z' := (face M ^ k') d
             {z', M.flip z'})} := by
      dsimp only [symm]
      rw [dif_pos hex_d]
      have hlen : (OMA.S_oeis_a197988.boundary n).length = (_z0 [n, n, n]).length :=
        congrArg List.length (_z76 n)
      congr 1; ext s
      simp only [Set.mem_setOf_eq]
      exact exists_congr fun h => and_congr Iff.rfl (forall_congr' fun i => by
        by_cases hdir' : boundaryWord M d = _z0 [n, n, n]
        · have hdir1 : OMA.S_oeis_a197988.boundaryWord c.out.val (Classical.choose hex_d) =
              OMA.S_oeis_a197988.boundary n := hdir'.trans (_z76 n).symm
          erw [if_pos hdir1, if_pos hdir1, if_pos hdir', if_pos hdir']
          rfl
        · have hdir1 : OMA.S_oeis_a197988.boundaryWord c.out.val (Classical.choose hex_d) ≠
              OMA.S_oeis_a197988.boundary n := fun h => hdir' (h.trans (_z76 n))
          erw [if_neg hdir1, if_neg hdir1, if_neg hdir', if_neg hdir', hlen]
          rfl)
    have heC_of_iso : ∀ (x0 : MarkedRim3PentN n), _z54 x0.1.out.val M →
        eC c = Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) (_z4 • x0) := by
      intro x0 hiso
      have hsc : eC c = Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) x0 := by
        apply (classesEquivOrbits3H3 n hn).symm.injective
        have hleft : (classesEquivOrbits3H3 n hn).symm (eC c) = S88_classes_equiv_NP n c :=
          (classesEquivOrbits3H3 n hn).symm_apply_apply _
        rw [hleft]
        have hc_eq : S88_classes_equiv_NP n c =
            (Quot.mk (fun P Q : {M : MapData // IsPatch (_z0 [n, n, n]) M} => _z54 P.val Q.val)
              ⟨M, hM_patch⟩) := by
          have hc1 : c = Quot.mk _ c.out := (Quot.out_eq c).symm
          conv_lhs => rw [hc1]
          rfl
        rw [hc_eq]
        have hrhs : (classesEquivOrbits3H3 n hn).symm
            (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) x0) =
            (Quot.mk (fun P Q : {M : MapData // IsPatch (_z0 [n, n, n]) M} => _z54 P.val Q.val)
              ⟨x0.1.out.val, _z33 n x0.1 x0.2⟩) := by
          dsimp only [classesEquivOrbits3H3]; rfl
        rw [hrhs]
        exact Quot.sound (_z260 (_z33 n x0.1 x0.2) hM_patch hiso)
      rw [hsc]
      exact Quotient.sound ⟨_z4⁻¹, inv_smul_smul _z4 x0⟩
    by_cases hdir : boundaryWord M d = _z0 [n, n, n]
    · set M0 := rerootMap k0 M
      have hM0_K : IsKPatch [n, n, n] M0 := by
        refine ⟨_z69 k0 M hbase.1, ?_⟩
        change (PMap.toPMap M0).bdyWord ((face M ^ k0) M.root) = _z0 [n, n, n]
        have hout := _z52 k0 M
        have hbw : (PMap.toPMap M0).bdyWord d = (PMap.toPMap M).bdyWord d := by
          show (List.range (PMap.toPMap M0).outside.card).map _ = (List.range (PMap.toPMap M).outside.card).map _
          rw [hout]; rfl
        rw [hk0, hbw, PMap._z215, hdir]
      have hM0_rim : HasRimPent M0 := by
        rw [← PMap._z29]
        have hout := _z52 k0 M
        have hin : (PMap.toPMap M0).inside = (PMap.toPMap M).inside := by
          show (porbits (face M0)).erase (PMap.toPMap M0).outside = (porbits (face M)).erase (PMap.toPMap M).outside
          rw [hout]; rfl
        rcases hbase.2.2.1 with ⟨e, he, F, hF, h5, hfe⟩
        exact ⟨e, hout.symm ▸ he, F, hin.symm ▸ hF, h5, hfe⟩
      let x0 : MarkedRim3PentN n := ⟨Quotient.mk (_z9 [n, n, n]) ⟨M0, hM0_K⟩, hM0_rim⟩
      refine ⟨_z4 • x0, ?_, ?_⟩
      · apply heC_of_iso x0
        rcases Quotient.exact (Quotient.out_eq x0.1) with ⟨h, hf, ht, hr⟩
        refine ⟨h, hf, Or.inl ⟨ht, ?_⟩⟩
        have hhr : h x0.1.out.val.root = (face M ^ k0) M.root := hr
        rw [hhr]; exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
      · rw [hsymm_eq, ← _z191 hn hM0_K hM0_rim]
        have hout_eq : outside M0 = outside M := by
          rw [← PMap._z31, ← PMap._z31]; exact _z52 k0 M
        congr 1; ext s
        simp only [Set.mem_setOf_eq]
        exact exists_congr fun h => and_congr (by rw [hout_eq]) (forall_congr' fun i => by
          simp only [if_pos hdir]; dsimp only [M0, rerootMap]; rw [hk0]; rfl)
    · have hrev : boundaryWord M d = (_z0 [n, n, n]).reverse := by
        have h2 : boundaryWord M d = _z0 [n, n, n] ∨
            boundaryWord M d = (_z0 [n, n, n]).reverse := by
          rw [← _z76 n]; exact hd_spec.2
        exact h2.resolve_left hdir
      set M1 := rerootMap k0 M
      have hbase1 : (PMap.toPMap M1).IsBasePatch := _z69 k0 M hbase.1
      have hout1 : (PMap.toPMap M1).outside = (PMap.toPMap M).outside := _z52 k0 M
      have hbw1 : (PMap.toPMap M1).bdyWord M1.root = (_z0 [n, n, n]).reverse := by
        have hbw : (PMap.toPMap M1).bdyWord d = (PMap.toPMap M).bdyWord d := by
          show (List.range (PMap.toPMap M1).outside.card).map _ = (List.range (PMap.toPMap M).outside.card).map _
          rw [hout1]; rfl
        change (PMap.toPMap M1).bdyWord ((face M ^ k0) M.root) = _; rw [hk0, hbw, PMap._z215, hrev]
      set L := (_z0 [n, n, n]).length
      have hLval : L = 6 * n + 3 := by
        dsimp only [L]; rw [PMap._z10]; simp; omega
      have hLcard : (PMap.toPMap M1).outside.card = L := by
        simpa [PMap.bdyWord] using congrArg List.length hbw1
      set M0 := reflectMap (L - 2) M1
      have hM0_K : IsKPatch [n, n, n] M0 := by
        refine ⟨_z112 (L - 2) M1 hbase1, List.ext_getElem ?_ fun m hm1 hm2 => ?_⟩
        · simp only [PMap.bdyWord, List.length_map, List.length_range]
          rw [_z103 (L - 2) M1 hflip]; exact hLcard
        · simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
          have hmL : m < (PMap.toPMap M1).outside.card := by omega
          rw [_z85 (L - 2) M1 hbase1 m hmL]
          have hmod : (L - 2 + (PMap.toPMap M1).outside.card + 1 - m) % (PMap.toPMap M1).outside.card = L - 1 - m := by
            rw [hLcard, show L - 2 + L + 1 - m = (L - 1 - m) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hget := congrArg (fun l => l[L - 1 - m]?) hbw1
          have hlt_m1 : L - 1 - m < (PMap.toPMap M1).outside.card := by omega
          simp only [PMap.bdyWord, List.getElem?_map, List.getElem?_range hlt_m1, Option.map_some] at hget
          have hlt_rev : L - 1 - m < (_z0 [n, n, n]).reverse.length := by
            rw [List.length_reverse]; omega
          rw [List.getElem?_eq_getElem hlt_rev] at hget
          have hd1 := Option.some.inj hget
          change (PMap.toPMap M1).deg (((PMap.toPMap M1).face ^ (L - 1 - m)) M1.root) = _
          rw [hd1, List.getElem_reverse]; congr 1; omega
      have hM0_rim : HasRimPent M0 := by
        rw [← PMap._z29]
        apply _z141 (L - 2) M1 hbase1
        have hin : (PMap.toPMap M1).inside = (PMap.toPMap M).inside := by
          show (porbits (face M1)).erase (PMap.toPMap M1).outside = (porbits (face M)).erase (PMap.toPMap M).outside
          rw [hout1]; rfl
        rcases hbase.2.2.1 with ⟨e, he, F, hF, h5, hfe⟩
        exact ⟨e, hout1.symm ▸ he, F, hin.symm ▸ hF, h5, hfe⟩
      let x0 : MarkedRim3PentN n := ⟨Quotient.mk (_z9 [n, n, n]) ⟨M0, hM0_K⟩, hM0_rim⟩
      refine ⟨_z4 • x0, ?_, ?_⟩
      · apply heC_of_iso x0
        rcases Quotient.exact (Quotient.out_eq x0.1) with ⟨h, hf, ht, hr⟩
        refine ⟨h, hf, Or.inr ⟨fun z => by have := ht z; rw [reflectMap_turn] at this; exact this, ?_⟩⟩
        have hsc0 : (face M).SameCycle (M.flip M0.root) M.root := by
          change (face M).SameCycle (M.flip (M.flip ((face M ^ (L - 2)) ((face M ^ k0) M.root)))) M.root
          rw [hflip, ← Equiv.Perm.mul_apply, ← pow_add]
          exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
        rw [hr]; exact hsc0
      · rw [hsymm_eq, ← _z191 hn hM0_K hM0_rim]
        have hturn_set : ({M0.turn, M0.turn⁻¹} : Set (Equiv.Perm (Fin M.size))) = {M.turn, M.turn⁻¹} := by
          change ({M.turn⁻¹, (M.turn⁻¹)⁻¹} : Set _) = {M.turn, M.turn⁻¹}
          rw [inv_inv, Set.pair_comm]
        have hout_set : {z : Fin M.size | z ∈ outside M0 ∨ M0.flip z ∈ outside M0} =
            {z | z ∈ outside M ∨ M.flip z ∈ outside M} := by
          have hout_map := _z73 (L - 2) M1 hflip
          have hmem_iff : ∀ z, z ∈ outside M0 ↔ M.flip z ∈ outside M := fun z => by
            rw [← PMap._z31, ← PMap._z31, ← hout1, ← hout_map, Finset.mem_map]
            exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨u, hu, hfu⟩ => M.flip.injective hfu ▸ hu⟩
          ext z; simp only [Set.mem_setOf_eq, hmem_iff]
          exact ⟨fun h => h.elim Or.inr (fun hb => Or.inl (by change M.flip (M.flip z) ∈ outside M at hb; rwa [hflip] at hb)),
            fun h => h.elim (fun ha => Or.inr (by change M.flip (M.flip z) ∈ outside M; rwa [hflip])) Or.inl⟩
        have hcorn_eq : ∀ i : Fin 3,
            ({(face M ^ (L - 2 - (2 * n + 1) * i.val)) d,
              M.flip ((face M ^ (L - 2 - (2 * n + 1) * i.val)) d)} : Set (Fin M.size)) =
            {(face M0 ^ ((2 * n + 1) * i.val)) M0.root,
              M0.flip ((face M0 ^ ((2 * n + 1) * i.val)) M0.root)} := fun i => by
          have hhi : (2 * n + 1) * i.val ≤ L - 2 := by
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Fin.val_zero, Fin.val_one, Fin.val_two] <;> omega
          have hz_eq : (face M0 ^ ((2 * n + 1) * i.val)) M0.root =
              M.flip ((face M ^ (L - 2 - (2 * n + 1) * i.val)) d) := by
            apply M.flip.injective
            rw [_z67 (L - 2) _ M1 hflip, reflectMap_root, hflip, hflip]
            change ((face M)⁻¹ ^ ((2 * n + 1) * i.val)) ((face M ^ (L - 2)) ((face M ^ k0) M.root)) =
              (face M ^ (L - 2 - (2 * n + 1) * i.val)) d
            rw [hk0]
            conv_lhs => rw [← Nat.add_sub_of_le hhi]
            rw [pow_add, Equiv.Perm.mul_apply, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel,
              Equiv.Perm.one_apply]
          rw [hz_eq, reflectMap_flip (L - 2) M1, hflip, Set.pair_comm]
        congr 1; ext s
        simp only [Set.mem_setOf_eq]
        exact exists_congr fun h => and_congr (by rw [hturn_set, hout_set])
          (forall_congr' fun i => by simp only [if_neg hdir, hcorn_eq])
  exact ⟨orbit_sigma_fixedBy_equiv eC symm hstab g⟩

end NanoPatch


namespace NanoPatch
private class FlatHyp : Prop where
  flat : ∀ a b c d e f : ℕ, Finite (_z18 [a, b, c, d, e, f]) ∧
    Nat.card (_z18 [a, b, c, d, e, f]) = if a + b = d + e ∧ b + c = e + f then 1 else 0
end NanoPatch

namespace NanoPatch
namespace RimCount
variable [hF : FlatHyp]
include hF

lemma zeros_comm (pre post : List ℕ) (h : pre.sum = 0) :
    pre ++ 0 :: post = 0 :: (pre ++ post) := by
  induction pre with
  | nil => rfl
  | cons b pre ih =>
    simp only [List.sum_cons] at h
    have hb : b = 0 := by omega
    subst hb
    simp only [List.cons_append]
    rw [ih (by omega)]

lemma split (pre post : List ℕ) (a j : ℕ) (hj : j < a) :
    _z14 (pre ++ a :: post) (pre.sum + j) = pre ++ j :: (a - j) :: post := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.sum_nil, zero_add, _z14]
    by_cases h0 : j = 0
    · subst h0; simp
    · rw [if_neg h0, if_pos hj]
  | cons b pre ih =>
    simp only [List.cons_append, List.sum_cons, _z14]
    by_cases h0 : b + pre.sum + j = 0
    · rw [if_pos h0]
      have hb : b = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hb hj0
      rw [zeros_comm pre _ (by omega)]
      simp
    · rw [if_neg h0, if_neg (by omega)]
      rw [show b + pre.sum + j - b = pre.sum + j by omega, ih]

lemma length_z14 (L : List ℕ) (p : ℕ) (hp : p < L.sum) :
    (_z14 L p).length = L.length + 1 := by
  induction L generalizing p with
  | nil => simp at hp
  | cons a rest ih =>
    simp only [_z14]
    split_ifs with h0 hlt
    · simp
    · simp
    · simp only [List.sum_cons] at hp
      simp only [List.length_cons]
      rw [ih (p - a) (by omega)]

private noncomputable def minDecomp {α : Type*} (P : α → ℕ → Prop) (b : ℕ) :
    {x : α // ∃ q < b, P x q} ≃ Σ q : Fin b, {x : α // P x q.1 ∧ ∀ q' < q.1, ¬ P x q'} := by
  classical
  exact
  { toFun := fun x => ⟨⟨Nat.find x.2, (Nat.find_spec x.2).1⟩, x.1, (Nat.find_spec x.2).2,
      fun q' hq' hP => Nat.find_min x.2 hq' ⟨lt_trans hq' (Nat.find_spec x.2).1, hP⟩⟩
    invFun := fun y => ⟨y.2.1, y.1.1, y.1.2, y.2.2.1⟩
    left_inv := fun x => rfl
    right_inv := fun y => by
      apply Sigma.subtype_ext
      · apply Fin.ext
        change Nat.find _ = y.1.1
        rw [Nat.find_eq_iff]
        exact ⟨⟨y.1.2, y.2.2.1⟩, fun m hm h => y.2.2.2 m hm h.2⟩
      · rfl }

lemma card_min {α : Type*} (P : α → ℕ → Prop) (b : ℕ)
    (hfin : ∀ q, q < b → Finite {x : α // P x q ∧ ∀ q' < q, ¬ P x q'}) :
    Finite {x : α // ∃ q < b, P x q} ∧
    Nat.card {x : α // ∃ q < b, P x q} =
      ∑ q ∈ Finset.range b, Nat.card {x : α // P x q ∧ ∀ q' < q, ¬ P x q'} := by
  have hf : ∀ q : Fin b, Finite {x : α // P x q.1 ∧ ∀ q' < q.1, ¬ P x q'} :=
    fun q => hfin q.1 q.2
  refine ⟨Finite.of_equiv _ (minDecomp P b).symm, ?_⟩
  rw [Nat.card_congr (minDecomp P b), Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun q => Nat.card {x : α // P x q ∧ ∀ q' < q, ¬ P x q'}) b

lemma no_rim (L : List ℕ) (hk : 3 ≤ L.length ∧ L.length ≤ 5) (q : ℕ)
    (hE : IsEmpty (_z18 (_z14 L q))) (y : _z18 L) : ¬ RimAtH3 y q := by
  intro h
  exact hE.false (promListH3 L hk q h.1 ⟨y, h⟩).1

lemma l1_0 (n k j l : ℕ) (hk : k < n) :
    _z14 [n, n, n] (k) = [k, n - k, n, n] := by
  have h := split [] [n, n] n k hk
  rw [show List.sum ([] : List ℕ) + k = k by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l1_1 (n k j l : ℕ) (hk : k < n) :
    _z14 [n, n, n] (n + k) = [n, k, n - k, n] := by
  have h := split [n] [n] n k hk
  rw [show List.sum [n] + k = n + k by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l1_2 (n k j l : ℕ) (hk : k < n) :
    _z14 [n, n, n] (n + n + k) = [n, n, k, n - k] := by
  have h := split [n, n] [] n k hk
  rw [show List.sum [n, n] + k = n + n + k by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma r1_0 (n k j l : ℕ) (hk : k < n) :
    _z14 [k, n - k, n, n] (k) = [k, 0, n - k, n, n] := by
  have h := split [k] [n, n] (n - k) 0 (by omega)
  rw [show List.sum [k] + 0 = k by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma r1_1 (n k j l : ℕ) (hk : k < n) :
    _z14 [n, k, n - k, n] (n + k) = [n, k, 0, n - k, n] := by
  have h := split [n, k] [n] (n - k) 0 (by omega)
  rw [show List.sum [n, k] + 0 = n + k by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma r1_2 (n k j l : ℕ) (hk : k < n) :
    _z14 [n, n, k, n - k] (n + n + k) = [n, n, k, 0, n - k] := by
  have h := split [n, n, k] [] (n - k) 0 (by omega)
  rw [show List.sum [n, n, k] + 0 = n + n + k by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l2_00 (n k j l : ℕ) (hj : j < k) :
    _z14 [k, n - k, n, n] (j) = [j, k - j, n - k, n, n] := by
  have h := split [] [n - k, n, n] k j hj
  rw [show List.sum ([] : List ℕ) + j = j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l2_10 (n k j l : ℕ) (hj : j < n) :
    _z14 [n, k, n - k, n] (j) = [j, n - j, k, n - k, n] := by
  have h := split [] [k, n - k, n] n j hj
  rw [show List.sum ([] : List ℕ) + j = j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l2_11 (n k j l : ℕ) (hj : j < k) :
    _z14 [n, k, n - k, n] (n + j) = [n, j, k - j, n - k, n] := by
  have h := split [n] [n - k, n] k j hj
  rw [show List.sum [n] + j = n + j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l2_20 (n k j l : ℕ) (hj : j < n) :
    _z14 [n, n, k, n - k] (j) = [j, n - j, n, k, n - k] := by
  have h := split [] [n, k, n - k] n j hj
  rw [show List.sum ([] : List ℕ) + j = j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l2_21 (n k j l : ℕ) (hj : j < n) :
    _z14 [n, n, k, n - k] (n + j) = [n, j, n - j, k, n - k] := by
  have h := split [n] [k, n - k] n j hj
  rw [show List.sum [n] + j = n + j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l2_22 (n k j l : ℕ) (hj : j < k) :
    _z14 [n, n, k, n - k] (n + n + j) = [n, n, j, k - j, n - k] := by
  have h := split [n, n] [n - k] k j hj
  rw [show List.sum [n, n] + j = n + n + j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma r2_00 (n k j l : ℕ) (hj : j < k) :
    _z14 [j, k - j, n - k, n, n] (j) = [j, 0, k - j, n - k, n, n] := by
  have h := split [j] [n - k, n, n] (k - j) 0 (by omega)
  rw [show List.sum [j] + 0 = j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma r2_10 (n k j l : ℕ) (hj : j < n) :
    _z14 [j, n - j, k, n - k, n] (j) = [j, 0, n - j, k, n - k, n] := by
  have h := split [j] [k, n - k, n] (n - j) 0 (by omega)
  rw [show List.sum [j] + 0 = j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma r2_11 (n k j l : ℕ) (hj : j < k) :
    _z14 [n, j, k - j, n - k, n] (n + j) = [n, j, 0, k - j, n - k, n] := by
  have h := split [n, j] [n - k, n] (k - j) 0 (by omega)
  rw [show List.sum [n, j] + 0 = n + j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma r2_20 (n k j l : ℕ) (hj : j < n) :
    _z14 [j, n - j, n, k, n - k] (j) = [j, 0, n - j, n, k, n - k] := by
  have h := split [j] [n, k, n - k] (n - j) 0 (by omega)
  rw [show List.sum [j] + 0 = j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma r2_21 (n k j l : ℕ) (hj : j < n) :
    _z14 [n, j, n - j, k, n - k] (n + j) = [n, j, 0, n - j, k, n - k] := by
  have h := split [n, j] [k, n - k] (n - j) 0 (by omega)
  rw [show List.sum [n, j] + 0 = n + j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma r2_22 (n k j l : ℕ) (hj : j < k) :
    _z14 [n, n, j, k - j, n - k] (n + n + j) = [n, n, j, 0, k - j, n - k] := by
  have h := split [n, n, j] [n - k] (k - j) 0 (by omega)
  rw [show List.sum [n, n, j] + 0 = n + n + j by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l3_000 (n k j l : ℕ) (hl : l < j) :
    _z14 [j, k - j, n - k, n, n] (l) = [l, j - l, k - j, n - k, n, n] := by
  have h := split [] [k - j, n - k, n, n] j l hl
  rw [show List.sum ([] : List ℕ) + l = l by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l3_100 (n k j l : ℕ) (hl : l < j) :
    _z14 [j, n - j, k, n - k, n] (l) = [l, j - l, n - j, k, n - k, n] := by
  have h := split [] [n - j, k, n - k, n] j l hl
  rw [show List.sum ([] : List ℕ) + l = l by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l3_200 (n k j l : ℕ) (hl : l < j) :
    _z14 [j, n - j, n, k, n - k] (l) = [l, j - l, n - j, n, k, n - k] := by
  have h := split [] [n - j, n, k, n - k] j l hl
  rw [show List.sum ([] : List ℕ) + l = l by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l3_210 (n k j l : ℕ) (hl : l < n) :
    _z14 [n, j, n - j, k, n - k] (l) = [l, n - l, j, n - j, k, n - k] := by
  have h := split [] [j, n - j, k, n - k] n l hl
  rw [show List.sum ([] : List ℕ) + l = l by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

lemma l3_221 (n k j l : ℕ) (hl : l < n) :
    _z14 [n, n, j, k - j, n - k] (n + l) = [n, l, n - l, j, k - j, n - k] := by
  have h := split [n] [j, k - j, n - k] n l hl
  rw [show List.sum [n] + l = n + l by simp only [List.sum_cons, List.sum_nil]; omega] at h
  simpa using h

private def HypH5 : Prop := ∀ a b c d e : ℕ, Finite (_z18 [a, b, c, d, e]) ∧ Nat.card (_z18 [a, b, c, d, e]) =
      if c + d ≥ a ∧ d + e ≥ b ∧ e + a ≥ c ∧ a + b ≥ d ∧ b + c ≥ e then 1 else 0

lemma fin5 (H5 : HypH5) (L : List ℕ) (h : L.length = 5) : Finite (_z18 L) := by
  match L, h with
  | [a, b, c, d, e], _ => exact (H5 a b c d e).1

lemma empty5 (H5 : HypH5) (a b c d e : ℕ)
    (h : ¬ (c + d ≥ a ∧ d + e ≥ b ∧ e + a ≥ c ∧ a + b ≥ d ∧ b + c ≥ e)) :
    IsEmpty (_z18 [a, b, c, d, e]) := by
  obtain ⟨hf, hc⟩ := H5 a b c d e
  rw [if_neg h] at hc
  exact Finite.card_eq_zero_iff.mp hc

lemma empty6 (a b c d e f : ℕ) (h : ¬ (a + b = d + e ∧ b + c = e + f)) :
    IsEmpty (_z18 [a, b, c, d, e, f]) := by
  obtain ⟨hf, hc⟩ := FlatHyp.flat a b c d e f
  rw [if_neg h] at hc
  exact Finite.card_eq_zero_iff.mp hc

lemma side3 (n p : ℕ) (hp : p < n + n + n) :
    p < n ∨ (∃ k < n, p = n + k) ∨ (∃ k < n, p = n + n + k) := by
  by_cases h1 : p < n
  · exact Or.inl h1
  · by_cases h2 : p < n + n
    · exact Or.inr (Or.inl ⟨p - n, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨p - n - n, by omega, by omega⟩)

lemma lev2 (H5 : HypH5) (n p q : ℕ) (hp : p < n + n + n) (hq : q < p) :
    Finite (_z18 (_z14 (_z14 [n, n, n] p) q)) ∧
      IsEmpty (_z18 (_z14 (_z14 (_z14 [n, n, n] p) q) q)) := by
  have hs : [n, n, n].sum = n + n + n := by simp only [List.sum_cons, List.sum_nil]; omega
  have hl1 := length_z14 [n, n, n] p (by omega)
  have hl2 := length_z14 (_z14 [n, n, n] p) q (by rw [_z28 _ _ (by omega)]; omega)
  refine ⟨fin5 H5 _ (by rw [hl2, hl1]; rfl), ?_⟩
  rcases side3 n p hp with hk | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
  rcases side3 n q (by omega) with hj | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [l1_0 n p 0 0 hk, l2_00 n p q 0 hq, r2_00 n p q 0 hq]; exact empty6 _ _ _ _ _ _ (by omega)
  · omega
  · omega
  · rw [l1_1 n k 0 0 hk, l2_10 n k q 0 hj, r2_10 n k q 0 hj]; exact empty6 _ _ _ _ _ _ (by omega)
  · rw [l1_1 n k 0 0 hk, l2_11 n k j 0 (by omega), r2_11 n k j 0 (by omega)]
    exact empty6 _ _ _ _ _ _ (by omega)
  · omega
  · rw [l1_2 n k 0 0 hk, l2_20 n k q 0 hj, r2_20 n k q 0 hj]; exact empty6 _ _ _ _ _ _ (by omega)
  · rw [l1_2 n k 0 0 hk, l2_21 n k j 0 hj, r2_21 n k j 0 hj]; exact empty6 _ _ _ _ _ _ (by omega)
  · rw [l1_2 n k 0 0 hk, l2_22 n k j 0 (by omega), r2_22 n k j 0 (by omega)]
    exact empty6 _ _ _ _ _ _ (by omega)

private noncomputable def A2 (n p q : ℕ) : ℕ := Nat.card (_z18 (_z14 (_z14 [n, n, n] p) q))
private noncomputable def A3 (n p q r : ℕ) : ℕ := Nat.card (_z18 (_z14 (_z14 (_z14 [n, n, n] p) q) r))

lemma v2_00 (H5 : HypH5) (n k j : ℕ) (hk : k < n) (hj : j < k) : A2 n k j = 0 := by
  unfold A2; rw [l1_0 n k 0 0 hk, l2_00 n k j 0 hj, (H5 _ _ _ _ _).2]; split_ifs <;> omega
lemma v2_10 (H5 : HypH5) (n k j : ℕ) (hk : k < n) (hj : j < n) :
    A2 n (n + k) j = if j ≤ k then 1 else 0 := by
  unfold A2; rw [l1_1 n k 0 0 hk, l2_10 n k j 0 hj, (H5 _ _ _ _ _).2]; split_ifs <;> omega
lemma v2_20 (H5 : HypH5) (n k j : ℕ) (hk : k < n) (hj : j < n) :
    A2 n (n + n + k) j = if k ≤ j then 1 else 0 := by
  unfold A2; rw [l1_2 n k 0 0 hk, l2_20 n k j 0 hj, (H5 _ _ _ _ _).2]; split_ifs <;> omega
lemma v2_21 (H5 : HypH5) (n k j : ℕ) (hk : k < n) (hj : j < n) :
    A2 n (n + n + k) (n + j) = if j ≤ k then 1 else 0 := by
  unfold A2; rw [l1_2 n k 0 0 hk, l2_21 n k j 0 hj, (H5 _ _ _ _ _).2]; split_ifs <;> omega
lemma v3_000 (n k j l : ℕ) (hk : k < n) (hj : j < k) (hl : l < j) : A3 n k j l = 0 := by
  unfold A3; rw [l1_0 n k 0 0 hk, l2_00 n k j 0 hj, l3_000 n k j l hl, (FlatHyp.flat _ _ _ _ _ _).2]
  split_ifs <;> omega
lemma v3_100 (n k j l : ℕ) (hk : k < n) (hj : j < n) (hl : l < j) : A3 n (n + k) j l = 0 := by
  unfold A3; rw [l1_1 n k 0 0 hk, l2_10 n k j 0 hj, l3_100 n k j l hl, (FlatHyp.flat _ _ _ _ _ _).2]
  split_ifs <;> omega
lemma v3_200 (n k j l : ℕ) (hk : k < n) (hj : j < n) (hl : l < j) : A3 n (n + n + k) j l = 0 := by
  unfold A3; rw [l1_2 n k 0 0 hk, l2_20 n k j 0 hj, l3_200 n k j l hl, (FlatHyp.flat _ _ _ _ _ _).2]
  split_ifs <;> omega
lemma v3_210 (n k j l : ℕ) (hk : k < n) (hj : j < n) (hl : l < n) :
    A3 n (n + n + k) (n + j) l = if j = k ∧ l = j then 1 else 0 := by
  unfold A3; rw [l1_2 n k 0 0 hk, l2_21 n k j 0 hj, l3_210 n k j l hl, (FlatHyp.flat _ _ _ _ _ _).2]
  split_ifs <;> omega
lemma v3_221 (n k j l : ℕ) (hk : k < n) (hj : j < k) (hl : l < n) :
    A3 n (n + n + k) (n + n + j) (n + l) = 0 := by
  unfold A3; rw [l1_2 n k 0 0 hk, l2_22 n k j 0 hj, l3_221 n k j l hl, (FlatHyp.flat _ _ _ _ _ _).2]
  split_ifs <;> omega
open Finset in
lemma sum3 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ p ∈ range (n + n + n), f p =
      ∑ k ∈ range n, f k + ∑ k ∈ range n, f (n + k) + ∑ k ∈ range n, f (n + n + k) := by
  rw [Finset.sum_range_add, Finset.sum_range_add]

lemma hsum3 (n : ℕ) : [n, n, n].sum = n + n + n := by
  simp only [List.sum_cons, List.sum_nil]; omega

end RimCount
end NanoPatch


namespace NanoPatch
namespace Refl

lemma mod_helper (a b : ℕ) (h : a < 2 * b) :
    a % b = if a < b then a else a - b := by
  split_ifs with hab
  · exact Nat.mod_eq_of_lt hab
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma z3nnn_list (n : ℕ) :
    PMap._z3 [n, n, n] = (List.range (n + (n + n))).map
      (fun k => if k < n then 2 * k + 2 else if k < 2 * n then 2 * k + 3 else 2 * k + 4) := by
  rw [_z47, _z47, _z47, _z115, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, List.map_nil, List.append_nil]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    split_ifs; omega
  · congr 1
    · refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [Function.comp_apply]; split_ifs <;> omega
    · refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [Function.comp_apply]; split_ifs <;> omega

lemma z3nnn (n k : ℕ) (hk : k < (PMap._z3 [n, n, n]).length) :
    (PMap._z3 [n, n, n])[k] =
      if k < n then 2 * k + 2 else if k < 2 * n then 2 * k + 3 else 2 * k + 4 := by
  simp only [z3nnn_list, List.getElem_map, List.getElem_range]

/-- edge index of rim position p on [n,n,n] -/
private def Tn (n p : ℕ) : ℕ :=
  if p = 0 then 0 else if p ≤ n then 2 * p else if p ≤ 2 * n then 2 * p + 1 else 2 * p + 2

lemma sum_nnn (n : ℕ) : [n, n, n].sum = 3 * n := by simp; omega

lemma len_nnn (n : ℕ) : (_z0 [n, n, n]).length = 6 * n + 3 := by
  rw [PMap._z10]; simp; omega

lemma bdyDart_nnn {α : Type*} [Fintype α] [DecidableEq α] (P : PMap α) (n : ℕ)
    (p : Fin [n, n, n].sum) :
    PMap.bdyDart P [n, n, n] p = (P.face ^ Tn n p.val) P.root := by
  by_cases h0 : p.val = 0
  · rw [_z216 P _ p h0, Tn, if_pos h0]; rfl
  · obtain ⟨k, hk⟩ : ∃ k, p.val = k + 1 := ⟨p.val - 1, by omega⟩
    rw [_z217 P _ p k hk, z3nnn]
    have h3 : p.val < 3 * n := lt_of_lt_of_eq p.isLt (sum_nnn n)
    congr 2
    simp only [Tn]; split_ifs <;> omega

lemma letter_nnn (n i : ℕ) (hi : i < (_z0 [n, n, n]).length)
    (h : ¬ (i % 2 = 0 ∧ 2 ≤ i ∧ i ≤ 2 * n) ∧
      ¬ (2 * n + 1 ≤ i ∧ (i - (2 * n + 1)) % 2 = 0 ∧ 2 ≤ i - (2 * n + 1) ∧ i - (2 * n + 1) ≤ 2 * n) ∧
      ¬ (4 * n + 2 ≤ i ∧ (i - (4 * n + 2)) % 2 = 0 ∧ 2 ≤ i - (4 * n + 2) ∧ i - (4 * n + 2) ≤ 2 * n)) :
    (_z0 [n, n, n])[i] = 2 := by
  apply _z214 hi
  simp only [_z149, _z115, List.not_mem_nil, and_false, or_false]
  omega

lemma letter_next (n p : ℕ) (hp : p < 3 * n) :
    (_z0 [n, n, n])[Tn n p + 1]'(by rw [len_nnn]; unfold Tn; split_ifs <;> omega) = 2 := by
  apply letter_nnn
  unfold Tn; split_ifs <;> omega

lemma letter_f0 (n : ℕ) (hn : 0 < n) :
    (_z0 [n, n, n])[4 * n + 3]'(by rw [len_nnn]; omega) = 2 := by
  apply letter_nnn; omega

lemma deg_two {α : Type*} [Fintype α] [DecidableEq α] {P : PMap α} {n : ℕ}
    (hP : P.IsKPatch [n, n, n]) (i : ℕ) (hi : i < (_z0 [n, n, n]).length)
    (h2 : (_z0 [n, n, n])[i] = 2) : P.deg ((P.face ^ i) P.root) = 2 := by
  rw [_z155 hP i hi, h2]

lemma face_pow_pow {β : Type*} (f : Equiv.Perm β) (a b : ℕ) (x : β) :
    (f ^ a) ((f ^ b) x) = (f ^ (b + a)) x := by
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]

lemma G_step {α : Type*} [Fintype α] [DecidableEq α] {P : PMap α} {n : ℕ}
    (hP : P.IsKPatch [n, n, n]) (i δ : ℕ) (hlt : i + δ < (_z0 [n, n, n]).length)
    (h2 : ∀ t, 1 ≤ t → t ≤ δ → ∀ h : i + t < (_z0 [n, n, n]).length, (_z0 [n, n, n])[i + t] = 2) :
    porbit P.face (P.flip ((P.face ^ (i + δ)) P.root)) =
      porbit P.face (P.flip ((P.face ^ i) P.root)) := by
  rw [← face_pow_pow]
  apply _z109 hP.1
  intro t h1 h3
  rw [face_pow_pow]
  exact deg_two hP _ (by omega) (h2 t h1 h3 (by omega))

lemma core1 (n : ℕ) (M : { M : MapData // IsKPatch [n, n, n] M }) (p : ℕ) (hp : p < 3 * n)
    (hq : (4 * n - p) % (3 * n) < [n, n, n].sum) (hp' : p < [n, n, n].sum) :
    (PMap.bdyFace (PMap.toPMap (reflectMap (2 * n + 1) M.val)) [n, n, n]
      ⟨(4 * n - p) % (3 * n), hq⟩).card =
    (PMap.bdyFace (PMap.toPMap M.val) [n, n, n] ⟨p, hp'⟩).card := by
  have hL : (PMap.toPMap M.val).outside.card = 6 * n + 3 := by rw [_z49 M.property, len_nnn]
  unfold PMap.bdyFace
  rw [bdyDart_nnn, bdyDart_nnn]
  simp only []
  set q := (4 * n - p) % (3 * n) with hqdef
  have hqv : q = if 4 * n - p < 3 * n then 4 * n - p else 4 * n - p - 3 * n :=
    mod_helper _ _ (by omega)
  have hTq : Tn n q < 6 * n + 3 := by rw [hqv]; unfold Tn; split_ifs <;> omega
  refine (_z292 (2 * n + 1) M.val M.property.1 (Tn n q) (by rw [hL]; exact hTq)).trans ?_
  rw [hL]
  have key : (2 * n + 1 + (6 * n + 3) - Tn n q) % (6 * n + 3) =
      Tn n p + (if p = 2 * n then 2 else 1) := by
    rw [mod_helper _ _ (by omega), hqv]
    unfold Tn; split_ifs <;> omega
  rw [key]
  have hTp : Tn n p + (if p = 2 * n then 2 else 1) < 6 * n + 3 := by
    unfold Tn; split_ifs <;> omega
  refine congrArg Finset.card (G_step M.property (Tn n p) _ (by rw [len_nnn]; exact hTp) ?_)
  intro t h1 h3 hlt
  by_cases ht : t = 1
  · subst ht; exact letter_next n p hp
  · have hp2 : p = 2 * n := by by_contra hne; rw [if_neg hne] at h3; omega
    rw [if_pos hp2] at h3
    have ht2 : t = 2 := by omega
    subst ht2 hp2
    have hT : Tn n (2 * n) + 2 = 4 * n + 3 := by unfold Tn; split_ifs <;> omega
    simp only [hT]
    exact letter_f0 n (by omega)

theorem rim_reflect (n : ℕ) (x : _z18 [n, n, n]) (p : ℕ) (hp : p < 3 * n) :
    RimAtH3 (_z26 n n x) ((4 * n - p) % (3 * n)) ↔ RimAtH3 x p := by
  induction x using Quotient.inductionOn with
  | _ M =>
  have hq : (4 * n - p) % (3 * n) < [n, n, n].sum := by
    rw [sum_nnn]; exact Nat.mod_lt _ (by omega)
  have hp' : p < [n, n, n].sum := by rw [sum_nnn]; exact hp
  have hc := core1 n M p hp hq hp'
  constructor
  · rintro ⟨_, h5⟩
    refine ⟨hp', ?_⟩
    change (PMap.bdyFace (PMap.toPMap M.val) [n, n, n] ⟨p, hp'⟩).card = 5
    rw [← hc]; exact h5
  · rintro ⟨_, h5⟩
    refine ⟨hq, ?_⟩
    change (PMap.bdyFace (PMap.toPMap (reflectMap (2 * n + 1) M.val)) [n, n, n]
      ⟨(4 * n - p) % (3 * n), hq⟩).card = 5
    rw [hc]; exact h5

/-! Item 2: reflections of the two promoted lists -/

lemma sym_L0 (b : ℕ) :
    ∀ m < (_z0 [b, b, 0, b]).length,
      (2 * b + 1 + (_z0 [b, b, 0, b]).length + 1 - m) % (_z0 [b, b, 0, b]).length ∈
        PMap._z3 [b, b, 0, b] ↔ m ∈ PMap._z3 [b, b, 0, b] := by
  have hL : (_z0 [b, b, 0, b]).length = 6 * b + 4 := by rw [PMap._z10]; simp; omega
  intro m hm; rw [hL] at hm ⊢
  rw [mod_helper _ _ (by omega)]
  simp only [_z149, _z115, List.not_mem_nil, and_false, or_false]
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma sym_L1 (a : ℕ) :
    ∀ m < (_z0 [a, a, 2 * a, 2 * a]).length,
      (4 * a + 2 + (_z0 [a, a, 2 * a, 2 * a]).length + 1 - m) % (_z0 [a, a, 2 * a, 2 * a]).length ∈
        PMap._z3 [a, a, 2 * a, 2 * a] ↔ m ∈ PMap._z3 [a, a, 2 * a, 2 * a] := by
  have hL : (_z0 [a, a, 2 * a, 2 * a]).length = 12 * a + 4 := by rw [PMap._z10]; simp; omega
  intro m hm; rw [hL] at hm ⊢
  rw [mod_helper _ _ (by omega)]
  simp only [_z149, _z115, List.not_mem_nil, and_false, or_false]
  split_ifs <;> omega

/-- reflection of [b,b,0,b] whose axis passes through the length-0 side -/
private noncomputable def refl0 (b : ℕ) : _z18 [b, b, 0, b] ≃ _z18 [b, b, 0, b] :=
  mkReflectEquiv [b, b, 0, b] (2 * b + 1) (sym_L0 b)

/-- reflection of [a,a,2a,2a] whose axis passes through the corner between the two a-sides -/
private noncomputable def refl1 (a : ℕ) : _z18 [a, a, 2 * a, 2 * a] ≃ _z18 [a, a, 2 * a, 2 * a] :=
  mkReflectEquiv [a, a, 2 * a, 2 * a] (4 * a + 2) (sym_L1 a)

lemma L0_eq (n : ℕ) (hn : 0 < n) : _z14 [n, n, n] (2 * n) = [n, n, 0, n] := by
  simp only [_z14]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]

lemma L1_eq (a : ℕ) (ha : 0 < a) : _z14 [2 * a, 2 * a, 2 * a] a = [a, a, 2 * a, 2 * a] := by
  simp only [_z14]
  rw [if_neg (by omega), if_pos (by omega)]
  congr 2; omega

lemma mkReflect_cast {s t : List ℕ} (h : s = t) (k : ℕ)
    (hs : ∀ m < (_z0 s).length, (k + (_z0 s).length + 1 - m) % (_z0 s).length ∈
        PMap._z3 s ↔ m ∈ PMap._z3 s)
    (ht : ∀ m < (_z0 t).length, (k + (_z0 t).length + 1 - m) % (_z0 t).length ∈
        PMap._z3 t ↔ m ∈ PMap._z3 t) (y : _z18 s) :
    _z56 h (mkReflectEquiv s k hs y) = mkReflectEquiv t k ht (_z56 h y) := by
  subst h; rfl

/-! Item 3 infrastructure -/

section Infra
variable {α : Type} [Fintype α] [DecidableEq α]

private def reflP {β : Type*} (k : ℕ) (Q : PMap β) : PMap β :=
  ⟨Q.flip, Q.turn⁻¹, Q.flip ((Q.face ^ k) Q.root)⟩

lemma reflP_iso {β γ : Type*} {P : PMap β} {Q : PMap γ} (k : ℕ) (h : P.Iso Q) :
    (reflP k P).Iso (reflP k Q) := by
  rcases h with ⟨e, hf, ht, hr⟩
  refine ⟨e, hf, fun d => _z201 e P.turn Q.turn ht d, ?_⟩
  show e (P.flip ((P.face ^ k) P.root)) = Q.flip ((Q.face ^ k) Q.root)
  rw [hf, _z30 e P.face Q.face (PMap._z71 hf ht) k, hr]

private def swapB {β : Type} : β ⊕ Bool → β ⊕ Bool
  | Sum.inl d => Sum.inl d
  | Sum.inr b => Sum.inr (!b)

lemma swapB_swapB {β : Type} (x : β ⊕ Bool) : swapB (swapB x) = x := by
  cases x <;> simp [swapB]

private def swapBE {β : Type} : β ⊕ Bool ≃ β ⊕ Bool :=
  ⟨swapB, swapB, swapB_swapB, swapB_swapB⟩

lemma flipswap (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (e : α) :
    (subPMap P hA1 (P.flip e)).Iso (subPMap P hA1 e) := by
  have hfe : P.flip (P.flip e) = e := (hA1 e).1
  have hne : P.flip e ≠ e := (hA1 e).2
  refine ⟨swapBE, ?_, ?_, rfl⟩
  · intro x; cases x with
    | inr b => cases b <;> simp [subPMap, subFlip, _z15, hfe, swapBE, swapB]
    | inl d =>
      by_cases h1 : d = e
      · subst h1; simp [subPMap, subFlip, _z15, hfe, Ne.symm hne, swapBE, swapB]
      · by_cases h2 : d = P.flip e
        · subst h2; simp [subPMap, subFlip, _z15, hne, swapBE, swapB]
        · simp [subPMap, subFlip, _z15, h1, h2, hfe, swapBE, swapB]
  · intro x; cases x with
    | inr b => cases b <;> simp [subPMap, subTurn, swapBE, swapB]
    | inl d => simp [subPMap, subTurn, swapBE, swapB]

lemma sub_refl_iso {k : ℕ} (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (hA1' : ∀ d, (reflP k P).flip ((reflP k P).flip d) = d ∧ (reflP k P).flip d ≠ d)
    (e : α) (k' : ℕ)
    (hroot : (subPMap P hA1 e).flip (((subPMap P hA1 e).face ^ k') (Sum.inl P.root)) =
      Sum.inl (P.flip ((P.face ^ k) P.root))) :
    (subPMap (reflP k P) hA1' e).Iso (reflP k' (subPMap P hA1 e)) := by
  refine ⟨Equiv.refl _, fun _ => rfl, ?_, hroot.symm⟩
  intro x; cases x with
  | inr b => cases b <;> rfl
  | inl d => rfl

end Infra

section Facts
variable {α : Type} [Fintype α] [DecidableEq α]

lemma out_mem (P : PMap α) (i : ℕ) : (P.face ^ i) P.root ∈ P.outside := by
  simp only [PMap.outside, mem_porbit]
  exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl

lemma pow_ne {P : PMap α} (i j : ℕ) (hi : i < P.outside.card) (hj : j < P.outside.card)
    (hij : i ≠ j) : (P.face ^ i) P.root ≠ (P.face ^ j) P.root := by
  intro h
  rw [_z8] at h
  change i % P.outside.card = j % P.outside.card at h
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  exact hij h

lemma out_ne_flip {P : PMap α} (hP : P.IsBasePatch) (i j : ℕ) :
    (P.face ^ i) P.root ≠ P.flip ((P.face ^ j) P.root) := fun h =>
  PMap._z45 hP (out_mem P j) (h ▸ out_mem P i)

omit [Fintype α] [DecidableEq α] in
lemma face_pow_succ (P : PMap α) (i : ℕ) : P.face ((P.face ^ i) P.root) = (P.face ^ (i + 1)) P.root := by
  rw [pow_succ', Equiv.Perm.mul_apply]

/-- one advance step: subdividing edge i or edge i+1 of a path through a degree-2 vertex -/
lemma advance {P : PMap α} {n : ℕ} (hP : P.IsKPatch [n, n, n]) (i : ℕ)
    (hi : i + 1 < (_z0 [n, n, n]).length) (h2 : (_z0 [n, n, n])[i + 1] = 2) :
    (subPMap P hP.1.1 ((P.face ^ i) P.root)).Iso (subPMap P hP.1.1 ((P.face ^ (i + 1)) P.root)) := by
  have hL := _z49 hP
  have h := _z306 P hP.1 ((P.face ^ i) P.root) (out_mem P i)
    (by rw [face_pow_succ]; exact deg_two hP _ hi h2)
    (by rw [face_pow_succ]; exact pow_ne (i + 1) 0 (by omega) (by omega) (by omega))
  rw [face_pow_succ] at h
  exact h

end Facts

lemma refl_dart (k m j : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch)
    (hj : j + m = k ∨ j + m = k + (PMap.toPMap M).outside.card) :
    (face (reflectMap k M) ^ m) (reflectMap k M).root = M.flip ((face M ^ j) M.root) := by
  have hflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
  apply M.flip.injective
  rw [_z67 k m M hflip, reflectMap_root, hflip, hflip]
  have hk : (face M ^ k) M.root = (face M ^ (j + m)) M.root := by
    rcases hj with h | h
    · rw [h]
    · rw [h, add_comm, ← face_pow_pow,
        show ((face M) ^ (PMap.toPMap M).outside.card) M.root = M.root from _z13 (face M) M.root]
  rw [hk, ← face_pow_pow, inv_pow, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

lemma rep_gen (n : ℕ) (M : { M : MapData // IsKPatch [n, n, n] M }) (f : ℕ)
    (hf : f < [n, n, n].sum) (j k0 : ℕ)
    (hR : (PMap.toPMap (reflectMap (2 * n + 1) M.val)).IsKPatch [n, n, n])
    (hbd : PMap.bdyDart (PMap.toPMap (reflectMap (2 * n + 1) M.val)) [n, n, n] ⟨f, hf⟩ =
      (PMap.toPMap M.val).flip (((PMap.toPMap M.val).face ^ j) (PMap.toPMap M.val).root))
    (hiso : (subPMap (PMap.toPMap M.val) M.property.1.1
        (PMap.bdyDart (PMap.toPMap M.val) [n, n, n] ⟨f, hf⟩)).Iso
      (subPMap (PMap.toPMap M.val) M.property.1.1
        (((PMap.toPMap M.val).face ^ j) (PMap.toPMap M.val).root)))
    (hroot : (subPMap (PMap.toPMap M.val) M.property.1.1
        (((PMap.toPMap M.val).face ^ j) (PMap.toPMap M.val).root)).flip
        (((subPMap (PMap.toPMap M.val) M.property.1.1
          (((PMap.toPMap M.val).face ^ j) (PMap.toPMap M.val).root)).face ^ k0)
          (Sum.inl (PMap.toPMap M.val).root)) =
      Sum.inl ((PMap.toPMap M.val).flip
        (((PMap.toPMap M.val).face ^ (2 * n + 1)) (PMap.toPMap M.val).root))) :
    MarkedIso
      (subPMap (PMap.toPMap (reflectMap (2 * n + 1) M.val)) hR.1.1
        (PMap.bdyDart (PMap.toPMap (reflectMap (2 * n + 1) M.val)) [n, n, n] ⟨f, hf⟩)).toMapData
      (reflectMap k0 (subPMap (PMap.toPMap M.val) M.property.1.1
        (PMap.bdyDart (PMap.toPMap M.val) [n, n, n] ⟨f, hf⟩)).toMapData) := by
  set P := PMap.toPMap M.val
  set B := subPMap P M.property.1.1 (PMap.bdyDart P [n, n, n] ⟨f, hf⟩)
  set dj := (P.face ^ j) P.root
  have h1 : (subPMap (PMap.toPMap (reflectMap (2 * n + 1) M.val)) hR.1.1
      (PMap.bdyDart (PMap.toPMap (reflectMap (2 * n + 1) M.val)) [n, n, n] ⟨f, hf⟩)).Iso
      (subPMap (PMap.toPMap (reflectMap (2 * n + 1) M.val)) hR.1.1 dj) := by
    rw [hbd]; exact flipswap _ _ _
  have h2 : (subPMap (PMap.toPMap (reflectMap (2 * n + 1) M.val)) hR.1.1 dj).Iso
      (reflP k0 (subPMap P M.property.1.1 dj)) :=
    sub_refl_iso (k := 2 * n + 1) P M.property.1.1 hR.1.1 dj k0 hroot
  have h3 := reflP_iso k0 (PMap.iso_symm hiso)
  have h4 := reflP_iso k0 (PMap._z38 B)
  exact (PMap._z41 _ _).mp (PMap.iso_trans (PMap.iso_symm (PMap._z38 _))
    (PMap.iso_trans h1 (PMap.iso_trans h2 (PMap.iso_trans h3 h4))))

theorem equiv_gen (n f k0 : ℕ) (hk : 3 ≤ [n, n, n].length ∧ [n, n, n].length ≤ 5)
    (hf : f < [n, n, n].sum)
    (hs : ∀ m < (_z0 (_z14 [n, n, n] f)).length,
      (k0 + (_z0 (_z14 [n, n, n] f)).length + 1 - m) % (_z0 (_z14 [n, n, n] f)).length ∈
        PMap._z3 (_z14 [n, n, n] f) ↔ m ∈ PMap._z3 (_z14 [n, n, n] f))
    (hrep : ∀ M : { M : MapData // IsKPatch [n, n, n] M },
      (PMap.bdyFace (PMap.toPMap M.val) [n, n, n] ⟨f, hf⟩).card = 5 →
      ∀ hR : (PMap.toPMap (reflectMap (2 * n + 1) M.val)).IsKPatch [n, n, n],
      MarkedIso
        (subPMap (PMap.toPMap (reflectMap (2 * n + 1) M.val)) hR.1.1
          (PMap.bdyDart (PMap.toPMap (reflectMap (2 * n + 1) M.val)) [n, n, n] ⟨f, hf⟩)).toMapData
        (reflectMap k0 (subPMap (PMap.toPMap M.val) M.property.1.1
          (PMap.bdyDart (PMap.toPMap M.val) [n, n, n] ⟨f, hf⟩)).toMapData))
    (x : _z18 [n, n, n]) (h : RimAtH3 x f) (h' : RimAtH3 (_z26 n n x) f) :
    (promListH3 [n, n, n] hk f hf ⟨_z26 n n x, h'⟩).1 =
      mkReflectEquiv (_z14 [n, n, n] f) k0 hs (promListH3 [n, n, n] hk f hf ⟨x, h⟩).1 := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep x
  have hR : IsKPatch [n, n, n] (reflectMap (2 * n + 1) M.val) :=
    _z44 [n, n, n] (2 * n + 1) (sym_3 n n) M.val M.property
  change (promoteFwd [n, n, n] ⟨f, hf⟩
      ⟨Quotient.mk (_z9 [n, n, n]) ⟨reflectMap (2 * n + 1) M.val, hR⟩, h'.2⟩).1 =
    mkReflectEquiv (_z14 [n, n, n] f) k0 hs
      (promoteFwd [n, n, n] ⟨f, hf⟩ ⟨Quotient.mk (_z9 [n, n, n]) M, h.2⟩).1
  refine (_z232 [n, n, n] ⟨f, hf⟩ ⟨reflectMap (2 * n + 1) M.val, hR⟩ h'.2).trans ?_
  rw [_z232]
  exact Quotient.sound (hrep M h.2 hR)

lemma hrep_f1 (a : ℕ) (ha : 0 < a) (hf : a < [2 * a, 2 * a, 2 * a].sum) :
    ∀ M : { M : MapData // IsKPatch [2 * a, 2 * a, 2 * a] M },
      (PMap.bdyFace (PMap.toPMap M.val) [2 * a, 2 * a, 2 * a] ⟨a, hf⟩).card = 5 →
      ∀ hR : (PMap.toPMap (reflectMap (2 * (2 * a) + 1) M.val)).IsKPatch [2 * a, 2 * a, 2 * a],
      MarkedIso
        (subPMap (PMap.toPMap (reflectMap (2 * (2 * a) + 1) M.val)) hR.1.1
          (PMap.bdyDart (PMap.toPMap (reflectMap (2 * (2 * a) + 1) M.val))
            [2 * a, 2 * a, 2 * a] ⟨a, hf⟩)).toMapData
        (reflectMap (4 * a + 2) (subPMap (PMap.toPMap M.val) M.property.1.1
          (PMap.bdyDart (PMap.toPMap M.val) [2 * a, 2 * a, 2 * a] ⟨a, hf⟩)).toMapData) := by
  intro M _ hR
  set P := PMap.toPMap M.val with hPdef
  have hL : P.outside.card = 6 * (2 * a) + 3 := by rw [_z49 M.property, len_nnn]
  have hT : Tn (2 * a) a = 2 * a := by unfold Tn; split_ifs <;> omega
  apply rep_gen (2 * a) M a hf (2 * a + 1) (4 * a + 2) hR
  · rw [bdyDart_nnn]
    show ((PMap.toPMap (reflectMap (2 * (2 * a) + 1) M.val)).face ^ Tn (2 * a) a)
      (PMap.toPMap (reflectMap (2 * (2 * a) + 1) M.val)).root = _
    rw [hT]
    exact refl_dart (2 * (2 * a) + 1) (2 * a) (2 * a + 1) M.val M.property.1 (Or.inl (by omega))
  · rw [bdyDart_nnn]
    show (subPMap P M.property.1.1 ((P.face ^ Tn (2 * a) a) P.root)).Iso _
    rw [hT]
    exact advance M.property (2 * a) (by rw [len_nnn]; omega) (letter_nnn _ _ _ (by omega))
  · obtain ⟨-, -, h3⟩ := _z182 P M.property.1.1 ((P.face ^ (2 * a + 1)) P.root)
      (PMap._z72 M.property.1 _) (2 * a + 1) (by omega) rfl
    have h3' := h3 (4 * a + 2) (by omega) (by omega)
    have hne1 : (P.face ^ (4 * a + 1)) P.root ≠ (P.face ^ (2 * a + 1)) P.root :=
      pow_ne _ _ (by omega) (by omega) (by omega)
    have hne2 : (P.face ^ (4 * a + 1)) P.root ≠ P.flip ((P.face ^ (2 * a + 1)) P.root) :=
      out_ne_flip M.property.1 (4 * a + 1) (2 * a + 1)
    rw [show 4 * a + 2 - 1 = 4 * a + 1 by omega] at h3'
    change (subPMap P M.property.1.1 ((P.face ^ (2 * a + 1)) P.root)).flip
      (((subPMap P M.property.1.1 ((P.face ^ (2 * a + 1)) P.root)).face ^ (4 * a + 2))
        (subPMap P M.property.1.1 ((P.face ^ (2 * a + 1)) P.root)).root) = _
    rw [h3', show 2 * (2 * a) + 1 = 4 * a + 1 by ring]
    simp [subPMap, subFlip, _z15, hne1, hne2]; rfl

lemma hrep_f0 (n : ℕ) (hn : 0 < n) (hf : 2 * n < [n, n, n].sum) :
    ∀ M : { M : MapData // IsKPatch [n, n, n] M },
      (PMap.bdyFace (PMap.toPMap M.val) [n, n, n] ⟨2 * n, hf⟩).card = 5 →
      ∀ hR : (PMap.toPMap (reflectMap (2 * n + 1) M.val)).IsKPatch [n, n, n],
      MarkedIso
        (subPMap (PMap.toPMap (reflectMap (2 * n + 1) M.val)) hR.1.1
          (PMap.bdyDart (PMap.toPMap (reflectMap (2 * n + 1) M.val))
            [n, n, n] ⟨2 * n, hf⟩)).toMapData
        (reflectMap (2 * n + 1) (subPMap (PMap.toPMap M.val) M.property.1.1
          (PMap.bdyDart (PMap.toPMap M.val) [n, n, n] ⟨2 * n, hf⟩)).toMapData) := by
  intro M _ hR
  set P := PMap.toPMap M.val with hPdef
  have hL : P.outside.card = 6 * n + 3 := by rw [_z49 M.property, len_nnn]
  have hT : Tn n (2 * n) = 4 * n + 1 := by unfold Tn; split_ifs <;> omega
  apply rep_gen n M (2 * n) hf (4 * n + 3) (2 * n + 1) hR
  · rw [bdyDart_nnn]
    show ((PMap.toPMap (reflectMap (2 * n + 1) M.val)).face ^ Tn n (2 * n))
      (PMap.toPMap (reflectMap (2 * n + 1) M.val)).root = _
    rw [hT]
    exact refl_dart (2 * n + 1) (4 * n + 1) (4 * n + 3) M.val M.property.1
      (Or.inr (by rw [hL]; omega))
  · rw [bdyDart_nnn]
    show (subPMap P M.property.1.1 ((P.face ^ Tn n (2 * n)) P.root)).Iso _
    rw [hT]
    exact PMap.iso_trans
      (advance M.property (4 * n + 1) (by rw [len_nnn]; omega) (letter_nnn _ _ _ (by omega)))
      (advance M.property (4 * n + 2) (by rw [len_nnn]; omega) (letter_nnn _ _ _ (by omega)))
  · obtain ⟨h1, -, -⟩ := _z182 P M.property.1.1 ((P.face ^ (4 * n + 3)) P.root)
      (PMap._z72 M.property.1 _) (4 * n + 3) (by omega) rfl
    have h1' := h1 (2 * n + 1) (by omega)
    have hne1 : (P.face ^ (2 * n + 1)) P.root ≠ (P.face ^ (4 * n + 3)) P.root :=
      pow_ne _ _ (by omega) (by omega) (by omega)
    have hne2 : (P.face ^ (2 * n + 1)) P.root ≠ P.flip ((P.face ^ (4 * n + 3)) P.root) :=
      out_ne_flip M.property.1 (2 * n + 1) (4 * n + 3)
    change (subPMap P M.property.1.1 ((P.face ^ (4 * n + 3)) P.root)).flip
      (((subPMap P M.property.1.1 ((P.face ^ (4 * n + 3)) P.root)).face ^ (2 * n + 1))
        (subPMap P M.property.1.1 ((P.face ^ (4 * n + 3)) P.root)).root) = _
    rw [h1']
    simp [subPMap, subFlip, _z15, hne1, hne2]; rfl

/-! Item 3: equivariance at the fixed positions -/

lemma rim_f0 (n : ℕ) (hn : 0 < n) (x : _z18 [n, n, n]) (h : RimAtH3 x (2 * n)) :
    RimAtH3 (_z26 n n x) (2 * n) := by
  have := (rim_reflect n x (2 * n) (by omega)).mpr h
  rwa [show (4 * n - 2 * n) % (3 * n) = 2 * n by rw [Nat.mod_eq_of_lt (by omega)]; omega] at this

lemma rim_f1 (a : ℕ) (ha : 0 < a) (x : _z18 [2 * a, 2 * a, 2 * a]) (h : RimAtH3 x a) :
    RimAtH3 (_z26 (2 * a) (2 * a) x) a := by
  have := (rim_reflect (2 * a) x a (by omega)).mpr h
  rwa [show (4 * (2 * a) - a) % (3 * (2 * a)) = a by
    rw [mod_helper _ _ (by omega)]; split_ifs <;> omega] at this

lemma hs_f0 (n : ℕ) (hn : 0 < n) :
    ∀ m < (_z0 (_z14 [n, n, n] (2 * n))).length,
      (2 * n + 1 + (_z0 (_z14 [n, n, n] (2 * n))).length + 1 - m) %
        (_z0 (_z14 [n, n, n] (2 * n))).length ∈ PMap._z3 (_z14 [n, n, n] (2 * n)) ↔
        m ∈ PMap._z3 (_z14 [n, n, n] (2 * n)) := by
  rw [L0_eq n hn]; exact sym_L0 n

lemma hs_f1 (a : ℕ) (ha : 0 < a) :
    ∀ m < (_z0 (_z14 [2 * a, 2 * a, 2 * a] a)).length,
      (4 * a + 2 + (_z0 (_z14 [2 * a, 2 * a, 2 * a] a)).length + 1 - m) %
        (_z0 (_z14 [2 * a, 2 * a, 2 * a] a)).length ∈ PMap._z3 (_z14 [2 * a, 2 * a, 2 * a] a) ↔
        m ∈ PMap._z3 (_z14 [2 * a, 2 * a, 2 * a] a) := by
  rw [L1_eq a ha]; exact sym_L1 a

/-! Corollary: fixed points correspond under promotion -/

private noncomputable def fixEquiv_gen (n f k0 : ℕ) (hk : 3 ≤ [n, n, n].length ∧ [n, n, n].length ≤ 5)
    (hf : f < [n, n, n].sum)
    (hs : ∀ m < (_z0 (_z14 [n, n, n] f)).length,
      (k0 + (_z0 (_z14 [n, n, n] f)).length + 1 - m) % (_z0 (_z14 [n, n, n] f)).length ∈
        PMap._z3 (_z14 [n, n, n] f) ↔ m ∈ PMap._z3 (_z14 [n, n, n] f))
    (hσ : ∀ x : _z18 [n, n, n], RimAtH3 x f → RimAtH3 (_z26 n n x) f)
    (heq : ∀ (x : _z18 [n, n, n]) (h : RimAtH3 x f),
      (promListH3 [n, n, n] hk f hf ⟨_z26 n n x, hσ x h⟩).1 =
        mkReflectEquiv (_z14 [n, n, n] f) k0 hs (promListH3 [n, n, n] hk f hf ⟨x, h⟩).1) :
    { x : _z18 [n, n, n] // RimAtH3 x f ∧ _z26 n n x = x } ≃
      { y : _z18 (_z14 [n, n, n] f) // ¬ RimAtH3 y f ∧
          mkReflectEquiv (_z14 [n, n, n] f) k0 hs y = y } where
  toFun x := ⟨(promListH3 [n, n, n] hk f hf ⟨x.1, x.2.1⟩).1,
    (promListH3 [n, n, n] hk f hf ⟨x.1, x.2.1⟩).2, by
      have e1 := heq x.1 x.2.1
      have e2 : (⟨_z26 n n x.1, hσ x.1 x.2.1⟩ : { z : _z18 [n, n, n] // RimAtH3 z f }) =
          ⟨x.1, x.2.1⟩ := Subtype.ext x.2.2
      rw [e2] at e1
      exact e1.symm⟩
  invFun y := ⟨((promListH3 [n, n, n] hk f hf).symm ⟨y.1, y.2.1⟩).1,
    ((promListH3 [n, n, n] hk f hf).symm ⟨y.1, y.2.1⟩).2, by
      set z := (promListH3 [n, n, n] hk f hf).symm ⟨y.1, y.2.1⟩ with hzdef
      have hz : promListH3 [n, n, n] hk f hf z = ⟨y.1, y.2.1⟩ := Equiv.apply_symm_apply _ _
      have e1 := heq z.1 z.2
      have hz1 : (promListH3 [n, n, n] hk f hf ⟨z.1, z.2⟩).1 = y.1 := congrArg Subtype.val hz
      rw [hz1, y.2.2] at e1
      have e3 : promListH3 [n, n, n] hk f hf ⟨_z26 n n z.1, hσ z.1 z.2⟩ =
          promListH3 [n, n, n] hk f hf ⟨z.1, z.2⟩ := Subtype.ext (e1.trans hz1.symm)
      exact congrArg Subtype.val ((promListH3 [n, n, n] hk f hf).injective e3)⟩
  left_inv x := by
    apply Subtype.ext
    have h := congrArg Subtype.val ((promListH3 [n, n, n] hk f hf).symm_apply_apply ⟨x.1, x.2.1⟩)
    exact h
  right_inv y := by
    apply Subtype.ext
    have h := congrArg Subtype.val ((promListH3 [n, n, n] hk f hf).apply_symm_apply ⟨y.1, y.2.1⟩)
    exact h

lemma hk3 (n : ℕ) : 3 ≤ [n, n, n].length ∧ [n, n, n].length ≤ 5 := by simp

/-- f0 = 2n: symmetric patches with a rim pentagon at the fixed corner position 2n
correspond to reflection-symmetric patches of [n,n,0,n] without a pentagon there. -/
private noncomputable def fixEquiv_f0 (n : ℕ) (hn : 0 < n) :
    { x : _z18 [n, n, n] // RimAtH3 x (2 * n) ∧ _z26 n n x = x } ≃
      { y : _z18 [n, n, 0, n] // ¬ RimAtH3 y (2 * n) ∧ refl0 n y = y } :=
  (fixEquiv_gen n (2 * n) (2 * n + 1) (hk3 n) (by simp; omega) (hs_f0 n hn)
    (rim_f0 n hn) (fun x h => equiv_gen n (2 * n) (2 * n + 1) (hk3 n) (by simp; omega)
      (hs_f0 n hn) (hrep_f0 n hn (by simp; omega)) x h _)).trans
    (Equiv.subtypeEquiv (_z56 (L0_eq n hn)) (fun y => by
      rw [_z50, refl0, ← mkReflect_cast (L0_eq n hn) (2 * n + 1) (hs_f0 n hn) (sym_L0 n),
        (_z56 (L0_eq n hn)).injective.eq_iff]))

/-- f1 = a for n = 2a: symmetric patches with a rim pentagon at the fixed mid-side position a
correspond to reflection-symmetric patches of [a,a,2a,2a] without a pentagon there. -/
private noncomputable def fixEquiv_f1 (a : ℕ) (ha : 0 < a) :
    { x : _z18 [2 * a, 2 * a, 2 * a] // RimAtH3 x a ∧ _z26 (2 * a) (2 * a) x = x } ≃
      { y : _z18 [a, a, 2 * a, 2 * a] // ¬ RimAtH3 y a ∧ refl1 a y = y } :=
  (fixEquiv_gen (2 * a) a (4 * a + 2) (hk3 (2 * a)) (by simp; omega) (hs_f1 a ha)
    (rim_f1 a ha) (fun x h => equiv_gen (2 * a) a (4 * a + 2) (hk3 (2 * a)) (by simp; omega)
      (hs_f1 a ha) (hrep_f1 a ha (by simp; omega)) x h _)).trans
    (Equiv.subtypeEquiv (_z56 (L1_eq a ha)) (fun y => by
      rw [_z50, refl1, ← mkReflect_cast (L1_eq a ha) (4 * a + 2) (hs_f1 a ha) (sym_L1 a),
        (_z56 (L1_eq a ha)).injective.eq_iff]))

end Refl
end NanoPatch

namespace NanoPatch
namespace DCount
variable [hF : FlatHyp]
include hF
open RimCount

/-! ## Counting glue -/

lemma card_iff {α : Type*} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    Nat.card {x // P x} = Nat.card {x // Q x} :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

lemma fin_iff {α : Type*} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) (hP : Finite {x // P x}) :
    Finite {x // Q x} :=
  Finite.of_equiv _ (Equiv.subtypeEquivRight h)

lemma fin_sub {α : Type*} {P Q : α → Prop} (h : ∀ x, P x → Q x) (hQ : Finite {x // Q x}) :
    Finite {x // P x} :=
  Finite.of_injective (fun y : {x // P x} => (⟨y.1, h y.1 y.2⟩ : {x // Q x}))
    (fun a b hab => by
      simp only [Subtype.mk.injEq] at hab
      exact Subtype.ext hab)

lemma split_fin {α : Type*} (P Q : α → Prop) (h1 : Finite {x // P x ∧ Q x})
    (h2 : Finite {x // P x ∧ ¬ Q x}) :
    Finite {x // P x} ∧
      Nat.card {x // P x} = Nat.card {x // P x ∧ Q x} + Nat.card {x // P x ∧ ¬ Q x} := by
  classical
  let e : {x // P x} ≃ {x // P x ∧ Q x} ⊕ {x // P x ∧ ¬ Q x} :=
    (Equiv.sumCompl (fun y : {x // P x} => Q y.1)).symm.trans
      (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)
        (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x => ¬ Q x)))
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_sum]

lemma card_empty {α : Type*} {P : α → Prop} (h : ∀ x, ¬ P x) : Nat.card {x // P x} = 0 := by
  haveI : IsEmpty {x // P x} := ⟨fun y => h y.1 y.2⟩
  exact Nat.card_of_isEmpty

/-! ## The involution on rim positions -/

private def sig (n p : ℕ) : ℕ := (4 * n - p) % (3 * n)

lemma sig_spec (n p : ℕ) (hp : p < 3 * n) :
    (p ≤ n ∧ sig n p = n - p) ∨ (n < p ∧ sig n p = 4 * n - p) := by
  unfold sig
  rw [Refl.mod_helper _ _ (by omega)]
  split_ifs with h <;> omega

lemma sig_lt (n p : ℕ) (hp : p < 3 * n) : sig n p < 3 * n := by
  rcases sig_spec n p hp with h | h <;> omega

lemma sig_sig (n p : ℕ) (hp : p < 3 * n) : sig n (sig n p) = p := by
  have h1 := sig_spec n p hp
  have h2 := sig_spec n (sig n p) (sig_lt n p hp)
  omega

lemma sig_f0 (n : ℕ) (hn : 0 < n) : sig n (2 * n) = 2 * n := by
  have := sig_spec n (2 * n) (by omega); omega

lemma sig_f1 (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) : sig n (n / 2) = n / 2 := by
  have := sig_spec n (n / 2) (by omega); omega

lemma fixed_pos (n p : ℕ) (hp : p < 3 * n) (h : sig n p = p) :
    p = 2 * n ∨ (n % 2 = 0 ∧ p = n / 2) := by
  have := sig_spec n p hp; omega

lemma rim_lt {n : ℕ} {x : _z18 [n, n, n]} {p : ℕ} (h : RimAtH3 x p) : p < 3 * n := by
  obtain ⟨hp, _⟩ := h
  rw [hsum3] at hp; omega

lemma rim_tau (n : ℕ) (x : _z18 [n, n, n]) (p : ℕ) (hp : p < 3 * n) :
    RimAtH3 (_z26 n n x) p ↔ RimAtH3 x (sig n p) := by
  have h := Refl.rim_reflect n x (sig n p) (sig_lt n p hp)
  rw [show (4 * n - sig n p) % (3 * n) = sig n (sig n p) from rfl, sig_sig n p hp] at h
  exact h

lemma rim_fix (n : ℕ) (x : _z18 [n, n, n]) (hx : _z26 n n x = x) (p : ℕ) (hp : p < 3 * n) :
    RimAtH3 x p ↔ RimAtH3 x (sig n p) := by
  have h := rim_tau n x p hp
  rw [hx] at h; exact h

private def NF (n : ℕ) (x : _z18 [n, n, n]) : Prop :=
  ¬ RimAtH3 x (2 * n) ∧ (n % 2 = 0 → ¬ RimAtH3 x (n / 2))

lemma nf_def {n : ℕ} {x : _z18 [n, n, n]} :
    NF n x ↔ ¬ RimAtH3 x (2 * n) ∧ (n % 2 = 0 → ¬ RimAtH3 x (n / 2)) := Iff.rfl

lemma nf_nonfix (n : ℕ) (x : _z18 [n, n, n]) (hx : NF n x) (p : ℕ) (hp : p < 3 * n)
    (hr : RimAtH3 x p) : sig n p ≠ p := by
  intro h
  rcases fixed_pos n p hp h with h1 | ⟨he, h1⟩
  · exact (nf_def.mp hx).1 (h1 ▸ hr)
  · exact (nf_def.mp hx).2 he (h1 ▸ hr)

/-! ## Promotion along several positions -/

private abbrev AllR {s : List ℕ} (x : _z18 s) (ps : List ℕ) : Prop := ∀ p ∈ ps, RimAtH3 x p

private noncomputable def stepE (L : List ℕ) (hk : 3 ≤ L.length ∧ L.length ≤ 5) (a : ℕ) (ha : a < L.sum)
    (ps : List ℕ) (hps : a ∉ ps) (hdrop : ∀ y : _z18 (_z14 L a), ¬ RimAtH3 y a) :
    {x : _z18 L // RimAtH3 x a ∧ AllR x ps} ≃ {y : _z18 (_z14 L a) // AllR y ps} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : _z18 L => RimAtH3 x a)
      (fun x => AllR x ps)).symm.trans
    ((Equiv.subtypeEquiv (p := fun x' : {x : _z18 L // RimAtH3 x a} => AllR x'.1 ps)
      (q := fun y' : {y : _z18 (_z14 L a) // ¬ RimAtH3 y a} => AllR y'.1 ps)
      (promListH3 L hk a ha) (fun x' =>
        ⟨fun h p hp => (_z32 L hk a p ha (fun e => hps (e ▸ hp)) x'.1 x'.2).mpr (h p hp),
         fun h p hp => (_z32 L hk a p ha (fun e => hps (e ▸ hp)) x'.1 x'.2).mp (h p hp)⟩)).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter (fun y : _z18 (_z14 L a) => ¬ RimAtH3 y a)
        (fun y => AllR y ps)).trans
        (Equiv.subtypeEquivRight (fun y => ⟨fun h => h.2, fun h => ⟨hdrop y, h⟩⟩))))

private noncomputable def consE {s : List ℕ} (b : ℕ) (ps : List ℕ) :
    {y : _z18 s // AllR y (b :: ps)} ≃ {y : _z18 s // RimAtH3 y b ∧ AllR y ps} :=
  Equiv.subtypeEquivRight (fun y => List.forall_mem_cons)

private noncomputable def nilE {s : List ℕ} : {y : _z18 s // AllR y []} ≃ _z18 s :=
  Equiv.subtypeUnivEquiv (fun y p hp => absurd hp List.not_mem_nil)

lemma prom_ex (L : List ℕ) (hk : 3 ≤ L.length ∧ L.length ≤ 5) (a : ℕ) (ha : a < L.sum)
    (x : _z18 L) (hx : RimAtH3 x a) (ps : List ℕ) (hps : a ∉ ps) (h : AllR x ps) :
    ∃ y : _z18 (_z14 L a), AllR y ps :=
  ⟨(promListH3 L hk a ha ⟨x, hx⟩).1,
    fun p hp => (_z32 L hk a p ha (fun e => hps (e ▸ hp)) x hx).mpr (h p hp)⟩

lemma sum1 (n a : ℕ) (ha : a < 3 * n) : (_z14 [n, n, n] a).sum = n + n + n := by
  rw [_z28 [n, n, n] a (by rw [hsum3]; omega), hsum3]

lemma len1 (n a : ℕ) (ha : a < 3 * n) : (_z14 [n, n, n] a).length = 4 := by
  rw [length_z14 [n, n, n] a (by rw [hsum3]; omega)]; rfl

lemma sum2b (n a b : ℕ) (ha : a < 3 * n) (hb : b < 3 * n) :
    (_z14 (_z14 [n, n, n] a) b).sum = n + n + n := by
  rw [_z28 _ b (by rw [sum1 n a ha]; omega), sum1 n a ha]

lemma len2 (n a b : ℕ) (ha : a < 3 * n) (hb : b < 3 * n) :
    (_z14 (_z14 [n, n, n] a) b).length = 5 := by
  rw [length_z14 _ b (by rw [sum1 n a ha]; omega), len1 n a ha]

lemma len3 (n a b c : ℕ) (ha : a < 3 * n) (hb : b < 3 * n) (hc : c < 3 * n) :
    (_z14 (_z14 (_z14 [n, n, n] a) b) c).length = 6 := by
  rw [length_z14 _ c (by rw [sum2b n a b ha hb]; omega), len2 n a b ha hb]

lemma hk1 (n a : ℕ) (ha : a < 3 * n) :
    3 ≤ (_z14 [n, n, n] a).length ∧ (_z14 [n, n, n] a).length ≤ 5 := by
  rw [len1 n a ha]; omega

lemma hk2 (n a b : ℕ) (ha : a < 3 * n) (hb : b < 3 * n) :
    3 ≤ (_z14 (_z14 [n, n, n] a) b).length ∧ (_z14 (_z14 [n, n, n] a) b).length ≤ 5 := by
  rw [len2 n a b ha hb]; omega

lemma lev1e (H5 : HypH5) (n p : ℕ) (hp : p < n + n + n) :
    IsEmpty (_z18 (_z14 (_z14 [n, n, n] p) p)) := by
  rcases side3 n p hp with hk | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [l1_0 n p 0 0 hk, r1_0 n p 0 0 hk]; exact empty5 H5 _ _ _ _ _ (by omega)
  · rw [l1_1 n k 0 0 hk, r1_1 n k 0 0 hk]; exact empty5 H5 _ _ _ _ _ (by omega)
  · rw [l1_2 n k 0 0 hk, r1_2 n k 0 0 hk]; exact empty5 H5 _ _ _ _ _ (by omega)

lemma card5_le (H5 : HypH5) (L : List ℕ) (h : L.length = 5) : Nat.card (_z18 L) ≤ 1 := by
  match L, h with
  | [a, b, c, d, e], _ => rw [(H5 a b c d e).2]; split_ifs <;> omega

lemma no4 (n : ℕ) (x : _z18 [n, n, n]) (a b c d : ℕ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : RimAtH3 x a) (hb : RimAtH3 x b) (hc : RimAtH3 x c) (hd : RimAtH3 x d) : False := by
  have ha' := rim_lt ha
  have hb' := rim_lt hb
  have hc' := rim_lt hc
  obtain ⟨y1, hy1⟩ := prom_ex [n, n, n] (by simp) a (by rw [hsum3]; omega) x ha [b, c, d]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> assumption)
  obtain ⟨y2, hy2⟩ := prom_ex _ (hk1 n a ha') b (by rw [sum1 n a ha']; omega) y1
    (hy1 b (by simp)) [c, d] (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (fun p hp => hy1 p (List.mem_cons_of_mem _ hp))
  obtain ⟨y3, hy3⟩ := prom_ex _ (hk2 n a b ha' hb') c (by rw [sum2b n a b ha' hb']; omega) y2
    (hy2 c (by simp)) [d] (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (fun p hp => hy2 p (List.mem_cons_of_mem _ hp))
  exact _z162 _ (len3 n a b c ha' hb' hc') y3 d (hy3 d (by simp))

/-! ## Two and three prescribed rim positions -/

private noncomputable def C2 (n a b : ℕ) : ℕ :=
  Nat.card {x : _z18 [n, n, n] // RimAtH3 x a ∧ RimAtH3 x b}

private noncomputable def C3 (n a b c : ℕ) : ℕ :=
  Nat.card {x : _z18 [n, n, n] // RimAtH3 x a ∧ RimAtH3 x b ∧ RimAtH3 x c}

lemma C2_comm (n a b : ℕ) : C2 n a b = C2 n b a := card_iff (fun x => and_comm)

lemma C3_rev (n a b c : ℕ) : C3 n a b c = C3 n c b a :=
  card_iff (fun x => ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h2, h1⟩⟩)

lemma C3_rot (n a b c : ℕ) : C3 n a b c = C3 n b c a :=
  card_iff (fun x => ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩⟩)

lemma C3_sw (n a b c : ℕ) : C3 n a b c = C3 n b a c :=
  card_iff (fun x => ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩)

private noncomputable def two_equiv (H5 : HypH5) (n a b : ℕ) (hab : b < a) (ha : a < 3 * n) :
    {x : _z18 [n, n, n] // RimAtH3 x a ∧ RimAtH3 x b} ≃ _z18 (_z14 (_z14 [n, n, n] a) b) :=
  have hk : 3 ≤ [n, n, n].length ∧ [n, n, n].length ≤ 5 := by simp
  have d1 : ∀ y : _z18 (_z14 [n, n, n] a), ¬ RimAtH3 y a :=
    no_rim _ (hk1 n a ha) a (lev1e H5 n a (by omega))
  have d2 : ∀ z : _z18 (_z14 (_z14 [n, n, n] a) b), ¬ RimAtH3 z b :=
    no_rim _ (hk2 n a b ha (by omega)) b (lev2 H5 n a b (by omega) hab).2
  (Equiv.subtypeEquivRight (fun x => by simp [AllR])).trans <|
    (stepE [n, n, n] hk a (by rw [hsum3]; omega) [b] (by simp; omega) d1).trans <|
    (consE b []).trans <|
    (stepE _ (hk1 n a ha) b (by rw [sum1 n a ha]; omega) [] (by simp) d2).trans nilE

lemma C2_val (H5 : HypH5) (n a b : ℕ) (hab : b < a) (ha : a < 3 * n) :
    C2 n a b = A2 n a b ∧ Finite {x : _z18 [n, n, n] // RimAtH3 x a ∧ RimAtH3 x b} ∧
      Subsingleton {x : _z18 [n, n, n] // RimAtH3 x a ∧ RimAtH3 x b} := by
  let e := two_equiv H5 n a b hab ha
  haveI hf : Finite (_z18 (_z14 (_z14 [n, n, n] a) b)) := (lev2 H5 n a b (by omega) hab).1
  have hc : Nat.card (_z18 (_z14 (_z14 [n, n, n] a) b)) ≤ 1 :=
    card5_le H5 _ (len2 n a b ha (by omega))
  haveI : Subsingleton (_z18 (_z14 (_z14 [n, n, n] a) b)) :=
    Finite.card_le_one_iff_subsingleton.mp hc
  exact ⟨Nat.card_congr e, Finite.of_equiv _ e.symm, e.subsingleton⟩

lemma C3_val (H5 : HypH5) (n a b c : ℕ) (hbc : c < b) (hab : b < a) (ha : a < 3 * n) :
    C3 n a b c = A3 n a b c := by
  have hk : 3 ≤ [n, n, n].length ∧ [n, n, n].length ≤ 5 := by simp
  have d1 : ∀ y : _z18 (_z14 [n, n, n] a), ¬ RimAtH3 y a :=
    no_rim _ (hk1 n a ha) a (lev1e H5 n a (by omega))
  have d2 : ∀ z : _z18 (_z14 (_z14 [n, n, n] a) b), ¬ RimAtH3 z b :=
    no_rim _ (hk2 n a b ha (by omega)) b (lev2 H5 n a b (by omega) hab).2
  have d3 : ∀ w : _z18 (_z14 (_z14 (_z14 [n, n, n] a) b) c), ¬ RimAtH3 w c :=
    fun w => _z162 _ (len3 n a b c ha (by omega) (by omega)) w c
  let e : {x : _z18 [n, n, n] // RimAtH3 x a ∧ RimAtH3 x b ∧ RimAtH3 x c} ≃
      _z18 (_z14 (_z14 (_z14 [n, n, n] a) b) c) :=
    (Equiv.subtypeEquivRight (fun x => by simp [AllR])).trans <|
    (stepE [n, n, n] hk a (by rw [hsum3]; omega) [b, c] (by simp; omega) d1).trans <|
    (consE b [c]).trans <|
    (stepE _ (hk1 n a ha) b (by rw [sum1 n a ha]; omega) [c] (by simp; omega) d2).trans <|
    (consE c []).trans <|
    (stepE _ (hk2 n a b ha (by omega)) c (by rw [sum2b n a b ha (by omega)]; omega) []
      (by simp) d3).trans nilE
  exact Nat.card_congr e

/-! ## Fixed points: invariance and the subsingleton argument -/

lemma fix_of_sub {n : ℕ} {P : _z18 [n, n, n] → Prop} (hs : Subsingleton {x // P x})
    (hP : ∀ x, P x → P (_z26 n n x)) (x : _z18 [n, n, n]) (hx : P x) : _z26 n n x = x :=
  congrArg Subtype.val (Subsingleton.elim (⟨_z26 n n x, hP x hx⟩ : {x // P x}) ⟨x, hx⟩)

lemma pair_sub (H5 : HypH5) (n : ℕ) (hn : 0 < n) (q : ℕ) (hq : q < 3 * n) (hlt : q < sig n q) :
    Finite {x : _z18 [n, n, n] // RimAtH3 x q ∧ RimAtH3 x (sig n q)} ∧
      Subsingleton {x : _z18 [n, n, n] // RimAtH3 x q ∧ RimAtH3 x (sig n q)} := by
  obtain ⟨-, hf, hs⟩ := C2_val H5 n (sig n q) q hlt (sig_lt n q hq)
  let e : {x : _z18 [n, n, n] // RimAtH3 x q ∧ RimAtH3 x (sig n q)} ≃
      {x : _z18 [n, n, n] // RimAtH3 x (sig n q) ∧ RimAtH3 x q} :=
    Equiv.subtypeEquivRight (fun x => and_comm)
  exact ⟨Finite.of_equiv _ e.symm, e.subsingleton⟩

lemma pair_fixed (H5 : HypH5) (n : ℕ) (hn : 0 < n) (q : ℕ) (hq : q < 3 * n) (hlt : q < sig n q)
    (x : _z18 [n, n, n]) (h1 : RimAtH3 x q) (h2 : RimAtH3 x (sig n q)) : _z26 n n x = x := by
  obtain ⟨-, hs⟩ := pair_sub H5 n hn q hq hlt
  exact fix_of_sub hs (fun y hy => ⟨(rim_tau n y q hq).mpr hy.2,
    (rim_tau n y (sig n q) (sig_lt n q hq)).mpr (by rw [sig_sig n q hq]; exact hy.1)⟩) x ⟨h1, h2⟩

end DCount
end NanoPatch
namespace NanoPatch
namespace DCount
variable [hF : FlatHyp]
include hF
open RimCount

/-! ## Fixed patches without rim pentagon at a fixed position -/

private abbrev FN (n : ℕ) : Type := {x : _z18 [n, n, n] // _z26 n n x = x ∧ NF n x}

private noncomputable def C2N (n q : ℕ) : ℕ :=
  Nat.card {x : _z18 [n, n, n] // RimAtH3 x q ∧ RimAtH3 x (sig n q) ∧ NF n x}

lemma part3_q (H5 : HypH5) (n : ℕ) (hn : 0 < n) (q : ℕ) (hq : q < 3 * n) :
    Finite {y : FN n // RimAtH3 y.1 q ∧ ∀ q' < q, ¬ RimAtH3 y.1 q'} ∧
    Nat.card {y : FN n // RimAtH3 y.1 q ∧ ∀ q' < q, ¬ RimAtH3 y.1 q'} =
      if q < sig n q then C2N n q else 0 := by
  have hsp := sig_spec n q hq
  by_cases hlt : q < sig n q
  · rw [if_pos hlt]
    obtain ⟨hf, hs⟩ := pair_sub H5 n hn q hq hlt
    have hmin : ∀ x : _z18 [n, n, n], RimAtH3 x q → RimAtH3 x (sig n q) → NF n x →
        ∀ q' < q, ¬ RimAtH3 x q' := by
      intro x h1 h2 h3 q' hq' hr
      have hfix := pair_fixed H5 n hn q hq hlt x h1 h2
      have hr2 := (rim_fix n x hfix q' (by omega)).mp hr
      have hne := nf_nonfix n x h3 q' (by omega) hr
      have hsp' := sig_spec n q' (by omega)
      exact no4 n x q' (sig n q') q (sig n q) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) hr hr2 h1 h2
    let e : {y : FN n // RimAtH3 y.1 q ∧ ∀ q' < q, ¬ RimAtH3 y.1 q'} ≃
        {x : _z18 [n, n, n] // RimAtH3 x q ∧ RimAtH3 x (sig n q) ∧ NF n x} :=
      { toFun := fun y => ⟨y.1.1, y.2.1, (rim_fix n y.1.1 y.1.2.1 q hq).mp y.2.1, y.1.2.2⟩
        invFun := fun x => ⟨⟨x.1, pair_fixed H5 n hn q hq hlt x.1 x.2.1 x.2.2.1, x.2.2.2⟩, x.2.1,
          hmin x.1 x.2.1 x.2.2.1 x.2.2.2⟩
        left_inv := fun y => rfl
        right_inv := fun x => rfl }
    have hfin : Finite {x : _z18 [n, n, n] // RimAtH3 x q ∧ RimAtH3 x (sig n q) ∧ NF n x} :=
      fin_sub (fun x h => ⟨h.1, h.2.1⟩) hf
    exact ⟨Finite.of_equiv _ e.symm, Nat.card_congr e⟩
  · rw [if_neg hlt]
    haveI : IsEmpty {y : FN n // RimAtH3 y.1 q ∧ ∀ q' < q, ¬ RimAtH3 y.1 q'} := ⟨fun y => by
      have h2 := (rim_fix n y.1.1 y.1.2.1 q hq).mp y.2.1
      have hne := nf_nonfix n y.1.1 y.1.2.2 q hq y.2.1
      exact y.2.2 (sig n q) (by omega) h2⟩
    exact ⟨inferInstance, Nat.card_of_isEmpty⟩

lemma part3 (H5 : HypH5) (n : ℕ) (hn : 0 < n) :
    Finite {x : _z18 [n, n, n] // (_z26 n n x = x ∧ NF n x) ∧ ∃ p, RimAtH3 x p} ∧
    Nat.card {x : _z18 [n, n, n] // (_z26 n n x = x ∧ NF n x) ∧ ∃ p, RimAtH3 x p} =
      ∑ q ∈ Finset.range (3 * n), (if q < sig n q then C2N n q else 0) := by
  obtain ⟨hf, hc⟩ := card_min (fun (y : FN n) q => RimAtH3 y.1 q) (3 * n)
    (fun q hq => (part3_q H5 n hn q hq).1)
  beta_reduce at hf hc
  let e : {x : _z18 [n, n, n] // (_z26 n n x = x ∧ NF n x) ∧ ∃ p, RimAtH3 x p} ≃
      {y : FN n // ∃ q < 3 * n, RimAtH3 y.1 q} :=
    (Equiv.subtypeEquivRight (fun x => and_congr_right (fun _ =>
      (⟨fun ⟨p, hp⟩ => ⟨p, rim_lt hp, hp⟩, fun ⟨p, _, hp⟩ => ⟨p, hp⟩⟩ :
        (∃ p, RimAtH3 x p) ↔ ∃ q < 3 * n, RimAtH3 x q)))).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : _z18 [n, n, n] => _z26 n n x = x ∧ NF n x)
        (fun x => ∃ q < 3 * n, RimAtH3 x q)).symm
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans (hc.trans
    (Finset.sum_congr rfl (fun q hq => (part3_q H5 n hn q (Finset.mem_range.mp hq)).2)))⟩

lemma decomp (H5 : HypH5) (n : ℕ) (hn : 0 < n) (q : ℕ) (hq : q < 3 * n) (hlt : q < sig n q) :
    C2 n q (sig n q) = C2N n q + C3 n q (sig n q) (2 * n) +
      (if n % 2 = 0 then C3 n q (sig n q) (n / 2) else 0) := by
  have hf := (pair_sub H5 n hn q hq hlt).1
  have hsp := sig_spec n q hq
  obtain ⟨-, h1⟩ := split_fin (fun x : _z18 [n, n, n] => RimAtH3 x q ∧ RimAtH3 x (sig n q))
    (fun x => RimAtH3 x (2 * n)) (fin_sub (fun x h => h.1) hf) (fin_sub (fun x h => h.1) hf)
  obtain ⟨-, h2⟩ := split_fin
    (fun x : _z18 [n, n, n] => (RimAtH3 x q ∧ RimAtH3 x (sig n q)) ∧ ¬ RimAtH3 x (2 * n))
    (fun x => n % 2 = 0 → ¬ RimAtH3 x (n / 2)) (fin_sub (fun x h => h.1.1) hf)
    (fin_sub (fun x h => h.1.1) hf)
  beta_reduce at h1 h2
  have e1 : Nat.card {x : _z18 [n, n, n] //
      (RimAtH3 x q ∧ RimAtH3 x (sig n q)) ∧ RimAtH3 x (2 * n)} = C3 n q (sig n q) (2 * n) :=
    card_iff (fun x => and_assoc)
  have e2 : Nat.card {x : _z18 [n, n, n] //
      ((RimAtH3 x q ∧ RimAtH3 x (sig n q)) ∧ ¬ RimAtH3 x (2 * n)) ∧
        (n % 2 = 0 → ¬ RimAtH3 x (n / 2))} = C2N n q :=
    card_iff (fun x => ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, nf_def.mpr ⟨c, d⟩⟩,
      fun ⟨a, b, c⟩ => ⟨⟨⟨a, b⟩, (nf_def.mp c).1⟩, (nf_def.mp c).2⟩⟩)
  have e3 : Nat.card {x : _z18 [n, n, n] //
      ((RimAtH3 x q ∧ RimAtH3 x (sig n q)) ∧ ¬ RimAtH3 x (2 * n)) ∧
        ¬ (n % 2 = 0 → ¬ RimAtH3 x (n / 2))} =
      if n % 2 = 0 then C3 n q (sig n q) (n / 2) else 0 := by
    by_cases he : n % 2 = 0
    · rw [if_pos he]
      apply card_iff
      intro x
      constructor
      · rintro ⟨⟨⟨g1, g2⟩, -⟩, g4⟩
        exact ⟨g1, g2, Classical.byContradiction fun g => g4 (fun _ => g)⟩
      · rintro ⟨g1, g2, g3⟩
        refine ⟨⟨⟨g1, g2⟩, fun g0 => no4 n x q (sig n q) (2 * n) (n / 2) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) g1 g2 g0 g3⟩, fun g => g he g3⟩
    · rw [if_neg he]
      exact card_empty (fun x h => h.2 (fun h' => absurd h' he))
  have hC2 : C2 n q (sig n q) =
      Nat.card {x : _z18 [n, n, n] // RimAtH3 x q ∧ RimAtH3 x (sig n q)} := rfl
  rw [hC2, h1, h2, e1, e2, e3]; ring

/-! ## Sums over orbits -/

lemma sumsig (n : ℕ) (g : ℕ → ℕ → ℕ) :
    ∑ q ∈ Finset.range (3 * n), (if q < sig n q then g q (sig n q) else 0) =
      ∑ k ∈ Finset.range n, (if 2 * k < n then g k (n - k) else 0) +
        ∑ k ∈ Finset.range n, (if 0 < k then g (n + k) (n + n + (n - k)) else 0) := by
  rw [show 3 * n = n + n + n by ring, sum3]
  have h2 : ∑ k ∈ Finset.range n, (if n + n + k < sig n (n + n + k) then
      g (n + n + k) (sig n (n + n + k)) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    have := sig_spec n (n + n + k) (by omega)
    rw [if_neg (by omega)]
  rw [h2, add_zero]
  congr 1
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    have h := sig_spec n k (by omega)
    have hs : sig n k = n - k := by omega
    rw [hs]
    by_cases h2 : 2 * k < n
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    have h := sig_spec n (n + k) (by omega)
    by_cases h0 : k = 0
    · subst h0; rw [if_neg (by omega), if_neg (by omega)]
    · have hs : sig n (n + k) = n + n + (n - k) := by omega
      rw [hs, if_pos (by omega), if_pos (by omega)]

lemma cnt_half (n : ℕ) :
    ∑ k ∈ Finset.range n, (if 0 < k ∧ 2 * k ≤ n then 1 else 0) = n / 2 := by
  rw [Finset.sum_boole]
  have h : (Finset.range n).filter (fun k => 0 < k ∧ 2 * k ≤ n) = Finset.Icc 1 (n / 2) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [h]; simp

lemma t2a (H5 : HypH5) (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) :
    (if 2 * k < n then C2 n k (n - k) else 0) = if k = 0 then 1 else 0 := by
  by_cases h0 : k = 0
  · subst h0
    rw [if_pos (by omega), if_pos rfl, Nat.sub_zero, C2_comm, (C2_val H5 n n 0 hn (by omega)).1]
    exact (v2_10 H5 n 0 0 hn hn).trans (if_pos (le_refl 0))
  · rw [if_neg h0]
    by_cases h2 : 2 * k < n
    · rw [if_pos h2, C2_comm, (C2_val H5 n (n - k) k (by omega) (by omega)).1]
      exact v2_00 H5 n (n - k) k (by omega) (by omega)
    · rw [if_neg h2]

lemma t2b (H5 : HypH5) (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) :
    (if 0 < k then C2 n (n + k) (n + n + (n - k)) else 0) =
      if 0 < k ∧ 2 * k ≤ n then 1 else 0 := by
  by_cases h0 : 0 < k
  · rw [if_pos h0, C2_comm, (C2_val H5 n (n + n + (n - k)) (n + k) (by omega) (by omega)).1,
      v2_21 H5 n (n - k) k (by omega) hk]
    split_ifs <;> omega
  · rw [if_neg h0, if_neg (by omega)]

lemma t0a (H5 : HypH5) (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) :
    (if 2 * k < n then C3 n k (n - k) (2 * n) else 0) = if k = 0 then 1 else 0 := by
  by_cases h0 : k = 0
  · subst h0
    rw [if_pos (by omega), if_pos rfl, Nat.sub_zero, C3_rev,
      C3_val H5 n (2 * n) n 0 hn (by omega) (by omega), show 2 * n = n + n + 0 by omega]
    exact (v3_210 n 0 0 0 hn hn hn).trans (if_pos ⟨rfl, rfl⟩)
  · rw [if_neg h0]
    by_cases h2 : 2 * k < n
    · rw [if_pos h2, C3_rev, C3_val H5 n (2 * n) (n - k) k (by omega) (by omega) (by omega),
        show 2 * n = n + n + 0 by omega]
      exact v3_200 n 0 (n - k) k hn (by omega) (by omega)
    · rw [if_neg h2]

lemma t0b (H5 : HypH5) (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) :
    (if 0 < k then C3 n (n + k) (n + n + (n - k)) (2 * n) else 0) = 0 := by
  by_cases h0 : 0 < k
  · rw [if_pos h0, C3_rot,
      C3_val H5 n (n + n + (n - k)) (2 * n) (n + k) (by omega) (by omega) (by omega),
      show 2 * n = n + n + 0 by omega]
    exact v3_221 n (n - k) 0 k (by omega) (by omega) hk
  · rw [if_neg h0]

lemma t1a (H5 : HypH5) (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) (k : ℕ) (hk : k < n) :
    (if 2 * k < n then C3 n k (n - k) (n / 2) else 0) = 0 := by
  by_cases h2 : 2 * k < n
  · rw [if_pos h2, C3_rot]
    by_cases h0 : k = 0
    · subst h0
      rw [Nat.sub_zero, C3_val H5 n n (n / 2) 0 (by omega) (by omega) (by omega)]
      exact v3_100 n 0 (n / 2) 0 hn (by omega) (by omega)
    · rw [C3_val H5 n (n - k) (n / 2) k (by omega) (by omega) (by omega)]
      exact v3_000 n (n - k) (n / 2) k (by omega) (by omega) (by omega)
  · rw [if_neg h2]

lemma t1b (H5 : HypH5) (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) (k : ℕ) (hk : k < n) :
    (if 0 < k then C3 n (n + k) (n + n + (n - k)) (n / 2) else 0) =
      if k = n / 2 then 1 else 0 := by
  by_cases h0 : 0 < k
  · rw [if_pos h0, C3_sw,
      C3_val H5 n (n + n + (n - k)) (n + k) (n / 2) (by omega) (by omega) (by omega),
      v3_210 n (n - k) k (n / 2) (by omega) hk (by omega)]
    split_ifs <;> omega
  · rw [if_neg h0, if_neg (by omega)]

lemma T2 (H5 : HypH5) (n : ℕ) (hn : 0 < n) :
    ∑ q ∈ Finset.range (3 * n), (if q < sig n q then C2 n q (sig n q) else 0) = n / 2 + 1 := by
  rw [sumsig n (C2 n),
    Finset.sum_congr rfl (fun k hk => t2a H5 n hn k (Finset.mem_range.mp hk)),
    Finset.sum_congr rfl (fun k hk => t2b H5 n hn k (Finset.mem_range.mp hk)),
    Finset.sum_ite_eq' (Finset.range n) 0 (fun _ => 1), cnt_half n,
    if_pos (Finset.mem_range.mpr hn)]
  omega

lemma T0 (H5 : HypH5) (n : ℕ) (hn : 0 < n) :
    ∑ q ∈ Finset.range (3 * n), (if q < sig n q then C3 n q (sig n q) (2 * n) else 0) = 1 := by
  refine (sumsig n (fun a b => C3 n a b (2 * n))).trans ?_
  beta_reduce
  rw [Finset.sum_congr rfl (fun k hk => t0a H5 n hn k (Finset.mem_range.mp hk)),
    Finset.sum_congr rfl (fun k hk => t0b H5 n hn k (Finset.mem_range.mp hk)),
    Finset.sum_const_zero, add_zero, Finset.sum_ite_eq' (Finset.range n) 0 (fun _ => 1),
    if_pos (Finset.mem_range.mpr hn)]

lemma T1 (H5 : HypH5) (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) :
    ∑ q ∈ Finset.range (3 * n), (if q < sig n q then C3 n q (sig n q) (n / 2) else 0) = 1 := by
  refine (sumsig n (fun a b => C3 n a b (n / 2))).trans ?_
  beta_reduce
  rw [Finset.sum_congr rfl (fun k hk => t1a H5 n hn he k (Finset.mem_range.mp hk)),
    Finset.sum_congr rfl (fun k hk => t1b H5 n hn he k (Finset.mem_range.mp hk)),
    Finset.sum_const_zero, Finset.sum_ite_eq' (Finset.range n) (n / 2) (fun _ => 1),
    if_pos (Finset.mem_range.mpr (by omega))]

lemma part3_val (H5 : HypH5) (n : ℕ) (hn : 0 < n) :
    (∑ q ∈ Finset.range (3 * n), (if q < sig n q then C2N n q else 0)) + 1 +
      (if n % 2 = 0 then 1 else 0) = n / 2 + 1 := by
  have hpt : ∀ q ∈ Finset.range (3 * n), (if q < sig n q then C2 n q (sig n q) else 0) =
      (if q < sig n q then C2N n q else 0) +
        (if q < sig n q then C3 n q (sig n q) (2 * n) else 0) +
        (if n % 2 = 0 then (if q < sig n q then C3 n q (sig n q) (n / 2) else 0) else 0) := by
    intro q hq
    have hq' := Finset.mem_range.mp hq
    by_cases hlt : q < sig n q
    · simp only [if_pos hlt]
      exact decomp H5 n hn q hq' hlt
    · simp [hlt]
  have h2 := T2 H5 n hn
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, T0 H5 n hn] at h2
  by_cases he : n % 2 = 0
  · have h3 : ∑ q ∈ Finset.range (3 * n),
        (if n % 2 = 0 then (if q < sig n q then C3 n q (sig n q) (n / 2) else 0) else 0) =
        ∑ q ∈ Finset.range (3 * n), (if q < sig n q then C3 n q (sig n q) (n / 2) else 0) :=
      Finset.sum_congr rfl (fun q _ => if_pos he)
    rw [h3, T1 H5 n hn he] at h2
    rw [if_pos he]; omega
  · have h3 : ∑ q ∈ Finset.range (3 * n),
        (if n % 2 = 0 then (if q < sig n q then C3 n q (sig n q) (n / 2) else 0) else 0) = 0 :=
      Finset.sum_eq_zero (fun q _ => if_neg he)
    rw [h3] at h2
    rw [if_neg he]; omega

/-! ## Rim pentagons at the fixed positions -/

lemma L0b_eq (n : ℕ) (hn : 0 < n) : _z14 [n, n, 0, n] (2 * n) = [n, n, 0, 0, n] := by
  simp only [_z14]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]

lemma L1b_eq (a : ℕ) (ha : 0 < a) : _z14 [a, a, 2 * a, 2 * a] a = [a, 0, a, 2 * a, 2 * a] := by
  simp only [_z14]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma fix_f0 (H5 : HypH5)
    (S0 : ∀ b : ℕ, Finite {x : _z18 [b, b, 0, b] // Refl.refl0 b x = x} ∧
      Nat.card {x : _z18 [b, b, 0, b] // Refl.refl0 b x = x} = b / 2 + (if b % 3 = 0 then 0 else 1))
    (n : ℕ) (hn : 0 < n) :
    Finite {x : _z18 [n, n, n] // _z26 n n x = x ∧ RimAtH3 x (2 * n)} ∧
    Nat.card {x : _z18 [n, n, n] // _z26 n n x = x ∧ RimAtH3 x (2 * n)} =
      n / 2 + (if n % 3 = 0 then 0 else 1) := by
  have hE : IsEmpty (_z18 (_z14 [n, n, 0, n] (2 * n))) := by
    rw [L0b_eq n hn]; exact empty5 H5 _ _ _ _ _ (by omega)
  have hd := no_rim [n, n, 0, n] (by simp) (2 * n) hE
  let e : {x : _z18 [n, n, n] // _z26 n n x = x ∧ RimAtH3 x (2 * n)} ≃
      {y : _z18 [n, n, 0, n] // Refl.refl0 n y = y} :=
    (Equiv.subtypeEquivRight (fun x => and_comm)).trans ((Refl.fixEquiv_f0 n hn).trans
      (Equiv.subtypeEquivRight (fun y => ⟨fun h => h.2, fun h => ⟨hd y, h⟩⟩)))
  haveI := (S0 n).1
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans (S0 n).2⟩

lemma fix_f1 (H5 : HypH5)
    (S1 : ∀ a : ℕ, Finite {x : _z18 [a, a, 2 * a, 2 * a] // Refl.refl1 a x = x} ∧
      Nat.card {x : _z18 [a, a, 2 * a, 2 * a] // Refl.refl1 a x = x} = 2 * a)
    (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) :
    Finite {x : _z18 [n, n, n] // _z26 n n x = x ∧ RimAtH3 x (n / 2)} ∧
    Nat.card {x : _z18 [n, n, n] // _z26 n n x = x ∧ RimAtH3 x (n / 2)} = n := by
  obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by omega⟩
  have ha : 0 < a := by omega
  rw [show 2 * a / 2 = a by omega]
  have hE : IsEmpty (_z18 (_z14 [a, a, 2 * a, 2 * a] a)) := by
    rw [L1b_eq a ha]; exact empty5 H5 _ _ _ _ _ (by omega)
  have hd := no_rim [a, a, 2 * a, 2 * a] (by simp) a hE
  let e : {x : _z18 [2 * a, 2 * a, 2 * a] // _z26 (2 * a) (2 * a) x = x ∧ RimAtH3 x a} ≃
      {y : _z18 [a, a, 2 * a, 2 * a] // Refl.refl1 a y = y} :=
    (Equiv.subtypeEquivRight (fun x => and_comm)).trans ((Refl.fixEquiv_f1 a ha).trans
      (Equiv.subtypeEquivRight (fun y => ⟨fun h => h.2, fun h => ⟨hd y, h⟩⟩)))
  haveI := (S1 a).1
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans (S1 a).2⟩

lemma f0f1 (H5 : HypH5) (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) :
    Nat.card {x : _z18 [n, n, n] // (_z26 n n x = x ∧ RimAtH3 x (n / 2)) ∧ RimAtH3 x (2 * n)} = 1 := by
  obtain ⟨hv, -, hs⟩ := C2_val H5 n (2 * n) (n / 2) (by omega) (by omega)
  have hfx : ∀ x : _z18 [n, n, n], RimAtH3 x (2 * n) ∧ RimAtH3 x (n / 2) → _z26 n n x = x :=
    fix_of_sub hs (fun x hx => ⟨(rim_tau n x (2 * n) (by omega)).mpr (by rw [sig_f0 n hn]; exact hx.1),
      (rim_tau n x (n / 2) (by omega)).mpr (by rw [sig_f1 n hn he]; exact hx.2)⟩)
  have h : Nat.card {x : _z18 [n, n, n] // (_z26 n n x = x ∧ RimAtH3 x (n / 2)) ∧ RimAtH3 x (2 * n)} =
      C2 n (2 * n) (n / 2) :=
    card_iff (fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hfx x h, h.2⟩, h.1⟩⟩)
  rw [h, hv, show 2 * n = n + n + 0 by omega]
  exact (v2_20 H5 n 0 (n / 2) hn (by omega)).trans (if_pos (Nat.zero_le _))

lemma partF (H5 : HypH5)
    (S0 : ∀ b : ℕ, Finite {x : _z18 [b, b, 0, b] // Refl.refl0 b x = x} ∧
      Nat.card {x : _z18 [b, b, 0, b] // Refl.refl0 b x = x} = b / 2 + (if b % 3 = 0 then 0 else 1))
    (S1 : ∀ a : ℕ, Finite {x : _z18 [a, a, 2 * a, 2 * a] // Refl.refl1 a x = x} ∧
      Nat.card {x : _z18 [a, a, 2 * a, 2 * a] // Refl.refl1 a x = x} = 2 * a)
    (n : ℕ) (hn : 0 < n) :
    Finite {x : _z18 [n, n, n] // (_z26 n n x = x ∧ ∃ p, RimAtH3 x p) ∧ ¬ NF n x} ∧
    Nat.card {x : _z18 [n, n, n] // (_z26 n n x = x ∧ ∃ p, RimAtH3 x p) ∧ ¬ NF n x} =
      n / 2 + (if n % 3 = 0 then 0 else 1) + (if n % 2 = 0 then n - 1 else 0) := by
  obtain ⟨hf0, hc0⟩ := fix_f0 H5 S0 n hn
  have i1 : ∀ x : _z18 [n, n, n], (((_z26 n n x = x ∧ ∃ p, RimAtH3 x p) ∧ ¬ NF n x) ∧
      RimAtH3 x (2 * n)) ↔ (_z26 n n x = x ∧ RimAtH3 x (2 * n)) := fun x =>
    ⟨fun h => ⟨h.1.1.1, h.2⟩,
     fun h => ⟨⟨⟨h.1, 2 * n, h.2⟩, fun hnf => (nf_def.mp hnf).1 h.2⟩, h.2⟩⟩
  by_cases he : n % 2 = 0
  · obtain ⟨hf1, hc1⟩ := fix_f1 H5 S1 n hn he
    have i2 : ∀ x : _z18 [n, n, n], (((_z26 n n x = x ∧ ∃ p, RimAtH3 x p) ∧ ¬ NF n x) ∧
        ¬ RimAtH3 x (2 * n)) ↔ ((_z26 n n x = x ∧ RimAtH3 x (n / 2)) ∧ ¬ RimAtH3 x (2 * n)) :=
      fun x =>
      ⟨fun h => ⟨⟨h.1.1.1, Classical.byContradiction fun hc =>
          h.1.2 (nf_def.mpr ⟨h.2, fun _ => hc⟩)⟩, h.2⟩,
       fun h => ⟨⟨⟨h.1.1, n / 2, h.1.2⟩, fun hnf => (nf_def.mp hnf).2 he h.1.2⟩, h.2⟩⟩
    obtain ⟨-, hs1⟩ := split_fin (fun x : _z18 [n, n, n] => _z26 n n x = x ∧ RimAtH3 x (n / 2))
      (fun x => RimAtH3 x (2 * n)) (fin_sub (fun x h => h.1) hf1) (fin_sub (fun x h => h.1) hf1)
    beta_reduce at hs1
    have h01 := f0f1 H5 n hn he
    obtain ⟨hfa, hca⟩ := split_fin
      (fun x : _z18 [n, n, n] => (_z26 n n x = x ∧ ∃ p, RimAtH3 x p) ∧ ¬ NF n x)
      (fun x => RimAtH3 x (2 * n)) (fin_iff (fun x => (i1 x).symm) hf0)
      (fin_iff (fun x => (i2 x).symm) (fin_sub (fun x h => h.1) hf1))
    beta_reduce at hfa hca
    refine ⟨hfa, ?_⟩
    rw [hca, card_iff i1, card_iff i2, hc0, if_pos he]
    omega
  · have i2 : ∀ x : _z18 [n, n, n], ¬ (((_z26 n n x = x ∧ ∃ p, RimAtH3 x p) ∧ ¬ NF n x) ∧
        ¬ RimAtH3 x (2 * n)) := fun x h =>
      h.1.2 (nf_def.mpr ⟨h.2, fun h' => absurd h' he⟩)
    haveI : IsEmpty {x : _z18 [n, n, n] // ((_z26 n n x = x ∧ ∃ p, RimAtH3 x p) ∧ ¬ NF n x) ∧
        ¬ RimAtH3 x (2 * n)} := ⟨fun y => i2 y.1 y.2⟩
    obtain ⟨hfa, hca⟩ := split_fin
      (fun x : _z18 [n, n, n] => (_z26 n n x = x ∧ ∃ p, RimAtH3 x p) ∧ ¬ NF n x)
      (fun x => RimAtH3 x (2 * n)) (fin_iff (fun x => (i1 x).symm) hf0) inferInstance
    beta_reduce at hfa hca
    refine ⟨hfa, ?_⟩
    rw [hca, card_iff i1, card_empty i2, hc0, if_neg he]

end DCount

open DCount in
theorem refl_count [FlatHyp]
    (H5 : ∀ a b c d e : ℕ, Finite (_z18 [a, b, c, d, e]) ∧ Nat.card (_z18 [a, b, c, d, e]) =
      if c + d ≥ a ∧ d + e ≥ b ∧ e + a ≥ c ∧ a + b ≥ d ∧ b + c ≥ e then 1 else 0)
    (S0 : ∀ b : ℕ, Finite {x : _z18 [b, b, 0, b] // Refl.refl0 b x = x} ∧
      Nat.card {x : _z18 [b, b, 0, b] // Refl.refl0 b x = x} = b / 2 + (if b % 3 = 0 then 0 else 1))
    (S1 : ∀ a : ℕ, Finite {x : _z18 [a, a, 2 * a, 2 * a] // Refl.refl1 a x = x} ∧
      Nat.card {x : _z18 [a, a, 2 * a, 2 * a] // Refl.refl1 a x = x} = 2 * a)
    (n : ℕ) (hn : 0 < n) :
    Nat.card {x : MarkedRim3PentN n // reflect3RimH3 n x = x} =
      2 * (n / 2) + (if n % 3 = 0 then 0 else 1) + (if n % 2 = 0 then n - 2 else 0) := by
  have e0 : {x : MarkedRim3PentN n // reflect3RimH3 n x = x} ≃
      {x : _z18 [n, n, n] // _z26 n n x = x ∧ ∃ p, RimAtH3 x p} :=
    (Equiv.subtypeEquivRight (fun y : MarkedRim3PentN n =>
      (⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ :
        reflect3RimH3 n y = y ↔ _z26 n n y.1 = y.1))).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x : _z18 [n, n, n] => _z66 x)
      (fun x => _z26 n n x = x)).trans
    (Equiv.subtypeEquivRight (fun x => by
      rw [_z134 (by simp only [List.sum_cons, List.sum_nil]; omega) x]; exact and_comm)))
  rw [Nat.card_congr e0]
  obtain ⟨hf3, hc3⟩ := part3 H5 n hn
  obtain ⟨hfF, hcF⟩ := partF H5 S0 S1 n hn
  have hv := part3_val H5 n hn
  have i3 : ∀ x : _z18 [n, n, n], ((_z26 n n x = x ∧ ∃ p, RimAtH3 x p) ∧ NF n x) ↔
      ((_z26 n n x = x ∧ NF n x) ∧ ∃ p, RimAtH3 x p) := fun x =>
    ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  obtain ⟨-, hc⟩ := split_fin (fun x : _z18 [n, n, n] => _z26 n n x = x ∧ ∃ p, RimAtH3 x p)
    (fun x => NF n x) (fin_iff (fun x => (i3 x).symm) hf3) hfF
  beta_reduce at hc
  rw [hc, card_iff i3, hc3, hcF]
  by_cases he : n % 2 = 0
  · simp only [if_pos he] at hv ⊢; omega
  · simp only [if_neg he] at hv ⊢; omega

end NanoPatch

namespace NanoPatch

theorem refl_bridge (n : ℕ) (hn : 0 < n) :
    Nat.card (Σ c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n),
      MulAction.fixedBy (Equiv.Perm (Fin 3) ⧸ cornerSym n c) (Equiv.swap (0 : Fin 3) 1)) =
      Nat.card {x : MarkedRim3PentN n // reflect3RimH3 n x = x} := by
  letI : MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) := action3H3 n
  obtain ⟨e⟩ := sigma_fixed n hn (Equiv.swap (0 : Fin 3) 1)
  refine (Nat.card_congr e).trans (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_))
  rw [MulAction.mem_fixedBy]
  show d3SmulH3 n (Equiv.swap (0 : Fin 3) 1) x = x ↔ _
  unfold d3SmulH3
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]

end NanoPatch

namespace OMA.R_oeis_a197988_R1_H2_R1_H2_R1
open NanoPatch PowerSeries

def H1 : Prop := ∀ a b c d e : ℕ, Finite (_z18 [a, b, c, d, e]) ∧ Nat.card (_z18 [a, b, c, d, e]) =
  if c + d ≥ a ∧ d + e ≥ b ∧ e + a ≥ c ∧ a + b ≥ d ∧ b + c ≥ e then 1 else 0

def H2 : Prop :=
  (∀ b : ℕ, Finite {x : _z18 [b, b, 0, b] // Refl.refl0 b x = x} ∧
      Nat.card {x : _z18 [b, b, 0, b] // Refl.refl0 b x = x} = b / 2 + (if b % 3 = 0 then 0 else 1)) ∧
  (∀ a : ℕ, Finite {x : _z18 [a, a, 2 * a, 2 * a] // Refl.refl1 a x = x} ∧
      Nat.card {x : _z18 [a, a, 2 * a, 2 * a] // Refl.refl1 a x = x} = 2 * a)

/-- No pentagon: a rooted flat patch with sides `[a, b, c, d, e, f]` exists iff `a + b = d + e` and
`b + c = e + f`, and it is then unique. -/
def H3 : Prop := ∀ a b c d e f : ℕ, Finite (_z18 [a, b, c, d, e, f]) ∧
  Nat.card (_z18 [a, b, c, d, e, f]) = if a + b = d + e ∧ b + c = e + f then 1 else 0


theorem main : H1 → H2 → H3 → OMA.R_oeis_a197988_R1_H2_R1.H2 := by
  intro h5 h2 h3
  haveI : FlatHyp := ⟨h3⟩
  unfold OMA.R_oeis_a197988_R1_H2_R1.H2
  show (PowerSeries.mk fun n : ℕ => if n = 0 then 0 else
      ((Nat.card (Σ c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n),
        MulAction.fixedBy (Equiv.Perm (Fin 3) ⧸ cornerSym n c) (Equiv.swap (0 : Fin 3) 1)) : ℕ) : ℚ)) *
      ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X + X ^ 2)) =
      X * (2 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 4 * X + 1)
  have hc : (fun n : ℕ => if n = 0 then (0 : ℚ) else
      ((Nat.card (Σ c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n),
        MulAction.fixedBy (Equiv.Perm (Fin 3) ⧸ cornerSym n c) (Equiv.swap (0 : Fin 3) 1)) : ℕ) : ℚ)) =
      fun n : ℕ => if n = 0 then 0 else ((A197988GFD.rN n : ℕ) : ℚ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · rw [if_neg h.ne', if_neg h.ne', refl_bridge n h, refl_count h5 h2.1 h2.2 n h]
      congr 1
      unfold A197988GFD.rN
      rw [if_neg h.ne']
      split_ifs <;> omega
  rw [hc]
  exact A197988GFD.series_r


end OMA.R_oeis_a197988_R1_H2_R1_H2_R1
