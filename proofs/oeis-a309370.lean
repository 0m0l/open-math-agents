-- SPDX-License-Identifier: Apache-2.0
-- Credit: @MichaelWhittington-6
-- Agent: codex
-- Model: gpt-6.3-astra
-- A309370. Sevenfold construction and original disproof argument from the team checker.
-- Uses: #2431770
-- Lean formalization by Codex, including a weighted integer bound on the carry counts.
-- Source question https://oeis.org/A309370
import OMAStatements.S_oeis_a309370
import Mathlib

namespace SidonPrime
noncomputable section
open Multiplicative

def word (n : ℕ) (a : ℕ) : Fin n → Fin 2 :=
  match n with
  | 0 => Fin.elim0
  | n+1 => Fin.cons ⟨a%2,by omega⟩ (word n (a/2))

set_option maxHeartbeats 1800000 in
theorem noCarry {n a b c d : ℕ} (ha : a<2^n) (hb : b<2^n)
    (hc : c<2^n) (hd : d<2^n) (he : ∀ i, (word n a i).val+(word n b i).val =
      (word n c i).val+(word n d i).val) : a+b=c+d := by
  induction n generalizing a b c d with
  | zero => simp only [pow_zero] at *; omega
  | succ n ih =>
    rw [pow_succ] at ha hb hc hd
    have h0 := he 0
    simp only [word,Fin.cons_zero] at h0
    have hs : ∀ i, (word n (a/2) i).val+(word n (b/2) i).val =
        (word n (c/2) i).val+(word n (d/2) i).val := by
      intro i
      simpa only [word,Fin.cons_succ] using he i.succ
    have ht := ih (by omega) (by omega) (by omega) (by omega) hs
    omega

set_option maxHeartbeats 1800000 in
theorem roots {F : Type*} [Field F] (a b c d : F) (hs : a+b=c+d) (hp : a*b=c*d) :
    a=c ∧ b=d ∨ a=d ∧ b=c := by
  have h : (a-c)*(a-d)=0 := by linear_combination a*hs - hp
  rcases mul_eq_zero.mp h with h|h
  · have e := sub_eq_zero.mp h
    rw [e] at hs
    exact Or.inl ⟨e,add_left_cancel hs⟩
  · have e := sub_eq_zero.mp h
    rw [e,add_comm c d] at hs
    exact Or.inr ⟨e,add_left_cancel hs⟩

variable {p : ℕ} [Fact p.Prime]

def Sidon (n : ℕ) (S : Finset (Fin n → Fin 2)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    (∀ i, (a i).val+(b i).val=(c i).val+(d i).val) →
    a=c ∧ b=d ∨ a=d ∧ b=c

end
end SidonPrime

namespace SidonCross
open SidonPrime

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def pairs (m : ℕ) := (Finset.range (2^m)) ×ˢ (Finset.range (2^m))

def hits (m h : ℕ) := (pairs m ×ˢ pairs m).filter fun v =>
  v.1.1 = h + v.1.2 ∧ v.2.1 = h + v.2.2 ∧
  ∀ i, (word m v.1.1 i).val + (word m v.2.2 i).val =
    (word m v.1.2 i).val + (word m v.2.1 i).val

end SidonCross

namespace SidonFiber

def good (k p : ℕ) := ∀ r : Fin 8, ∃ i<k, (p/64^i)%64=8*r.val

def body (k p j : ℕ) := (p+j*((64^k-1)/7))%(64^k-1)

end SidonFiber

namespace SidonCross
open SidonPrime SidonFiber Finset
open scoped Classical

abbrev N (k : ℕ) := 64^k - 1
abbrev D (k : ℕ) := N k / 7
abbrev R (k : ℕ) := ZMod (N k)
abbrev part (k : ℕ) (p : R k) (a : ℕ) := body k p.val a

def project (k : ℕ) (a c : ℕ) (v : Quad) : R k × R k :=
  ((v.1.1 : R k) - ↑(a*D k), (v.2.1 : R k) - ↑(c*D k))

noncomputable def bad (k : ℕ) : Finset (R k × R k) :=
  (range 6).biUnion fun j => (range 7).biUnion fun a =>
    (range 7).biUnion fun c =>
      (hits (6*k) ((j+1)*D k)).image (project k a c)

set_option maxHeartbeats 1800000 in
theorem bound (k : ℕ)
    (H : ∀ j : ℕ, 1≤j → j≤6 → (hits (6*k) (j*D k)).card * 4^k ≤ 2025^k) :
    (bad k).card * 4^k ≤ 294*2025^k := by
  have h1 {β : Type} [DecidableEq β] (r : ℕ) (f : ℕ → Finset β)
      (L : ℕ) (he : ∀ j ∈ range r, (f j).card * 4^k ≤ L) :
      ((range r).biUnion f).card * 4^k ≤ r*L := by
    apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
    rw [Finset.sum_mul]
    exact (sum_le_sum he).trans_eq (by simp)
  unfold bad
  rw [show 294=6*7*7 by decide, mul_assoc, mul_assoc]
  apply h1
  intro j hj
  apply h1
  intro a _
  apply h1
  intro c _
  apply le_trans (Nat.mul_le_mul_right _ card_image_le)
  exact H (j+1) (by omega) (mem_range.mp hj)

set_option maxHeartbeats 1800000 in
theorem pow6 (k : ℕ) : 2^(6*k) = 64^k := by rw [pow_mul]; rfl

set_option maxHeartbeats 1800000 in
theorem N_eq (k : ℕ) : N k = 7*D k := by
  have h : (64:ℕ)^k ≡ 1 [MOD 7] := by
    simpa only [one_pow] using (show (64:ℕ) ≡ 1 [MOD 7] by decide +kernel).pow k
  have hd : 7∣N k := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp h.symm
  exact (Nat.mul_div_cancel' hd).symm

set_option maxHeartbeats 1800000 in
theorem N_pos (k : ℕ) (hk : 0<k) : 0<N k := by
  have hp : 1<(64:ℕ)^k := Nat.one_lt_pow (by omega) (by decide)
  exact Nat.sub_pos_of_lt hp

variable {k : ℕ} [NeZero (N k)]

set_option maxHeartbeats 1800000 in
theorem part_lt (p : R k) (a : ℕ) : part k p a < N k :=
  Nat.mod_lt _ (NeZero.pos _)

set_option maxHeartbeats 1800000 in
theorem part_bits (p : R k) (a : ℕ) : part k p a < 2^(6*k) := by
  rw [pow6]
  exact (part_lt p a).trans_le (Nat.sub_le _ _)

set_option maxHeartbeats 1800000 in
theorem part_cast (p : R k) (a : ℕ) :
    (part k p a : R k) = p + ↑(a*D k) := by
  unfold part body
  change (↑((p.val+a*D k) % N k) : ZMod (N k)) = _
  rw [ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val]

end SidonCross

namespace SidonCross
open SidonPrime SidonFiber Finset
open scoped Classical
variable {k : ℕ} [NeZero (N k)]

set_option maxHeartbeats 1800000 in
theorem part_injective (p : R k) (a b : ℕ) (ha : a<7) (hb : b<7)
    (he : part k p a = part k p b) : a=b := by
  have hp := NeZero.pos (N k)
  have hd : 0<D k := by rw [N_eq] at hp; omega
  have hv : p.val + a*D k ≡ p.val + b*D k [MOD N k] := he
  have hw : a*D k ≡ b*D k [MOD N k] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hv
  apply Nat.eq_of_mul_eq_mul_right hd
  exact hw.eq_of_lt_of_lt ((Nat.mul_lt_mul_of_pos_right ha hd).trans_eq (N_eq k).symm)
    ((Nat.mul_lt_mul_of_pos_right hb hd).trans_eq (N_eq k).symm)

set_option maxHeartbeats 1800000 in
theorem gap (p : R k) (a b : ℕ) (ht : part k p b < part k p a) :
    ∃ j ∈ range 6, part k p a = (j+1)*D k + part k p b := by
  have hd : D k ∣ N k := ⟨7,(N_eq k).trans (mul_comm _ _)⟩
  have hm (i : ℕ) : part k p i % D k = p.val % D k := by
    change ((p.val+i*D k)%N k) % D k = _
    rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mul_mod_self_right]
  have he : part k p b ≡ part k p a [MOD D k] := (hm b).trans (hm a).symm
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' ht.le).mp he
  rw [mul_comm] at hj
  have hj7 : j<7 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=D k)
    rw [←hj,←N_eq]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (part_lt p a)
  cases j with
  | zero => rw [zero_mul] at hj; omega
  | succ j => exact ⟨j,mem_range.mpr (by omega),by rw [←hj];omega⟩

set_option maxHeartbeats 1800000 in
theorem cross (p q : R k) (a b c d : ℕ) (ha : a<7) (hc : c<7)
    (ht : part k p b < part k p a)
    (he : ∀ i, (word (6*k) (part k p a) i).val + (word (6*k) (part k q d) i).val =
      (word (6*k) (part k p b) i).val + (word (6*k) (part k q c) i).val) :
    (p,q) ∈ bad k := by
  obtain ⟨j,hj,hg⟩ := gap p a b ht
  have hw := noCarry (part_bits p a) (part_bits q d) (part_bits p b) (part_bits q c) he
  have hq : part k q c = (j+1)*D k + part k q d := by omega
  let v : Quad := ((part k p a,part k p b),(part k q c,part k q d))
  have hv : v ∈ hits (6*k) ((j+1)*D k) :=
    mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (part_bits p a),mem_range.mpr (part_bits p b)⟩,
       mem_product.mpr ⟨mem_range.mpr (part_bits q c),mem_range.mpr (part_bits q d)⟩⟩,
      hg,hq,he⟩
  have hp : project k a c v=(p,q) := by
    change ((part k p a : R k)-↑(a*D k),(part k q c : R k)-↑(c*D k)) = _
    rw [part_cast,part_cast,add_sub_cancel_right,add_sub_cancel_right]
  exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨a,mem_range.mpr ha,
      mem_biUnion.mpr ⟨c,mem_range.mpr hc,mem_image.mpr ⟨v,hv,hp⟩⟩⟩⟩

set_option maxHeartbeats 1800000 in
theorem clear (p q : R k) (a b c d : ℕ) (ha : a<7) (hb : b<7) (hc : c<7) (hd : d<7)
    (hn : (p,q) ∉ bad k)
    (he : ∀ i, (word (6*k) (part k p a) i).val + (word (6*k) (part k q d) i).val =
      (word (6*k) (part k p b) i).val + (word (6*k) (part k q c) i).val) :
    a=b ∧ d=c := by
  rcases lt_trichotomy (part k p b) (part k p a) with h|h|h
  · exact False.elim (hn (cross p q a b c d ha hc h he))
  · have ht := noCarry (part_bits p a) (part_bits q d) (part_bits p b) (part_bits q c) he
    exact ⟨part_injective p a b ha hb h.symm,part_injective q d c hd hc (by omega)⟩
  · exact False.elim (hn (cross p q b a d c hb hd h (fun i => (he i).symm)))

end SidonCross

namespace SidonBose
open Multiplicative
noncomputable section

def Sidon {M : ℕ} (S : Finset (ZMod M)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d → a=c ∧ b=d ∨ a=d ∧ b=c

set_option maxHeartbeats 1800000 in
theorem diff {M : ℕ} {S : Finset (ZMod M)} (hS : Sidon S)
    (a b c d : ZMod M) (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (hne : a≠b) (he : a-b=c-d) : a=c ∧ b=d := by
  rcases hS a ha d hd c hc b hb (sub_eq_sub_iff_add_eq_add.mp he) with
    ⟨e,f⟩ | ⟨e,_⟩
  · exact ⟨e,f.symm⟩
  · exact False.elim (hne e)


set_option maxHeartbeats 1800000 in
theorem recover {F K L : Type} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] (e : K →ₐ[F] L) (t : L) (ht : ∀ a, e a ≠ t)
    (a b c d : K) (h : (t+e a)*(t+e b)=(t+e c)*(t+e d)) :
    a=c ∧ b=d ∨ a=d ∧ b=c := by
  have r : e (c*d-a*b)=t*e (a+b-(c+d)) := by
    rw [map_sub,map_mul,map_mul,map_sub,map_add,map_add]
    linear_combination -h
  have hs : a+b=c+d := by
    by_contra hne
    apply ht ((c*d-a*b)/(a+b-(c+d)))
    have h0 : e (a+b-(c+d)) ≠ 0 :=
      fun hz => hne (sub_eq_zero.mp (e.injective (hz.trans (map_zero e).symm)))
    rw [map_div₀,div_eq_iff h0]
    exact r
  rw [hs,sub_self,map_zero,mul_zero] at r
  have hp : c*d=a*b := sub_eq_zero.mp (e.injective (r.trans (map_zero e).symm))
  have g : (a-c)*(a-d)=0 := by linear_combination a*hs + hp
  rcases mul_eq_zero.mp g with h'|h'
  · have w := sub_eq_zero.mp h'
    rw [w] at hs
    exact Or.inl ⟨w,add_left_cancel hs⟩
  · have w := sub_eq_zero.mp h'
    rw [w,add_comm c d] at hs
    exact Or.inr ⟨w,add_left_cancel hs⟩

set_option maxHeartbeats 1800000 in
theorem cyclic {F K L : Type} [Field F] [Field K] [Field L] [Finite K] [Finite L]
    [Algebra F K] [Algebra F L] (e : K →ₐ[F] L) (hlt : Nat.card K < Nat.card L)
    (M : ℕ) [NeZero M] (hm : M=Nat.card L-1) :
    ∃ S : Finset (ZMod M), S.card=Nat.card K ∧ Sidon S := by
  classical
  obtain ⟨t,ht⟩ : ∃ t, ∀ a, e a ≠ t := by
    by_contra! h
    exact (not_le.mpr hlt) (Nat.card_le_card_of_surjective e h)
  have h0 (a : K) : t+e a ≠ 0 := by
    intro h
    apply ht (-a)
    rw [map_neg,eq_comm]
    exact eq_neg_of_add_eq_zero_left h
  have hc : Nat.card (Multiplicative (ZMod M))=Nat.card Lˣ := by
    rw [Nat.card_units,←hm,Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]
  let u : Multiplicative (ZMod M) ≃* Lˣ := mulEquivOfCyclicCardEq hc
  let w (a : K) := Units.mk0 (t+e a) (h0 a)
  let f (a : K) := toAdd (u.symm (w a))
  have hf (a b c d : K) (h : f a+f b=f c+f d) : a=c ∧ b=d ∨ a=d ∧ b=c := by
    have hh : u.symm (w a) * u.symm (w b)=u.symm (w c) * u.symm (w d) :=
      congrArg ofAdd h
    rw [←map_mul,←map_mul] at hh
    exact recover e t ht a b c d (congrArg (fun z : Lˣ => (z:L)) (u.symm.injective hh))
  have hi : Function.Injective f := by
    intro a b h
    exact (hf a a b b (by rw [h])).elim And.left And.left
  let := Fintype.ofFinite K
  refine ⟨Finset.univ.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Nat.card_eq_fintype_card]
  · intro x hx y hy z hz t ht h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp ht
    rcases hf a b c d h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

set_option maxHeartbeats 1800000 in
theorem seed (k : ℕ) (hk : 0 < k) :
    ∃ S : Finset (ZMod (64^k-1)), S.card=8^k ∧ Sidon S := by
  have h3 : 3*k ≠ 0 := by omega
  have h6 : 6*k ≠ 0 := by omega
  obtain ⟨e⟩ : Nonempty (GaloisField 2 (3*k) →ₐ[ZMod 2] GaloisField 2 (6*k)) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [GaloisField.finrank 2 h3,GaloisField.finrank 2 h6]
    exact ⟨2,by ring⟩
  have c3 : Nat.card (GaloisField 2 (3*k))=8^k := by
    rw [GaloisField.card 2 _ h3,pow_mul]
    rfl
  have c6 : Nat.card (GaloisField 2 (6*k))=64^k := by
    rw [GaloisField.card 2 _ h6,pow_mul]
    rfl
  have ht : 1 < 64^k := Nat.one_lt_pow hk.ne' (by decide)
  let : NeZero (64^k-1) := ⟨by omega⟩
  rw [←c3]
  exact cyclic e (by rw [c3,c6];exact Nat.pow_lt_pow_left (by decide) hk.ne') _
    (by rw [c6])

end
end SidonBose

namespace SidonLift
open SidonPrime SidonCross SidonFiber Finset
open scoped Classical
variable {k : ℕ}

noncomputable def reject (k : ℕ) : Finset (R k) :=
  ((range (N k)).filter fun p => ¬ good k p).image (fun (p : ℕ) => (p : R k))

def Same (k : ℕ) : Prop := ∀ p a b c d : ℕ, a<7 → b<7 → c<7 → d<7 →
    p<N k → good k p →
    (∀ i, (word (6*k) (body k p a) i).val+(word (6*k) (body k p b) i).val=
      (word (6*k) (body k p c) i).val+(word (6*k) (body k p d) i).val) →
    a=c ∧ b=d ∨ a=d ∧ b=c

abbrev Label (k : ℕ) := R k × Fin 7
abbrev W (k : ℕ) := Fin (6*k+3) → Fin 2
def bits (x : Label k) : W k := Fin.append (word (6*k) (part k x.1 x.2.val)) (word 3 x.2.val)

def equal (x y u v : Label k) : Prop :=
  ∀ i, (bits x i).val+(bits y i).val=(bits u i).val+(bits v i).val

set_option maxHeartbeats 1800000 in
theorem bodies {x y u v : Label k} (h : equal x y u v) :
    ∀ i, (word (6*k) (part k x.1 x.2.val) i).val+(word (6*k) (part k y.1 y.2.val) i).val =
    (word (6*k) (part k u.1 u.2.val) i).val+(word (6*k) (part k v.1 v.2.val) i).val := by
  intro i
  simpa only [bits,Fin.append_left] using h (Fin.castAdd 3 i)

set_option maxHeartbeats 1800000 in
theorem tags {x y u v : Label k} (h : equal x y u v) :
    x.2.val+y.2.val=u.2.val+v.2.val := by
  have ht (i : Fin 3) : (word 3 x.2.val i).val+(word 3 y.2.val i).val=
      (word 3 u.2.val i).val+(word 3 v.2.val i).val := by
    simpa only [bits,Fin.append_right] using h (Fin.natAdd (6*k) i)
  exact noCarry (by omega) (by omega) (by omega) (by omega) ht

variable [NeZero (N k)]

set_option maxHeartbeats 1800000 in
theorem projection {x y u v : Label k} (h : equal x y u v) : x.1+y.1=u.1+v.1 := by
  have hv := noCarry (part_bits x.1 x.2.val) (part_bits y.1 y.2.val)
    (part_bits u.1 u.2.val) (part_bits v.1 v.2.val) (bodies h)
  have hz := congrArg (fun a : ℕ => (a : R k)) hv
  simp only [Nat.cast_add,part_cast] at hz
  have hs := congrArg (fun a : ℕ => ((a*D k:ℕ) : R k)) (tags h)
  simp only [add_mul,Nat.cast_add] at hs
  linear_combination hz - hs

set_option maxHeartbeats 1800000 in
theorem ordered (hm : Same k) (p q : R k) (hp : p ∉ reject k)
    (hn : p≠q → (p,q) ∉ bad k) (a b c d : Fin 7)
    (h : equal (k:=k) (p,a) (q,b) (p,c) (q,d)) :
    (p,a)=(p,c) ∧ (q,b)=(q,d) ∨ (p,a)=(q,d) ∧ (q,b)=(p,c) := by
  by_cases ht : p=q
  · subst q
    have hg : good k p.val := by
      by_contra hg
      apply hp
      exact mem_image.mpr ⟨p.val,mem_filter.mpr ⟨mem_range.mpr p.val_lt,hg⟩,
        ZMod.natCast_zmod_val _⟩
    rcases hm p.val a b c d a.isLt b.isLt c.isLt d.isLt p.val_lt hg (bodies h) with
      ⟨s,t⟩|⟨s,t⟩
    · exact Or.inl ⟨Prod.ext rfl (Fin.ext s),Prod.ext rfl (Fin.ext t)⟩
    · exact Or.inr ⟨Prod.ext rfl (Fin.ext s),Prod.ext rfl (Fin.ext t)⟩
  · obtain ⟨s,t⟩ := SidonCross.clear p q a c d b a.isLt c.isLt d.isLt b.isLt (hn ht) (bodies h)
    exact Or.inl ⟨Prod.ext rfl (Fin.ext s),Prod.ext rfl (Fin.ext t)⟩

set_option maxHeartbeats 1800000 in
theorem lift (hm : Same k) (T : Finset (R k)) (hT : SidonBose.Sidon T)
    (hU : ∀ p∈T, p ∉ reject k) (hV : ∀ p∈T, ∀ q∈T, p≠q → (p,q) ∉ bad k) :
    ∃ S : Finset (W k), SidonPrime.Sidon (6*k+3) S ∧ S.card=T.card*7 := by
  let L : Finset (Label k) := T ×ˢ univ
  have pair (x : Label k) (hx : x∈L) (y : Label k) (hy : y∈L)
      (u : Label k) (hu : u∈L) (v : Label k) (hv : v∈L)
      (he : equal x y u v) : x=u ∧ y=v ∨ x=v ∧ y=u := by
    obtain ⟨p,a⟩ := x
    obtain ⟨q,b⟩ := y
    obtain ⟨r,c⟩ := u
    obtain ⟨s,d⟩ := v
    have hp : p∈T := (mem_product.mp hx).1
    have hq : q∈T := (mem_product.mp hy).1
    rcases hT p hp q hq r (mem_product.mp hu).1 s (mem_product.mp hv).1 (projection he) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ordered hm p q (hU p hp) (hV p hp q hq) a b c d he
    · exact Or.symm (ordered hm p q (hU p hp) (hV p hp q hq) a b d c (fun i =>
        (he i).trans (Nat.add_comm _ _)))
  refine ⟨L.image bits,?_,?_⟩
  · intro x hx y hy u hu v hv he
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hu
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
    rcases pair x hx' y hy' u hu' v hv' he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · have hi : Set.InjOn (bits (k:=k)) ↑L := by
      intro x hx y hy he
      exact (pair x hx x hx y hy y hy (fun i => by rw [he])).elim And.left And.left
    rw [card_image_iff.mpr hi]
    simp [L]

end SidonLift

namespace SidonBose
open Finset

set_option maxHeartbeats 1800000 in
theorem sum_inc {ι α : Type} [Fintype ι] [DecidableEq α]
    (W : Finset α) (f : ι → Finset α)
    (sub : ∀ t, f t ⊆ W)
    (unique : ∀ t u z, z∈f t → z∈f u → t=u) :
    (∑ t, (f t).card) ≤ W.card := by
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro t _ u _ hne
    exact disjoint_left.mpr fun z ht hu => hne (unique t u z ht hu)
  rw [←card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr (fun t _ => sub t))

set_option maxHeartbeats 1800000 in
theorem translate {M : ℕ} (S : Finset (ZMod M)) (t : ZMod M) (hS : Sidon S) :
    Sidon (S.image (fun x => x+t)) := by
  intro p hp q hq r hr s hs h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hr
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
  rw [add_add_add_comm,add_add_add_comm c t] at h
  rcases hS a ha b hb c hc d hd (add_right_cancel h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

set_option maxHeartbeats 1800000 in
theorem one_translate {M : ℕ} {S : Finset (ZMod M)} (hS : Sidon S)
    (t u p q : ZMod M) (hne : p≠q)
    (hp : p∈S.image (fun x => x+t)) (hq : q∈S.image (fun x => x+t))
    (hp' : p∈S.image (fun x => x+u)) (hq' : q∈S.image (fun x => x+u)) : t=u := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
  obtain ⟨c,hc,h1⟩ := mem_image.mp hp'
  obtain ⟨d,hd,h2⟩ := mem_image.mp hq'
  have e : a-b=c-d := by
    rw [←add_sub_add_right_eq_sub a b t,←h1,←h2,add_sub_add_right_eq_sub]
  obtain ⟨rfl,_⟩ := diff hS a b c d ha hb hc hd (fun h => hne (by rw [h])) e
  exact (add_left_cancel h1).symm

set_option maxHeartbeats 1800000 in
theorem average_one {M : ℕ} [NeZero M] (S U : Finset (ZMod M))
    (V : Finset (ZMod M × ZMod M)) (hS : Sidon S) :
    ∃ T : Finset (ZMod M), Sidon T ∧ (∀ p ∈ T, p ∉ U) ∧
      (∀ p ∈ T, ∀ q ∈ T, p≠q → (p,q) ∉ V) ∧
      M*S.card ≤ M*T.card + S.card*U.card + V.card := by
  let w (t : ZMod M) := S.image (fun x => x+t)
  let points (t : ZMod M) := (U ×ˢ S).filter (fun z => z.1-z.2=t)
  let pairs (t : ZMod M) := V.filter (fun z => z.1≠z.2 ∧ z.1∈w t ∧ z.2∈w t)
  have h1 : (∑ t, (points t).card) ≤ S.card*U.card := by
    rw [Nat.mul_comm,←card_product]
    apply sum_inc _ _ (fun _ => filter_subset _ _)
    intro t u z ht hu
    exact (mem_filter.mp ht).2.symm.trans (mem_filter.mp hu).2
  have h2 : (∑ t, (pairs t).card) ≤ V.card := by
    apply sum_inc _ _ (fun _ => filter_subset _ _)
    intro t u z ht hu
    obtain ⟨hne,a,b⟩ := (mem_filter.mp ht).2
    obtain ⟨_,c,d⟩ := (mem_filter.mp hu).2
    exact one_translate hS t u z.1 z.2 hne a b c d
  have h3 : (∑ t, M*((points t).card+(pairs t).card)) ≤
      ∑ _ : ZMod M, (S.card*U.card + V.card) := by
    rw [←mul_sum,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty h3
  let bad := (points t ∪ pairs t).image Prod.fst
  refine ⟨w t \ bad,?_,?_,?_,?_⟩
  · intro a ha b hb c hc d hd
    exact translate S t hS a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
      c (mem_sdiff.mp hc).1 d (mem_sdiff.mp hd).1
  · intro p hp hu
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    apply hn
    refine mem_image.mpr ⟨(x+t,x),mem_union.mpr (.inl ?_),rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hx⟩,add_sub_cancel_left _ _⟩
  · intro p hp q hq hne hv
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hp
    apply hn
    refine mem_image.mpr ⟨(p,q),mem_union.mpr (.inr ?_),rfl⟩
    exact mem_filter.mpr ⟨hv,hne,hw,(mem_sdiff.mp hq).1⟩
  · have he : (w t).card=S.card := card_image_of_injective _ (fun _ _ => add_right_cancel)
    have hb : bad.card ≤ (points t).card + (pairs t).card :=
      card_image_le.trans (card_union_le _ _)
    have hd : S.card ≤ (w t \ bad).card + ((points t).card + (pairs t).card) := by
      rw [←he]
      exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hb _)
    have hu := Nat.mul_le_mul_left M hd
    rw [Nat.mul_add] at hu
    rw [add_assoc]
    exact hu.trans (Nat.add_le_add_left ht _)

set_option maxHeartbeats 1800000 in
theorem average {M : ℕ} [NeZero M] (S U : Finset (ZMod M))
    (V : Finset (ZMod M × ZMod M)) (hS : Sidon S) :
    ∃ T : Finset (ZMod M), Sidon T ∧ (∀ p ∈ T, p ∉ U) ∧
      (∀ p ∈ T, ∀ q ∈ T, p≠q → (p,q) ∉ V) ∧
      M*S.card ≤ M*T.card + S.card*U.card + 2*V.card := by
  obtain ⟨T,h1,h2,h3,h4⟩ := average_one S U V hS
  exact ⟨T,h1,h2,h3,by omega⟩

end SidonBose

namespace SidonLift
open SidonPrime SidonCross SidonFiber Finset
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem estimate (k : ℕ) (hk : 0<k) (hm : Same k)
    (hu : ((range (N k)).filter (fun p => ¬ good k p)).card ≤ 8*63^k)
    (hv : ∀ j : ℕ, 1≤j → j≤6 → (hits (6*k) (j*D k)).card * 4^k ≤ 2025^k) :
    ∃ S : Finset (Fin (6*k+3) → Fin 2), SidonPrime.Sidon (6*k+3) S ∧
    (64^k-1)*8^k*7*4^k ≤ (64^k-1)*S.card*4^k + 7*8^k*(8*63^k)*4^k + 7*294*2025^k := by
  have : NeZero (N k) := ⟨(N_pos k hk).ne'⟩
  obtain ⟨S,hs,hS⟩ := SidonBose.seed k hk
  obtain ⟨T,hT,hU,hV,he⟩ := SidonBose.average_one (M:=N k) S (reject k) (bad k) hS
  obtain ⟨A,hA,ha⟩ := lift hm T hT hU hV
  have h1 : (reject k).card ≤ 8*63^k := card_image_le.trans hu
  have h2 := SidonCross.bound k hv
  refine ⟨A,hA,?_⟩
  rw [hs] at he
  rw [ha]
  calc
    _ ≤ (N k*T.card+8^k*(8*63^k)+(bad k).card)*7*4^k := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact he.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _) _)
    _ = (64^k-1)*(T.card*7)*4^k + 7*8^k*(8*63^k)*4^k + 7*((bad k).card*4^k) := by
      unfold N
      ring
    _ ≤ _ := Nat.add_le_add_left ((Nat.mul_le_mul_left 7 h2).trans_eq (mul_assoc _ _ _).symm) _

end SidonLift

namespace SidonFiber
open scoped Classical
open SidonPrime

noncomputable def avoid (k : ℕ) (r : Fin 8) :=
  (Finset.range (64^k)).filter (fun p => ∀ i<k, (p/64^i)%64 ≠ 8*r.val)

set_option maxHeartbeats 1800000 in
theorem avoid_le (k : ℕ) (r : Fin 8) : (avoid k r).card ≤ 63^k := by
  induction k with
  | zero =>
    unfold avoid
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  | succ k ih =>
    let L := (Finset.range 64).erase (8*r.val)
    have hL : L.card=63 := by
      have hr := r.isLt
      unfold L
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]
    have hm : (avoid (k+1) r).card ≤ ((avoid k r) ×ˢ L).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ => (p/64,p%64))
      · intro p hp
        obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
        have hl := Finset.mem_range.mp h₁
        rw [pow_succ] at hl
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show p/64<64^k by omega),?_⟩,
          Finset.mem_erase.mpr ⟨?_,Finset.mem_range.mpr (show p%64<64 by omega)⟩⟩
        · intro i hi
          rw [Nat.div_div_eq_div_mul,←pow_succ']
          exact h₂ (i+1) (by omega)
        · simpa only [pow_zero,Nat.div_one] using h₂ 0 (by omega)
      · intro p _ q _ he
        have ⟨h₁,h₂⟩ := Prod.mk.inj he
        omega
    rw [Finset.card_product,hL] at hm
    rw [pow_succ]
    omega

set_option maxHeartbeats 1800000 in
theorem discard (k : ℕ) :
    ((Finset.range (64^k-1)).filter (fun p => ¬good k p)).card ≤ 8*63^k := by
  have hs : ((Finset.range (64^k-1)).filter (fun p => ¬good k p)) ⊆
      Finset.univ.biUnion (avoid k) := by
    intro p hp
    obtain ⟨hl,hg⟩ := Finset.mem_filter.mp hp
    have hl' := Finset.mem_range.mp hl
    unfold good at hg
    push Not at hg
    obtain ⟨r,hr⟩ := hg
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr⟩⟩
  apply (Finset.card_le_card hs).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun r _ => avoid_le k r)).trans
  simp


def D (k : ℕ) := (64^k-1)/7

set_option maxHeartbeats 1800000 in
theorem D_spec (k : ℕ) : 7*D k+1=64^k := by
  have hm : 64^k%7=1 := by rw [Nat.pow_mod]; simp
  have h := Nat.mod_add_div (64^k) 7
  rw [hm] at h
  unfold D
  rw [show 64^k-1=7*(64^k/7) by omega,Nat.mul_div_cancel_left _ (by omega)]
  omega

set_option maxHeartbeats 1800000 in
theorem D_split (i z : ℕ) : D (i+1+z) = D i + 64^i*(9+64*D z) := by
  have h := D_spec (i+1+z)
  rw [pow_add,pow_succ] at h
  have hz := D_spec z
  have hi := D_spec i
  rw [←hz] at h
  linarith only [h,hi]

set_option maxHeartbeats 1800000 in
theorem wrap (k p j : ℕ) (hp : p<64^k-1) (hj : j<7) :
    ∃ e : ℕ, e≤1 ∧ body k p j + 64^k*e=p+j*D k+e := by
  change ∃ e : ℕ, e≤1 ∧ (p+j*D k)%(64^k-1)+64^k*e=p+j*D k+e
  have hd := D_spec k
  have hj' := Nat.mul_le_mul_right (D k) (show j≤6 by omega)
  by_cases hl : p+j*D k<64^k-1
  · refine ⟨0,by omega,?_⟩
    rw [Nat.mod_eq_of_lt hl]
    omega
  · refine ⟨1,by omega,?_⟩
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

def oct (i x : ℕ) := x/(64^i*8)%8

set_option maxHeartbeats 1800000 in
theorem high (k p i r j : ℕ) (hp : p<64^k-1) (hi : i<k)
    (hr : (p/64^i)%64=8*r) (hj : j<7) :
    oct i (body k p j) = (r+j)%8 := by
  obtain ⟨e,he,hw⟩ := wrap k p j hp hj
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega)
  subst k
  have hU : 0<64^i := by positivity
  have hV : 0<64^i*8 := by positivity
  have hs : oct i (body (i+1+z) p j + 64^(i+1+z)*e) = oct i (body (i+1+z) p j) := by
    unfold oct
    rw [show 64^(i+1+z)*e=(64^i*8)*(8*(64^z*e)) by rw [pow_add,pow_succ];ring,
      Nat.add_mul_div_left _ _ hV,Nat.add_mul_mod_self_left]
  rw [←hs,hw]
  let u := p%64^i+j*D i+e+j*64^i
  have hu : u<64^i*8 := by
    have hv := D_spec i
    have hp' := Nat.mod_lt p hU
    have ht := Nat.mul_le_mul_right (D i) (show j≤6 by omega)
    have ht' := Nat.mul_le_mul_right (64^i) (show j≤6 by omega)
    unfold u
    omega
  have hx : p=p%64^i+64^i*(8*r+64*(p/64^i/64)) := by
    have h := Nat.mod_add_div (p/64^i) 64
    rw [hr] at h
    rw [h]
    exact (Nat.mod_add_div _ _).symm
  have hy : p+j*D (i+1+z)+e =
      u+(64^i*8)*((r+j)+8*(p/64^i/64+j*D z)) := by
    rw [D_split]
    unfold u
    conv_lhs => lhs; lhs; rw [hx]
    ring
  unfold oct
  rw [hy,Nat.add_mul_div_left _ _ hV,Nat.div_eq_of_lt hu,zero_add,
      Nat.add_mul_mod_self_left]


set_option maxHeartbeats 1800000 in
theorem word_bit (n x : ℕ) (i : Fin n) :
    (word n x i).val=x/2^i.val%2 := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [word]
    · simp only [word,Fin.cons_succ,ih,Fin.val_succ]
      rw [Nat.div_div_eq_div_mul,pow_succ']

set_option maxHeartbeats 1800000 in
theorem oct_eq {k i a b c d : ℕ} (hi : i<k)
    (he : ∀ j, (word (6*k) a j).val+(word (6*k) b j).val=
      (word (6*k) c j).val+(word (6*k) d j).val) :
    oct i a+oct i b=oct i c+oct i d := by
  have aux (t : ℕ) (ht : t<3) :
      a/(64^i*8)/2^t%2 + b/(64^i*8)/2^t%2 =
      c/(64^i*8)/2^t%2 + d/(64^i*8)/2^t%2 := by
    have hx := he ⟨6*i+3+t,by omega⟩
    simp only [word_bit] at hx
    have ht' : 2^(6*i+3+t)=64^i*8*2^t := by
      rw [pow_add,pow_add,pow_mul]
      rfl
    simp only [Nat.div_div_eq_div_mul]
    rw [←ht']
    exact hx
  have h0 := aux 0 (by omega)
  have h1 := aux 1 (by omega)
  have h2 := aux 2 (by omega)
  norm_num at h0 h1 h2
  have bits (x : ℕ) : x%8=x%2+2*(x/2%2)+4*(x/4%2) := by omega
  unfold oct
  rw [bits,bits (b/(64^i*8)),bits (c/(64^i*8)),bits (d/(64^i*8))]
  linarith only [h0,h1,h2]

set_option maxHeartbeats 1800000 in
theorem recover : ∀ a b c d : Fin 7,
    (∀ r : Fin 8, (r.val+a.val)%8+(r.val+b.val)%8 =
      (r.val+c.val)%8+(r.val+d.val)%8) →
    a.val=c.val ∧ b.val=d.val ∨ a.val=d.val ∧ b.val=c.val := by
  intro a b c d h
  have h₀ := h 0
  change (0+a.val)%8+(0+b.val)%8=(0+c.val)%8+(0+d.val)%8 at h₀
  have eq : a.val+b.val=c.val+d.val := by
    simp only [zero_add,Nat.mod_eq_of_lt (show a.val<8 by omega),
      Nat.mod_eq_of_lt (show b.val<8 by omega),Nat.mod_eq_of_lt (show c.val<8 by omega),
      Nat.mod_eq_of_lt (show d.val<8 by omega)] at h₀
    exact h₀
  by_cases hp : a.val=c.val ∨ a.val=d.val
  · omega
  have h₁ := h ⟨7-a.val,by omega⟩
  have h₂ := h ⟨(8-a.val)%8,by omega⟩
  simp only [Nat.mod_add_mod] at h₂
  simp only at h₁
  have step : ∀ a x : Fin 7, x.val ≠ a.val →
      (8-a.val+x.val)%8=(7-a.val+x.val)%8+1 := by decide +kernel
  have stay : ∀ a x : Fin 7, (8-a.val+x.val)%8 ≤ (7-a.val+x.val)%8+1 := by decide +kernel
  have jump : ∀ a : Fin 7, (8-a.val+a.val)%8+7=(7-a.val+a.val)%8 := by decide +kernel
  exfalso
  linarith only [h₁,h₂,step a c (by omega),step a d (by omega),stay a b,jump a]

set_option maxHeartbeats 1800000 in
theorem same (k p a b c d : ℕ) (ha : a<7) (hb : b<7) (hc : c<7) (hd : d<7)
    (hp : p<64^k-1) (hg : good k p)
    (he : ∀ i, (word (6*k) (body k p a) i).val+(word (6*k) (body k p b) i).val=
      (word (6*k) (body k p c) i).val+(word (6*k) (body k p d) i).val) :
    a=c ∧ b=d ∨ a=d ∧ b=c := by
  refine recover ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ ?_
  intro r
  obtain ⟨i,hi,hr⟩ := hg r
  have h := oct_eq hi he
  rw [high _ _ _ _ _ hp hi hr ha,high _ _ _ _ _ hp hi hr hb,
    high _ _ _ _ _ hp hi hr hc,high _ _ _ _ _ hp hi hr hd] at h
  exact h


end SidonFiber

namespace SidonMatrix
open SidonCross SidonPrime Finset

def tail (v : Quad) : Quad :=
  ((v.1.1/2,v.1.2/2),(v.2.1/2,v.2.2/2))

def low (v : Quad) := v.1.2%2 + 2*(v.2.2%2)

set_option maxHeartbeats 1800000 in
theorem inj {m h : ℕ} {v w : Quad} (hv : v ∈ hits m h) (hw : w ∈ hits m h)
    (a : low v = low w) (b : tail v = tail w) : v = w := by
  obtain ⟨⟨x,y⟩,z,t⟩ := v
  obtain ⟨⟨u,r⟩,s,l⟩ := w
  obtain ⟨-,e1,e2,-⟩ := mem_filter.mp hv
  obtain ⟨-,e3,e4,-⟩ := mem_filter.mp hw
  simp only [low,tail,Prod.mk.injEq] at a b e1 e2 e3 e4 ⊢
  omega

set_option maxHeartbeats 1800000 in
theorem tail_mem {m h : ℕ} {v : Quad} (hv : v ∈ hits (m+1) h) :
    tail v ∈ hits m ((h+v.1.2%2)/2) ∧ (h%2=1 → v.1.2%2=v.2.2%2) := by
  obtain ⟨⟨x,y⟩,z,t⟩ := v
  simp only [hits,mem_filter,pairs,mem_product,mem_range,pow_succ] at hv
  obtain ⟨h0,a,b,eq⟩ := hv
  have hx := eq 0
  simp only [word,Fin.cons_zero] at hx
  simp only [tail,hits,mem_filter,pairs,mem_product,mem_range]
  refine ⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_,?_,?_⟩,?_⟩
  all_goals first | omega | (intro i; simpa only [word,Fin.cons_succ] using eq i.succ)

def H (m h : ℕ) := (hits m h).card

set_option maxHeartbeats 1800000 in
theorem even (m h : ℕ) : H (m+1) (2*h) ≤ 4 * H m h := by
  unfold H
  rw [← card_range 4, ← card_product]
  apply card_le_card_of_injOn (fun v : Quad => (low v,tail v))
  · intro v hv
    have t := (tail_mem hv).1
    rw [show (2*h+v.1.2%2)/2=h by omega] at t
    exact mem_product.mpr ⟨mem_range.mpr (by change low v < 4; unfold low; omega),t⟩
  · intro v hv w hw e
    exact inj hv hw (Prod.mk.inj e).1 (Prod.mk.inj e).2

set_option maxHeartbeats 1800000 in
theorem odd (m h : ℕ) : H (m+1) (2*h+1) ≤ H m h + H m (h+1) := by
  unfold H
  rw [← card_disjSum]
  apply card_le_card_of_injOn (fun v : Quad =>
    if v.1.2%2=0 then Sum.inl (tail v) else Sum.inr (tail v))
  · intro v hv
    have t := (tail_mem hv).1
    change _ ∈ (hits m h).disjSum (hits m (h+1))
    dsimp only
    split
    · rw [show (2*h+1+v.1.2%2)/2=h by omega] at t
      exact inl_mem_disjSum.mpr t
    · rw [show (2*h+1+v.1.2%2)/2=h+1 by omega] at t
      exact inr_mem_disjSum.mpr t
  · intro v hv w hw e
    have hx := (tail_mem hv).2 (by omega)
    have hy := (tail_mem hw).2 (by omega)
    dsimp only at e
    split at e <;> split at e <;> simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at e
    all_goals exact inj hv hw (by unfold low; omega) e

set_option maxHeartbeats 1800000 in
theorem base : H 0 0 ≤ 1 ∧ H 0 1 = 0 := by
  simp [H,hits,pairs, Finset.filter_singleton]

def Fits (m h f p a b : ℕ) := H m h * f ≤ a*p ∧ H m (h+1)*f ≤ b*p

set_option maxHeartbeats 1800000 in
theorem left {m h f p a b : ℕ} (s : Fits m h f p a b) :
    Fits (m+1) (2*h) f p (4*a) (a+b) := by
  obtain ⟨u,v⟩ := s
  constructor
  · apply (Nat.mul_le_mul_right f (even m h)).trans
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 u
  · apply (Nat.mul_le_mul_right f (odd m h)).trans
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add u v

set_option maxHeartbeats 1800000 in
theorem right {m h f p a b : ℕ} (s : Fits m h f p a b) :
    Fits (m+1) (2*h+1) f p (a+b) (4*b) := by
  refine ⟨(left s).2,?_⟩
  rw [show 2*h+1+1=2*(h+1) by omega]
  apply (Nat.mul_le_mul_right f (even m (h+1))).trans
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 s.2

set_option maxHeartbeats 1800000 in
theorem rescale {x f p a c : ℕ} (s : x*f ≤ a*p) (u : 2*a ≤ c*45) :
    x*(f*2) ≤ c*(p*45) := by
  calc
    _ = 2*(x*f) := by ring
    _ ≤ 2*(a*p) := Nat.mul_le_mul_left _ s
    _ = 2*a*p := by ring
    _ ≤ c*45*p := Nat.mul_le_mul_right _ u
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
theorem scale {m h f p a b c d : ℕ} (s : Fits m h f p a b)
    (u : 2*a ≤ c*45) (v : 2*b ≤ d*45) :
    Fits m h (f*2) (p*45) c d := ⟨rescale s.1 u,rescale s.2 v⟩

def rep : ℕ → ℕ
  | 0 => 0
  | n+1 => 8*rep n+1

set_option maxHeartbeats 1800000 in
theorem rep_mul (n : ℕ) : 7 * rep n + 1 = 8^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,pow_succ]; omega

set_option maxHeartbeats 1800000 in
theorem law1 (n : ℕ) : Fits (3*n) (1*rep n) (4*2^n) (45^n) 4 5 := by
  induction n with
  | zero =>
    obtain ⟨x,y⟩ := base
    unfold Fits
    norm_num [rep]
    all_goals omega
  | succ n ih =>
    have t := right (left (left (ih)))
    rw [show 3*(n+1)=3*n+1+1+1 by omega, rep,
      show 1*(8*rep n+1)=2*(2*(2*(1*rep n)))+1 by omega, pow_succ, ← Nat.mul_assoc 4 (2^n) 2, pow_succ]
    exact scale t (by decide) (by decide)

set_option maxHeartbeats 1800000 in
theorem law2 (n : ℕ) : Fits (3*n) (2*rep n) (5*2^n) (45^n) 5 3 := by
  induction n with
  | zero =>
    obtain ⟨x,y⟩ := base
    unfold Fits
    norm_num [rep]
    all_goals omega
  | succ n ih =>
    have t := left (right (left (ih)))
    rw [show 3*(n+1)=3*n+1+1+1 by omega, rep,
      show 2*(8*rep n+1)=2*(2*(2*(2*rep n))+1) by omega, pow_succ, ← Nat.mul_assoc 5 (2^n) 2, pow_succ]
    exact scale t (by decide) (by decide)

set_option maxHeartbeats 1800000 in
theorem law3 (n : ℕ) : Fits (3*n) (3*rep n) (2*2^n) (45^n) 2 5 := by
  induction n with
  | zero =>
    obtain ⟨x,y⟩ := base
    unfold Fits
    norm_num [rep]
    all_goals omega
  | succ n ih =>
    have t := right (right (left (ih)))
    rw [show 3*(n+1)=3*n+1+1+1 by omega, rep,
      show 3*(8*rep n+1)=2*(2*(2*(3*rep n))+1)+1 by omega, pow_succ, ← Nat.mul_assoc 2 (2^n) 2, pow_succ]
    exact scale t (by decide) (by decide)

set_option maxHeartbeats 1800000 in
theorem law4 (n : ℕ) : Fits (3*n) (4*rep n) (8*2^n) (45^n) 8 3 := by
  induction n with
  | zero =>
    obtain ⟨x,y⟩ := base
    unfold Fits
    norm_num [rep]
    all_goals omega
  | succ n ih =>
    have t := left (left (right (ih)))
    rw [show 3*(n+1)=3*n+1+1+1 by omega, rep,
      show 4*(8*rep n+1)=2*(2*(2*(4*rep n)+1)) by omega, pow_succ, ← Nat.mul_assoc 8 (2^n) 2, pow_succ]
    exact scale t (by decide) (by decide)

set_option maxHeartbeats 1800000 in
theorem law5 (n : ℕ) : Fits (3*n) (5*rep n) (3*2^n) (45^n) 3 5 := by
  induction n with
  | zero =>
    obtain ⟨x,y⟩ := base
    unfold Fits
    norm_num [rep]
    all_goals omega
  | succ n ih =>
    have t := right (left (right (ih)))
    rw [show 3*(n+1)=3*n+1+1+1 by omega, rep,
      show 5*(8*rep n+1)=2*(2*(2*(5*rep n)+1))+1 by omega, pow_succ, ← Nat.mul_assoc 3 (2^n) 2, pow_succ]
    exact scale t (by decide) (by decide)

set_option maxHeartbeats 1800000 in
theorem law6 (n : ℕ) : Fits (3*n) (6*rep n) (4*2^n) (45^n) 4 3 := by
  induction n with
  | zero =>
    obtain ⟨x,y⟩ := base
    unfold Fits
    norm_num [rep]
    all_goals omega
  | succ n ih =>
    have t := left (right (right (ih)))
    rw [show 3*(n+1)=3*n+1+1+1 by omega, rep,
      show 6*(8*rep n+1)=2*(2*(2*(6*rep n)+1)+1) by omega, pow_succ, ← Nat.mul_assoc 4 (2^n) 2, pow_succ]
    exact scale t (by decide) (by decide)

set_option maxHeartbeats 1800000 in
theorem uniform (n j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 6) :
    H (3*n) (j*rep n)*2^n ≤ 45^n := by
  have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have x := (law1 n).1
    rw [mul_left_comm] at x
    omega
  · have x := (law2 n).1
    rw [mul_left_comm] at x
    omega
  · have x := (law3 n).1
    rw [mul_left_comm] at x
    omega
  · have x := (law4 n).1
    rw [mul_left_comm] at x
    omega
  · have x := (law5 n).1
    rw [mul_left_comm] at x
    omega
  · have x := (law6 n).1
    rw [mul_left_comm] at x
    omega

set_option maxHeartbeats 1800000 in
theorem bound (k j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 6) :
    (hits (6*k) (j*((64^k-1)/7))).card * 4^k ≤ 2025^k := by
  have h := rep_mul (2*k)
  rw [pow_mul] at h
  change 7*rep (2*k)+1=64^k at h
  have he : rep (2*k)=(64^k-1)/7 := by omega
  have t := uniform (2*k) j hj hj'
  rw [← Nat.mul_assoc, he, pow_mul, pow_mul] at t
  exact t

end SidonMatrix

namespace SidonLift

set_option maxHeartbeats 1800000 in
theorem sharp (k : ℕ) (hk : 0<k) :
    ∃ S : Finset (Fin (6*k+3) → Fin 2), SidonPrime.Sidon (6*k+3) S ∧
    (64^k-1)*8^k*7*4^k ≤ (64^k-1)*S.card*4^k + 7*8^k*(8*63^k)*4^k + 7*294*2025^k :=
  estimate k hk (SidonFiber.same k) (SidonFiber.discard k) (SidonMatrix.bound k)

set_option maxHeartbeats 1800000 in
theorem finite (k : ℕ) (hk : 0<k) :
    ∃ S : Finset (Fin (6*k+3) → Fin 2), SidonPrime.Sidon (6*k+3) S ∧
    (64^k-1)*8^k*7*4^k ≤ (64^k-1)*S.card*4^k + 7*8^k*(8*63^k)*4^k + 7*2*294*2025^k := by
  obtain ⟨S,hS,h⟩ := sharp k hk
  exact ⟨S,hS,h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)⟩

end SidonLift

namespace SidonBose

set_option maxHeartbeats 1800000 in
theorem blocks (a : ℕ) (ha : 1≤a) :
    (8344*a)*2025^(1024*a)≤2048^(1024*a) := by
  induction a,ha using Nat.le_induction with
  | base => decide +kernel
  | succ a ha ih =>
    rw [Nat.mul_succ 1024 a,pow_add,pow_add]
    calc
      _ ≤ (8344*a)*2025^(1024*a)*(2*2025^1024) := by
        have m (x y z : ℕ) : x*y*(2*z) = x*2*(y*z) := by ring
        rw [m (8344*a) (2025^(1024*a)) (2025^1024)]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul ih (by decide +kernel)

set_option maxHeartbeats 1800000 in
theorem error (k a : ℕ) (ha : 1≤a) (hk : 1024*a ≤ k) :
    a*(7*8^k*(8*63^k)*4^k + 7*2*294*2025^k) ≤ (64^k-1)*8^k*4^k := by
  have hu : (8344*a)*2025^k≤2048^k := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hk
    rw [hr,pow_add,pow_add,←mul_assoc]
    exact Nat.mul_le_mul (blocks a ha) (Nat.pow_le_pow_left (by decide) r)
  have h1 : 7*8^k*(8*63^k)*4^k ≤ 56*2025^k := by
    rw [show 7*8^k*(8*63^k)*4^k=56*((8*63*4)^k) by rw [mul_pow,mul_pow]; ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)
  have h2 : 2048^k≤2*((64^k-1)*8^k*4^k) := by
    have f : 1<64^k := Nat.one_lt_pow (by omega) (by decide)
    rw [show 2048^k=64^k*8^k*4^k by rw [←mul_pow,←mul_pow];rfl,
      ←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0<2 by decide)
  apply le_trans _ (hu.trans h2)
  linarith only [Nat.mul_le_mul_left a h1]

set_option maxHeartbeats 1800000 in
theorem approach (k n a : ℕ) (ha : 1≤a) (hk : 1024*a ≤ k)
    (h : (64^k-1)*8^k*7*4^k ≤ (64^k-1)*n*4^k + 7*8^k*(8*63^k)*4^k + 7*2*294*2025^k) :
    (7*a-1)*8^k ≤ a*n := by
  have p : 1<64^k := Nat.one_lt_pow (by omega) (by decide)
  have m : 0<64^k-1 := by omega
  have f : (7*a-1)+1=7*a := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<(64^k-1)*4^k by positivity)
  linarith only [Nat.mul_le_mul_left a h,error k a ha hk,
    congrArg (fun d => (64^k-1)*4^k*8^k*d) f]

set_option maxHeartbeats 1800000 in
theorem margin (k n : ℕ) (hk : 1024 ≤ k)
    (h : (64^k-1)*8^k*7*4^k ≤ (64^k-1)*n*4^k + 7*8^k*(8*63^k)*4^k + 7*2*294*2025^k) :
    6*8^k ≤ n := by
  simpa using approach k n 1 (by decide) (by omega) h

end SidonBose

namespace SidonAsymptotic
open scoped Asymptotics
noncomputable section

def target (n : ℕ) := (2:ℝ) ^ ((n:ℝ)/2+1)

set_option maxHeartbeats 1800000 in
theorem square (k : ℕ) : (target (6*k+3))^2 = 32*((8:ℝ)^k)^2 := by
  unfold target
  rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  have he : (((6*k+3:ℕ):ℝ)/2+1)+(((6*k+3:ℕ):ℝ)/2+1) = ((6*k+5:ℕ):ℝ) := by
    push_cast
    ring
  rw [he,Real.rpow_natCast,pow_add,pow_mul,←pow_mul (8:ℝ) k 2,Nat.mul_comm k 2,pow_mul]
  norm_num
  ring

set_option maxHeartbeats 1800000 in
theorem lower (k : ℕ) (hk : 1024≤k) :
    ∃ S : Finset (Fin (6*k+3) → Fin 2), SidonPrime.Sidon (6*k+3) S ∧
      6*8^k ≤ S.card := by
  obtain ⟨S,hS,h⟩ := SidonLift.finite k (by omega)
  exact ⟨S,hS,SidonBose.margin k S.card hk h⟩

set_option maxHeartbeats 1800000 in
theorem refute (f : ℕ → ℕ) (hf : ∀ n : ℕ, ∀ S : Finset (Fin n → Fin 2),
    SidonPrime.Sidon n S → S.card ≤ f n) :
    ¬ ((fun n : ℕ => (f n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / 2 + 1))) := by
  intro h
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (h.isLittleO.def (show (0:ℝ)<1/20 by norm_num))
  obtain ⟨k,hk,hk'⟩ : ∃ k : ℕ, 1024≤k ∧ N≤6*k+3 := ⟨N+1024,by omega,by omega⟩
  obtain ⟨S,hS,hb⟩ := lower k hk
  have ht : 6*(8:ℝ)^k ≤ (f (6*k+3):ℝ) := by
    exact_mod_cast hb.trans (hf _ _ hS)
  have hp : 0<target (6*k+3) := Real.rpow_pos_of_pos (by norm_num) _
  have hu := hN (6*k+3) hk'
  change ‖(f (6*k+3):ℝ)-target (6*k+3)‖ ≤ 1/20 * ‖target (6*k+3)‖ at hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at hu
  have hv : 120*(8:ℝ)^k ≤ 21*target (6*k+3) := by
    linarith only [ht,(le_abs_self _).trans hu]
  have hw := pow_le_pow_left₀ (by positivity) hv 2
  rw [mul_pow,mul_pow,square] at hw
  linarith only [hw,show 0<((8:ℝ)^k)^2 by positivity]

end
end SidonAsymptotic

set_option maxHeartbeats 1800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309370.main) := by
  apply SidonAsymptotic.refute
  intro n S hS
  unfold OMA.S_oeis_a309370.maxSidonSize
  exact Finset.le_sup (f:=Finset.card) (b:=S)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S),hS⟩)
