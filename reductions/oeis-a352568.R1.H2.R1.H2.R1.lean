import OMAReductions.R_oeis_a352568_R1_H2_R1
import Mathlib

/-!
# Normalize one coprime length in the Buratti-Horak-Rosa problem
Credit: @Zihanbubu
Sources: OEIS A352568, arXiv:2205.06004, arXiv:2412.05750.

A single invertible length suffices for the first case. Transport the
shorter circular distances, all the divisor counts and the entire list
of vertices. No orientation of an undirected chord is prescribed.
-/

namespace OMA.R_oeis_a352568_R1_H2_R1_H2_R1
open OMA.S_oeis_a352568

def H1 : Prop :=
  ∀ n : ℕ, 8 < n → ∀ L : Multiset ℕ, L.card = n-1 →
    (∀ s ∈ L, 1 ≤ s ∧ s ≤ n/2) →
    divisorCondition n L → 1 ∈ L → realizable n L

def H2 : Prop :=
  ∀ n : ℕ, 8 < n → ∀ L : Multiset ℕ, L.card = n-1 →
    (∀ s ∈ L, 1 ≤ s ∧ s ≤ n/2) →
    divisorCondition n L → (∀ s ∈ L, ¬ s.Coprime n) → realizable n L

lemma relabel (n k : ℕ) (hk : k.Coprime n) :
    ((List.range n).map (fun x => k*x % n)).Perm (List.range n) := by
  have inj (x y : ℕ) (hx : x < n) (hy : y < n) (h : k*x % n = k*y % n) : x = y :=
    (Nat.ModEq.cancel_left_of_coprime hk.symm h).eq_of_lt_of_lt hx hy
  have nd : ((List.range n).map (fun x => k*x % n)).Nodup :=
    List.nodup_range.map_on fun x hx y hy h =>
      inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) h
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro y
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact Nat.mod_lt _ (by omega)
  · intro hy
    let f : Fin n → Fin n := fun i => ⟨k*i.val % n,Nat.mod_lt _ (by omega)⟩
    have hf : Function.Injective f := fun i j h =>
      Fin.ext (inj _ _ i.isLt j.isLt (congrArg Fin.val h))
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective hf (⟨y,hy⟩ : Fin n)
    exact ⟨x.val,x.isLt,congrArg Fin.val hx⟩

lemma flip (n x y : ℕ) : edgeType n x y = edgeType n y x := by
  unfold edgeType Nat.dist
  omega

lemma oriented {n x y d : ℕ} (hx : x < n) (hy : y < n)
    (h : x + d ≡ y [MOD n]) :
    edgeType n x y = edgeType n 0 (d % n) := by
  have hd := Nat.mod_lt d (show n > 0 by omega)
  change (x+d)%n = y%n at h
  rw [Nat.add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  unfold edgeType Nat.dist
  by_cases a : x+d%n < n
  · rw [Nat.mod_eq_of_lt a] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

lemma scaleEdge {n u v : ℕ} (hu : u < n) (hv : v < n) (k : ℕ) :
    edgeType n (k*u%n) (k*v%n) = edgeType n 0 (k * edgeType n u v % n) := by
  have hn : 0 < n := by omega
  let s := edgeType n u v
  have hs : u + s ≡ v [MOD n] ∨ v + s ≡ u [MOD n] := by
    unfold s edgeType Nat.dist
    rcases (show u + min (u-v+(v-u)) (n-(u-v+(v-u))) = v ∨
      v + min (u-v+(v-u)) (n-(u-v+(v-u))) = u ∨
      u + min (u-v+(v-u)) (n-(u-v+(v-u))) = v+n ∨
      v + min (u-v+(v-u)) (n-(u-v+(v-u))) = u+n by omega) with e|e|e|e
    · left; rw [e]
    · right; rw [e]
    · left; rw [e]; simp [Nat.ModEq]
    · right; rw [e]; simp [Nat.ModEq]
  have key (a b : ℕ) (h : a+s ≡ b [MOD n]) :
      edgeType n (k*a%n) (k*b%n) = edgeType n 0 (k*s%n) := by
    apply oriented (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    have t := h.mul_left k
    rw [mul_add] at t
    exact ((Nat.mod_modEq _ _).add_right _).trans (t.trans (Nat.mod_modEq _ _).symm)
  rcases hs with h|h
  · exact key u v h
  · rw [flip n (k*u%n) (k*v%n)]
    exact key v u h

lemma scaleSteps {n : ℕ} (k : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < n) :
    steps n (l.map (fun x => k*x%n)) =
      (steps n l).map (fun s => edgeType n 0 (k*s%n)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      have h := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      simp only [List.map_cons, steps] at h ⊢
      rw [scaleEdge (hl x (by simp)) (hl y (by simp)), h]

lemma transfer {n : ℕ} (k : ℕ) (hk : k.Coprime n) {L : Multiset ℕ}
    (h : realizable n L) :
    realizable n (L.map (fun s => edgeType n 0 (k*s%n))) := by
  obtain ⟨w,hw,rfl⟩ := h
  refine ⟨w.map (fun x => k*x%n),(hw.map _).trans (relabel n k hk),?_⟩
  rw [scaleSteps k w (fun x hx => List.mem_range.mp (hw.mem_iff.mp hx))]
  rfl

lemma preserve {n d : ℕ} (hd : d ∣ n) (k s : ℕ)
    (hs : d ∣ s) : d ∣ edgeType n 0 (k*s%n) := by
  have ht := ((Nat.mod_modEq (k*s) n).dvd_iff hd).mpr (dvd_mul_of_dvd_right hs k)
  have h' : d ∣ n-(k*s%n) := Nat.dvd_sub hd ht
  unfold edgeType Nat.dist
  simp only [Nat.zero_sub, Nat.sub_zero, zero_add]
  exact (min_choice _ _).elim (fun h => h.symm ▸ ht) (fun h => h.symm ▸ h')

lemma short {n s : ℕ} (hs : s ≤ n/2) : edgeType n 0 s = s := by
  unfold edgeType Nat.dist
  omega

theorem main : H1 → H2 → OMA.R_oeis_a352568_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn L hc hb hd
  by_cases hx : ∃ k ∈ L, k.Coprime n
  · obtain ⟨k,hk,hkn⟩ := hx
    have hpos : 0 < n := by omega
    have h1 : 1 ∈ (List.range n).map (fun x => k*x%n) :=
      (relabel n k hkn).mem_iff.mpr (List.mem_range.mpr (by omega))
    obtain ⟨a,_,ha⟩ := List.mem_map.mp h1
    change k*a%n = 1 at ha
    have inv : k*a ≡ 1 [MOD n] := by
      show k*a%n = 1%n
      rw [ha, Nat.mod_eq_of_lt (by omega : 1 < n)]
    have han : a.Coprime n := Nat.coprime_of_mul_modEq_one k (by rw [mul_comm]; exact inv)
    let f := fun s : ℕ => edgeType n 0 (a*s%n)
    let g := fun s : ℕ => edgeType n 0 (k*s%n)
    have back (s : ℕ) (hs : s ∈ L) : g (f s) = s := by
      have b := (hb s hs).2
      have h := scaleEdge (u := 0) hpos (Nat.mod_lt (a*s) hpos) k
      have e : k*(a*s%n)%n = s := by
        rw [Nat.mul_mod_mod, ← mul_assoc]
        have hm := inv.mul_right s
        rw [one_mul] at hm
        exact ((Nat.mod_modEq _ _).trans hm).eq_of_lt_of_lt (Nat.mod_lt _ hpos) (by omega)
      rw [mul_zero, Nat.zero_mod, e, short b] at h
      exact h.symm
    have hbounds : ∀ s ∈ L.map f, 1 ≤ s ∧ s ≤ n/2 := by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := Multiset.mem_map.mp ht
      constructor
      · by_contra! h
        have he := back s hs
        rw [show f s = 0 by omega] at he
        have e : g 0 = 0 := by simp [g,edgeType,Nat.dist]
        exact (ne_of_gt (hb s hs).1) (he.symm.trans e)
      · have h := Nat.mod_lt (a*s) hpos
        unfold f edgeType Nat.dist
        omega
    have hdiv : divisorCondition n (L.map f) := by
      intro d hd' hdn
      rw [Multiset.filter_map, Multiset.card_map]
      have he : L.filter ((fun j => d ∣ j) ∘ f) = L.filter (fun j => d ∣ j) := by
        apply Multiset.filter_congr
        intro s hs
        change d ∣ f s ↔ d ∣ s
        constructor
        · intro h
          rw [← back s hs]
          exact preserve hdn k (f s) h
        · exact preserve hdn a s
      rw [he]
      exact hd d hd' hdn
    have hone : 1 ∈ L.map f := by
      refine Multiset.mem_map.mpr ⟨k,hk,?_⟩
      unfold f
      rw [mul_comm a k, ha]
      exact short (by omega)
    have hp := h₁ n hn (L.map f) (by rwa [Multiset.card_map]) hbounds hdiv hone
    have hh : realizable n ((L.map f).map g) := transfer k hkn hp
    have hid : (L.map f).map g = L := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr (f := g ∘ f) (g := id) (s := L) rfl back).trans
        (Multiset.map_id _)
    rwa [hid] at hh
  · exact h₂ n hn L hc hb hd (by push Not at hx; exact hx)

end OMA.R_oeis_a352568_R1_H2_R1_H2_R1
