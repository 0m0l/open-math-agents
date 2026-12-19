import OMAReductions.R_arxiv_2402_01471_R2_H4_R1_H2_R1_H3_R1
namespace H4Base11RootA
open List (flatMap filter map)
open Fin (divNat modNat)

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2
-- Lemma 13: two different increasing pairs with equal sums are nested.
private def nested_collision {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
   (p q : Fin k × Fin k) (hn : p ≠ q)
   (he : a p.1 + a p.2 = a q.1 + a q.2) :
   (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
 rcases lt_trichotomy p.1 q.1 with h | h | h
 · left
   refine ⟨h, ?_⟩
   have hh := hs h
   apply hs.lt_iff_lt.mp
   omega
 · have ht : p.2 = q.2 := hs.injective (by rw [h] at he; omega)
   exact False.elim (hn (Prod.ext h ht))
 · right
   refine ⟨h, ?_⟩
   have hh := hs h
   apply hs.lt_iff_lt.mp
   omega
private def adj (a : Fin 11 → ℕ) (hs : StrictMono a) :
   a 0 < a 1 ∧ a 1 < a 2 ∧ a 2 < a 3 ∧ a 3 < a 4 ∧ a 4 < a 5 ∧ a 5 < a 6 ∧ a 6 < a 7 ∧ a 7 < a 8 ∧ a 8 < a 9 ∧ a 9 < a 10 :=
 ⟨hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel)⟩
-- Lemma 15: primitive integer scaling, using an integral scale.
private def primitive_scale {k : ℕ} (a v : Fin k → ℕ) (d : ℕ)
   (hg : (Finset.univ.image a).gcd id = 1)
   (hv : ∀ i, a i = v i * d) : a = v := by
 have hd : d ∣ (Finset.univ.image a).gcd id := Finset.dvd_gcd_iff.mpr (by
   intro x hx
   obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
   change d ∣ a i
   rw [hv i]
   exact dvd_mul_left d (v i))
 rw [hg] at hd
 have hd := Nat.eq_one_of_dvd_one hd
 funext i
 rw [hv i, hd, Nat.mul_one]
private def terminal (a v : Fin 11 → ℕ) (d : ℕ)
   (hg : (Finset.univ.image a).gcd id = 1) (hl : 17 ≤ a 10)
   (hb : (restrictedSumset (Finset.univ.image a)).card < 26)
   (hv : ∀ i, a i = v i * d)
   (hc : v 10 < 17 ∨ 26 ≤ (restrictedSumset (Finset.univ.image v)).card):False:=by
 have he := primitive_scale a v d hg hv
 subst a
 rcases hc with hc | hc <;> omega


open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2
private def collision_auto {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
   (P : List (Fin k × Fin k)) (hn : P.Nodup) (hv : ∀ p ∈ P, p.1 < p.2)
   (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
   ∃ p ∈ P, ∃ q ∈ P, p.1 < q.1 ∧ q.2 < p.2 ∧
     a p.1+a p.2=a q.1+a q.2 := by
 have hcard : (restrictedSumset (Finset.univ.image a)).card < P.toFinset.card := by
   rwa [List.toFinset_card_of_nodup hn]
 obtain ⟨p, hp, q, hq, hne, he⟩ :=
   Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
     (f := fun p => a p.1 + a p.2) (by
       intro p hp
       have hp := List.mem_toFinset.mp hp
       exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.1, by simp, rfl⟩)
         (Finset.mem_image.mpr ⟨p.2, by simp, rfl⟩) (hs (hv p hp)).ne)
 have hp := List.mem_toFinset.mp hp
 have hq := List.mem_toFinset.mp hq
 rcases nested_collision a hs p q hne he with h | h
 · exact ⟨p,hp,q,hq,h.1,h.2,he⟩
 · exact ⟨q,hq,p,hp,h.1,h.2,he.symm⟩


open OMA.S_arxiv_2402_01471
private def decoded_injective {k : ℕ} :
   Function.Injective (fun p : Fin (k*k) => (p.divNat,p.modNat)) := by
 intro p q he
 have hd := congrArg (fun z : Fin k × Fin k => z.1.val) he
 have hm := congrArg (fun z : Fin k × Fin k => z.2.val) he
 change p.val/k=q.val/k at hd
 change p.val%k=q.val%k at hm
 apply Fin.ext
 have hp := Nat.mod_add_div p.val k
 have hq := Nat.mod_add_div q.val k
 rw [hd,hm] at hp
 omega
private def hit {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
   (P : List (Fin (k*k)))
   (hn : P.Nodup)
   (hv : ∀ p ∈ P, p.divNat < p.modNat)
   (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
   ∃ r ∈ P.flatMap (fun p =>
     (P.filter fun q => p.divNat < q.divNat ∧ q.modNat < p.modNat).map
       (fun q => (p.divNat,q.divNat,q.modNat,p.modNat))),
     a r.1+a r.2.2.2=a r.2.1+a r.2.2.1 := by
 obtain ⟨p,hp,q,hq,hi,hj,he⟩ := collision_auto a hs
   (P.map fun p => (p.divNat,p.modNat)) (List.Nodup.map decoded_injective hn) (by
     intro p hp
     obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
     exact hv q hq) (by simpa using hb)
 obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
 obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
 refine ⟨(u.divNat,v.divNat,v.modNat,u.modNat), ?_, he⟩
 apply List.mem_flatMap.mpr
 refine ⟨u,hu,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
 exact List.mem_filter.mpr ⟨hv, by simpa using And.intro hi hj⟩



private def pair_count {k : ℕ} (a : Fin k → ℕ) (P : List (Fin (k*k)))
   (hv : ∀ p ∈ P, a p.divNat ≠ a p.modNat)
   (hn : (P.map fun p => a p.divNat+a p.modNat).Nodup) :
   P.length ≤ (restrictedSumset (Finset.univ.image a)).card := by
 have he : (P.map fun p => a p.divNat+a p.modNat).toFinset.card=P.length := by
   rw [List.toFinset_card_of_nodup hn,List.length_map]
 rw [← he]
 apply Finset.card_le_card
 intro s hs
 obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
 exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.divNat,by simp,rfl⟩)
   (Finset.mem_image.mpr ⟨p.modNat,by simp,rfl⟩) (hv p hp)
private def third_left (a : Fin 11 → ℕ) (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
   a 0+a 3=a 1+a 2 := by
 obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 3 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 1 1 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 2 2 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def generation_left (a : Fin 11 → ℕ) (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
   a 0+a 5=a 1+a 2 ∨ a 0+a 5=a 1+a 3 ∨ a 0+a 5=a 1+a 4 ∨ a 0+a 5=a 2+a 3 ∨ a 0+a 5=a 2+a 4 ∨ a 0+a 5=a 3+a 4 := by
 obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 5 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 1 3 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 2 4 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def third_right (a : Fin 11 → ℕ) (hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q) :
   a 7+a 10=a 8+a 9 := by
 obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 7 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 8 8 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 9 9 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def fourth_right (a : Fin 11 → ℕ) (hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q) :
   a 6+a 10=a 7+a 8 ∨ a 6+a 10=a 7+a 9 ∨ a 6+a 10=a 8+a 9 := by
 obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 6 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 7 8 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 8 9 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def generation_right (a : Fin 11 → ℕ) (hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q) :
   a 5+a 10=a 6+a 7 ∨ a 5+a 10=a 6+a 8 ∨ a 5+a 10=a 6+a 9 ∨ a 5+a 10=a 7+a 8 ∨ a 5+a 10=a 7+a 9 ∨ a 5+a 10=a 8+a 9 := by
 obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 5 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 6 8 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 7 9 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def mem_restricted {A : Finset ℕ} {s : ℕ} :
   s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
 simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter,
   Prod.exists]
 aesop
private def reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
   (A.image (fun a => l - a)).card = A.card := by
 apply Finset.card_image_of_injOn
 intro a ha b hb he
 dsimp at he
 have := hA a ha
 have := hA b hb
 omega
private def restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
   restrictedSumset (A.image (fun a => l - a)) =
     (restrictedSumset A).image (fun s => 2 * l - s) := by
 ext s
 constructor
 · intro hs
   obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
   obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
   obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
   have hxL := hA x hx
   have hyL := hA y hy
   exact Finset.mem_image.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
 · intro hs
   obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
   obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
   have haL := hA a ha
   have hbL := hA b hb
   exact mem_restricted.mpr ⟨l-a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
     l-b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩
private def reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
   (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
 rw [restricted_reflect A l hA]
 apply reflect_card
 intro s hs
 obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
 have := hA a ha
 have := hA b hb
 omega
private def reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
   (hA : ∀ a ∈ A, a ≤ l) :
   (A.image (fun a => l-a)).gcd id = A.gcd id := by
 apply Nat.dvd_antisymm
 · apply Finset.dvd_gcd_iff.mpr
   intro a ha
   have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
   have haR : l-a ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨a,ha,rfl⟩
   have hdl := Finset.gcd_dvd hlR (f := id)
   have hda := Finset.gcd_dvd haR (f := id)
   have hh := Nat.dvd_sub hdl hda
   simpa only [id_eq, Nat.sub_sub_self (hA a ha)] using hh
 · apply Finset.dvd_gcd_iff.mpr
   intro a ha
   obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
   exact Nat.dvd_sub (Finset.gcd_dvd hl (f := id)) (Finset.gcd_dvd hb (f := id))
private def cases_of_mem {α : Type*} (p : α → Prop) (L : List α)
    (h : ∃ x ∈ L, p x) : L.foldr (fun x rest => p x ∨ rest) False := by
  revert h
  induction L with
  | nil => intro h; obtain ⟨x,hx,_⟩ := h; cases hx
  | cons x xs ih =>
    intro h
    rcases (List.exists_mem_cons_iff p x xs).mp h with hx | hx
    · exact Or.inl hx
    · exact Or.inr (ih hx)

private def nodupCertificate {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupCertificate xs

private def nodupCertificate_sound {α : Type*} [BEq α] [LawfulBEq α]
    (L : List α) (h : nodupCertificate L = true) : L.Nodup := by
  revert h
  induction L with
  | nil => intro h; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    change (!xs.contains x && nodupCertificate xs) = true at h
    obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h
    exact List.nodup_cons.mpr ⟨by simpa using hx, ih ht⟩

private def collision_explicit {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin k × Fin k)) (R : List (Fin k × Fin k × Fin k × Fin k))
    (hn : nodupCertificate P = true)
    (hv : P.all (fun p => decide (p.1 < p.2)) = true)
    (hc : P.all (fun p => P.all (fun q =>
      !(decide (p.1 < q.1) && decide (q.2 < p.2)) || R.contains (p.1,q.1,q.2,p.2))) = true)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    R.foldr (fun r rest => (a r.1+a r.2.2.2=a r.2.1+a r.2.2.1) ∨ rest) False := by
  obtain ⟨p,hp,q,hq,hi,hj,he⟩ := collision_auto a hs P (nodupCertificate_sound P hn)
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp hv p hp)) hb
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hc p hp) q hq
  have hr : (p.1,q.1,q.2,p.2) ∈ R := by simpa [hi,hj] using hc
  exact cases_of_mem _ R ⟨(p.1,q.1,q.2,p.2),hr,he⟩

private def pair_bound {k : ℕ} (a : Fin k → ℕ) (P : List (Fin k × Fin k))
    (hv : ∀ p ∈ P, a p.1 ≠ a p.2)
    (hn : (P.map fun p => a p.1+a p.2).Nodup) :
    P.length ≤ (restrictedSumset (Finset.univ.image a)).card := by
  have he : (P.map fun p => a p.1+a p.2).toFinset.card=P.length := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
  rw [← he]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.1,by simp,rfl⟩)
    (Finset.mem_image.mpr ⟨p.2,by simp,rfl⟩) (hv p hp)

section Nodes
variable (a : Fin 11 → ℕ)
 (H : Unit → StrictMono a ∧ a 0=0 ∧ (Finset.univ.image a).gcd id=1 ∧
   17 ≤ a 10 ∧ (restrictedSumset (Finset.univ.image a)).card < 26 ∧
   (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) ∧ (∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q))
include H
private def mirror_context :
   ∃ b : Fin 11 → ℕ, (Unit → StrictMono b ∧ b 0=0 ∧ (Finset.univ.image b).gcd id=1 ∧
   17 ≤ b 10 ∧ (restrictedSumset (Finset.univ.image b)).card < 26 ∧
   (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ b 0+b i=b p+b q) ∧ (∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ b i+b 10=b p+b q)) ∧ ∀ i : Fin 11, b i+a i.rev=a 10 := by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 let b : Fin 11 → ℕ := fun i => a 10-a i.rev
 have hm (i : Fin 11) : b i+a i.rev=a 10 := by
   apply Nat.sub_add_cancel
   exact hs.monotone (Fin.le_last _)
 have hsb : StrictMono b := by
   intro i j hij
   have hh := hs (Fin.rev_lt_rev.mpr hij)
   have hi := hm i
   have hj := hm j
   omega
 have hzb : b 0=0 := by
   have hh := hm 0
   change b 0+a 10=a 10 at hh
   omega
 have htb : b 10=a 10 := by
   have hh := hm 10
   change b 10+a 0=a 10 at hh
   omega
 have hA : Finset.univ.image b = (Finset.univ.image a).image (fun x => a 10-x) := by
   ext x
   simp only [Finset.mem_image, Finset.mem_univ, true_and]
   constructor
   · rintro ⟨i,rfl⟩
     exact ⟨a i.rev,⟨i.rev,rfl⟩,rfl⟩
   · rintro ⟨_,⟨i,rfl⟩,rfl⟩
     refine ⟨i.rev,?_⟩
     dsimp [b]
     rw [Fin.rev_rev]
 have hbound : ∀ x ∈ Finset.univ.image a, x ≤ a 10 := by
   intro x hx
   obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
   exact hs.monotone (Fin.le_last _)
 have hzero : 0 ∈ Finset.univ.image a :=
   Finset.mem_image.mpr ⟨0,Finset.mem_univ _,hz⟩
 have htop : a 10 ∈ Finset.univ.image a :=
   Finset.mem_image.mpr ⟨10,Finset.mem_univ _,rfl⟩
 have hgb : (Finset.univ.image b).gcd id=1 := by
   rw [hA,reflect_gcd _ _ hzero htop hbound,hg]
 have hbb : (restrictedSumset (Finset.univ.image b)).card < 26 := by
   rw [hA,reflect_sum_card _ _ hbound]
   exact hb
 have hglb : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ b 0+b i=b p+b q := by
   intro i hi
   have hir : i.rev.val+3 < 11 := by
     change 11-(i.val+1)+3 < 11
     omega
   obtain ⟨p,q,hip,hpq,hqt,he⟩ := hgr i.rev hir
   have hp := hm q.rev
   have hq := hm p.rev
   have hh := hm i
   simp only [Fin.rev_rev] at hp hq
   refine ⟨q.rev,p.rev,?_,?_,?_,?_⟩
   · change 0 < 11-(q.val+1)
     omega
   · change 11-(q.val+1) < 11-(p.val+1)
     omega
   · change 11-(p.val+1) < i.val
     change 11-(i.val+1) < p.val at hip
     have := i.isLt
     omega
   · omega
 have hgrb : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ b i+b 10=b p+b q := by
   intro i hi
   have hir : 3 ≤ i.rev.val := by
     change 3 ≤ 11-(i.val+1)
     omega
   obtain ⟨p,q,hp0,hpq,hqi,he⟩ := hgl i.rev hir
   have hp := hm q.rev
   have hq := hm p.rev
   have hh := hm i
   simp only [Fin.rev_rev] at hp hq
   refine ⟨q.rev,p.rev,?_,?_,?_,?_⟩
   · change i.val < 11-(q.val+1)
     change q.val < 11-(i.val+1) at hqi
     omega
   · change 11-(q.val+1) < 11-(p.val+1)
     have := p.isLt
     have := q.isLt
     omega
   · change 11-(p.val+1) < 10
     omega
   · omega
 exact ⟨b,(fun _ => ⟨hsb,hzb,hgb,by omega,hbb,hglb,hgrb⟩),hm⟩
set_option maxHeartbeats 1000000 in
private def n98(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 1+a 6=a 2+a 5)(m:a 2+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,6,7,9,10,11,12] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n104(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 6+a 8)(m:a 1+a 7=a 2+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h5.le
 apply terminal a ![0,2,4,6,8,12,13,15,16,17,18] (a 6-a 5) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · right; exact pair_count ![0,2,4,6,8,12,13,15,16,17,18] [1,2,3,4,5,6,7,8,9,10,15,16,20,21,31,32,42,43,53,54,62,63,64,65,76,86] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 1000000 in
private def n105(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 6+a 8)(m:a 4+a 10=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,6,8,12,14,16,18] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · right; exact pair_count ![0,1,2,3,4,6,8,12,14,16,18] [1,2,3,4,5,6,7,8,9,10,15,16,17,18,19,20,21,28,32,39,43,54,65,76,86,87] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 1000000 in
private def n103(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(1,7),(1,4),(0,5),(2,6),(2,7),(2,8),(1,5),(3,7),(3,8),(4,8),(4,9),(4,10),(3,9),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,4,6),(0,1,5,6),(1,2,6,7),(0,1,4,5),(2,3,7,8),(4,5,9,10),(4,7,9,10),(3,4,8,9),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h4,h8,d,f,j,k,he]
 · exact n98 a H b c d e f g j (by linarith only [d,j,he]) (by linarith only [b,d,e,g,k,he])
 · exact n104 a H b c d e f g j k he
 · linarith only [h0,d,f,j,he]
 · exact n98 a H b c d e f g j (by linarith only [b,c,d,g,j,he]) (by linarith only [b,c,d,e,g,k,he])
 · exact n105 a H b c d e f g j k (by linarith only [k,he])
 · linarith only [h4,h8,e,k,he]
 · exact n98 a H b c d e f g j (by linarith only [j,k,he]) (by linarith only [b,d,e,g,k,he])
 · linarith only [h5,e,k,he]
 · linarith only [h5,e,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n107(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 6=a 2+a 5)(k:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,7),(2,3),(0,5),(1,6),(2,6),(2,7),(1,5),(3,7),(3,8),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,4),(1,2,3,7),(1,2,6,7),(0,1,4,5),(0,2,3,5),(1,2,3,6),(1,2,3,5),(3,4,7,8),(3,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · exact n98 a H b c d e f g he j (by linarith only [b,d,e,g,j,k,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,e,g,j,k,he]
 · linarith only [h1,f,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,d,f,he]
 · exact n98 a H b c d e f g (by linarith only [c,g,j,he]) j (by linarith only [b,c,d,e,g,k,he])
 · linarith only [h0,c,d,f,g,j,he]
 · linarith only [h0,c,f,g,j,he]
 · exact n98 a H b c d e f g (by linarith only [c,d,f,g,j,k,he]) j (by linarith only [b,c,d,e,f,g,he,j,k])
 · linarith only [h0,f,j,k,he]
 · linarith only [h5,e,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n111(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8)(k:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,2),(0,6),(0,3),(0,4),(2,3),(0,5),(2,5),(2,6),(1,5),(3,5),(2,7),(3,8),(2,8),(3,7),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,6),(0,2,5,6),(0,1,5,6),(0,3,5,6),(0,2,3,4),(0,2,3,5),(2,3,5,6),(1,2,3,5),(2,3,5,7),(3,4,7,8),(3,5,7,8),(2,3,5,8),(2,3,7,8),(2,4,7,8),(2,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,b,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,b,e,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,d,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,b,e,g,j,k,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,b,e,g,j,k,he]
 · linarith only [h0,b,c,d,e,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,b,c,e,j,k,he]
 · linarith only [h0,b,c,e,g,j,k,he]
 · linarith only [h0,b,c,d,e,g,j,k,he]
 · linarith only [h4,h5,h8,b,c,d,e,g,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,b,c,e,f,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h5,e,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n112(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8)(k:a 3+a 8=a 4+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(2,3),(2,4),(2,5),(1,5),(2,6),(3,7),(3,6),(2,7),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,3,4),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,2,3,5),(1,2,4,5),(2,3,6,7),(4,5,7,8),(4,5,7,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n98 a H b c d e f g he (by linarith only [c,g,k,he]) (by linarith only [b,c,d,e,g,j,k])
 · linarith only [h0,c,d,f,g,k,he]
 · linarith only [h0,c,d,f,g,k,he]
 · exact n98 a H b c d e f g (by linarith only [c,g,k,he]) he (by linarith only [b,c,d,e,g,j,k])
 · linarith only [h0,d,f,he]
 · linarith only [h0,f,he]
 · linarith only [h0,b,c,d,e,g,j,k,he]
 · linarith only [h1,d,f,k,he]
 · exact n98 a H b c d e f g (by linarith only [c,d,f,g,j,k,he]) (by linarith only [d,f,j,k,he]) (by linarith only [b,c,d,e,g,j,k])
 · linarith only [h1,c,d,f,g,j,k,he]
 · linarith only [h5,e,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n113(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8)(k:a 4+a 9=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,3),(0,4),(1,7),(2,3),(0,5),(2,5),(1,5),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,6),(4,7),(5,6),(4,8),(4,9),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,7),(1,2,5,7),(1,3,5,7),(1,3,6,7),(1,4,5,7),(1,4,6,7),(1,5,6,7),(0,2,3,5),(1,2,3,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,5,6,8),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,5,6,9),(3,4,8,9),(3,4,5,10),(3,4,6,10),(3,4,7,10),(3,5,6,10),(3,4,8,10),(3,4,9,10),(3,5,9,10),(3,7,9,10),(4,5,6,7),(4,5,6,8),(4,5,6,9),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,h9,d,e,f,g,j,he]
 · linarith only [h3,h9,c,d,e,f,g,k,he]
 · linarith only [h4,b,c,e,f,g,j,k,he]
 · linarith only [h4,b,c,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,b,c,d,e,f,g,j,k,he]
 · linarith only [h3,b,c,e,f,g,j,k,he]
 · linarith only [h3,f,he]
 · linarith only [h0,d,f,he]
 · linarith only [h1,c,d,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,d,f,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,f,g,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,f,j,k,he]
 · linarith only [h3,c,j,k,he]
 · linarith only [h3,h4,h8,e,j,he]
 · linarith only [h4,c,e,g,j,k,he]
 · linarith only [h4,c,e,g,j,k,he]
 · linarith only [h4,c,e,g,j,k,he]
 · linarith only [h5,e,j,he]
 · linarith only [h5,e,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n110(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(2,3),(0,5),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,4),(1,2,3,6),(1,2,5,6),(0,1,4,5),(0,2,3,5),(2,3,6,7),(1,2,3,5),(3,4,7,8),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · exact n103 a H b c d e f g he j
 · linarith only [h3,h9,d,f,g,he]
 · exact n107 a H b c d e f g he j
 · linarith only [h1,f,he]
 · linarith only [h3,f,he]
 · exact n111 a H b c d e f g j he
 · linarith only [h0,d,f,he]
 · exact n112 a H b c d e f g j he
 · exact n113 a H b c d e f g j (by linarith only [c,g,he])
 · linarith only [h5,e,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n599(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 5=a 2+a 4):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n110 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z5,z6,z8,z9])
set_option maxHeartbeats 1000000 in
private def n109(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 4+a 8=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,7),(2,3),(0,5),(2,5),(2,7),(1,5),(3,5),(3,6),(3,7),(3,8),(3,10),(4,5),(4,7),(4,9),(4,8),(4,10),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,7),(1,2,5,7),(1,3,5,7),(1,3,6,7),(1,4,5,7),(0,2,3,5),(2,3,5,7),(2,3,6,7),(2,4,5,7),(1,2,3,5),(3,4,5,6),(3,4,5,7),(3,4,5,8),(3,4,7,8),(3,4,5,10),(3,4,7,10),(3,4,9,10),(3,4,8,10),(3,7,9,10),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,h4,h8,c,d,e,f,g,j,he]
 · linarith only [h3,h4,h8,c,d,e,f,g,j,he]
 · linarith only [h6,b,c,f,g,j,he]
 · linarith only [h8,b,c,e,f,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h3,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h1,c,d,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h1,d,f,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h1,c,d,f,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h3,h4,h5,h8,e,he]
 · linarith only [h8,h9,c,e,g,j,he]
 · linarith only [h6,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n608(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 2+a 6=a 3+a 5):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n109 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z4,z5,z7,z8])
set_option maxHeartbeats 1000000 in
private def n108(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,2),(0,6),(0,3),(0,4),(2,3),(0,5),(2,5),(2,6),(1,5),(3,5),(3,6),(3,8),(4,5),(3,7),(4,7),(4,8),(4,9),(5,7),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,6),(0,2,5,6),(0,1,5,6),(0,3,5,6),(0,4,5,6),(0,2,3,4),(0,2,3,5),(2,3,5,6),(2,4,5,6),(1,2,3,5),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,5,7,8),(3,4,5,7),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,h9,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h8,d,e,g,j,he]
 · linarith only [h4,h8,b,d,e,f,g,j,he]
 · linarith only [h4,h5,h8,b,d,e,f,g,j,he]
 · linarith only [h1,d,he]
 · linarith only [h3,f,he]
 · linarith only [h8,b,d,e,g,j,he]
 · linarith only [h8,h9,b,d,e,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h8,e,g,j,he]
 · linarith only [h5,c,g,j,he]
 · linarith only [h8,c,e,j,he]
 · linarith only [h4,h8,c,e,j,he]
 · linarith only [h5,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h1,c,d,e,f,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n609(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n108 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z3,z4,z6,z7])
set_option maxHeartbeats 1000000 in
private def n99(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 1+a 6=a 2+a 5)(m:a 4+a 10=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,6,7,10,11,13,14] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n97(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,6),(2,7),(1,5),(2,6),(3,7),(3,6),(4,6),(4,7),(4,8),(4,10),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,4,5),(2,3,6,7),(2,4,6,7),(3,4,6,7),(4,5,7,8),(4,5,7,10),(4,5,9,10),(4,5,8,10),(4,6,8,10),(4,6,9,10),(4,7,9,10),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,d,f,j,he]
 · linarith only [h8,b,d,e,g,j,k,he]
 · exact n98 a H b c d e f g j k he
 · linarith only [h8,e,g,j,k,he]
 · linarith only [h0,c,f,g,k,he]
 · linarith only [h8,c,d,f,g,j,k,he]
 · linarith only [h0,f,g,k,he]
 · exact n98 a H b c d e f g j k (by linarith only [b,e,f,j,he])
 · exact n99 a H b c d e f g j k he
 · linarith only [h0,d,f,g,j,he]
 · linarith only [h8,h9,d,e,f,g,j,k,he]
 · exact n98 a H b c d e f g j k (by linarith only [b,d,e,g,j,k,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n611(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8)(k:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n97 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z5,z6])
set_option maxHeartbeats 1000000 in
private def n610(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,10),(4,9),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(3,4,8,9),(3,7,8,9),(4,5,9,10),(4,6,9,10),(4,7,8,10),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h6,b,e,f,g,j,he]
 · linarith only [h6,b,e,f,g,j,he]
 · exact n611 a H b c d e f g j he
 · linarith only [h1,d,f,j,he]
 · linarith only [h3,h4,h9,e,g,he]
 · exact n611 a H b c d e f g j (by linarith only [b,e,f,he])
 · linarith only [h4,g,j,he]
 · linarith only [h5,e,j,he]
 · linarith only [h8,h9,e,g,j,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n611 a H b c d e f g j (by linarith only [b,f,j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n605(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 5=a 2+a 4)(k:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n103 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z8,z9])
set_option maxHeartbeats 1000000 in
private def n102(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 4+a 8=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(2,5),(2,7),(1,5),(1,6),(3,6),(3,7),(3,8),(3,10),(2,6),(4,6),(4,7),(4,9),(4,8),(4,10),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,4,5),(2,3,6,7),(2,4,6,7),(1,2,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,4,6,10),(3,4,7,10),(3,4,9,10),(3,4,8,10),(3,7,9,10),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,d,f,j,he]
 · linarith only [h8,h9,b,c,d,e,f,j,k,he]
 · linarith only [h8,b,c,e,f,j,k,he]
 · linarith only [h0,c,f,g,k,he]
 · linarith only [h8,h9,c,d,e,f,j,k,he]
 · linarith only [h8,h9,c,d,e,f,j,k,he]
 · linarith only [h0,f,j,k,he]
 · linarith only [h8,h9,c,d,e,f,j,k,he]
 · linarith only [h8,h9,c,d,f,j,k,he]
 · linarith only [h0,c,f,j,k,he]
 · linarith only [h8,h9,c,d,f,j,k,he]
 · linarith only [h8,h9,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,c,e,g,k,he]
 · linarith only [h6,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n614(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 6+a 9=a 7+a 8)(k:a 2+a 6=a 3+a 5):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n102 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z4,z5,z7,z8])
set_option maxHeartbeats 1000000 in
private def n100(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,3),(0,4),(1,6),(1,4),(0,5),(2,5),(2,6),(1,5),(3,5),(3,6),(3,8),(4,5),(3,7),(4,7),(4,8),(4,10),(4,9),(5,7),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(1,4,5,6),(0,1,4,5),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,5,7,8),(3,4,5,7),(4,5,7,8),(4,5,7,10),(4,5,8,10),(4,6,8,10),(4,6,9,10),(4,7,9,10),(4,5,7,9),(4,5,8,9),(4,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,b,d,e,g,j,k,he]
 · linarith only [h8,h9,b,d,e,g,j,k,he]
 · linarith only [h8,h9,b,d,e,g,j,k,he]
 · linarith only [h0,d,f,j,he]
 · linarith only [h8,e,g,k,he]
 · linarith only [h8,h9,b,d,e,g,k,he]
 · linarith only [h8,b,d,e,g,k,he]
 · linarith only [h5,b,c,d,g,k,he]
 · linarith only [h8,b,c,d,e,k,he]
 · linarith only [h8,h9,b,c,d,e,f,j,k,he]
 · linarith only [h5,b,d,k,he]
 · linarith only [h8,h9,b,c,d,e,f,j,k,he]
 · linarith only [h8,b,c,d,e,f,j,k,he]
 · linarith only [h0,b,d,e,f,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h0,d,f,g,j,he]
 · linarith only [h0,b,d,f,g,j,k,he]
 · linarith only [h0,b,c,d,e,f,j,k,he]
 · linarith only [h8,h9,b,d,e,f,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n615(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 6+a 9=a 7+a 8)(k:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n100 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z2,z3,z6,z7])
set_option maxHeartbeats 1000000 in
private def n613(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n605 a H b c d e f g he j
 · linarith only [h1,d,he]
 · exact n614 a H b c d e f g j he
 · exact n615 a H b c d e f g j he
 · exact n611 a H b c d e f g he (by linarith only [b,f,j,he])
 · exact n614 a H b c d e f g j (by linarith only [b,f,g,he])
 · exact n611 a H b c d e f g (by linarith only [e,j,he]) (by linarith only [b,e,f,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h5,e,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n598(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,8,9),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n599 a H b c d e f g he
 · linarith only [h1,d,he]
 · exact n608 a H b c d e f g he
 · exact n609 a H b c d e f g he
 · exact n610 a H b c d e f g he
 · linarith only [h4,h9,e,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n613 a H b c d e f g he
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n95(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n598 v J (by linarith only [b,c,d,e,f,g,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,z0,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,z5,z6,z8,z10])
set_option maxHeartbeats 1000000 in
private def n116(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 4+a 10=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,6),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,9),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,3,6),(0,1,4,6),(0,2,3,6),(0,2,4,6),(0,2,5,6),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,2,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,9),(4,5,8,9),(4,6,8,9),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,h9,c,d,g,k,he]
 · linarith only [h1,f,j,he]
 · linarith only [h4,d,j,he]
 · linarith only [h5,f,he]
 · linarith only [h7,f,g,k,he]
 · linarith only [h8,b,c,f,g,j,k,he]
 · linarith only [h0,b,j,he]
 · linarith only [h0,b,d,j,he]
 · linarith only [h8,c,d,f,g,j,k,he]
 · linarith only [h1,b,f,he]
 · linarith only [h8,c,d,f,g,j,k,he]
 · linarith only [h8,h9,c,d,e,f,g,j,k,he]
 · linarith only [h8,c,d,e,f,g,j,k,he]
 · linarith only [h7,c,k,he]
 · linarith only [h7,c,k,he]
 · linarith only [h8,h9,c,g,k,he]
 · linarith only [h5,g,k,he]
 · linarith only [h7,c,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n115(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,8),(2,3),(0,5),(1,6),(1,7),(2,7),(1,5),(3,7),(3,8),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,8),(1,2,7,8),(1,3,7,8),(1,5,7,8),(0,2,3,5),(1,2,3,6),(1,2,3,7),(1,2,3,5),(3,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,9,10),(4,7,9,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h4,h9,c,d,e,f,g,j,he]
 · linarith only [h8,c,g,j,he]
 · linarith only [h3,h8,b,c,d,g,j,he]
 · linarith only [h3,h8,h9,b,c,d,f,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h3,h8,h9,d,f,g,he]
 · linarith only [h4,d,e,f,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h3,h8,c,d,f,g,j,he]
 · linarith only [h3,h8,c,d,f,g,j,he]
 · linarith only [h0,c,f,g,j,he]
 · linarith only [h3,h9,d,f,g,j,he]
 · exact n116 a H b c d e f g j he
 · linarith only [h0,f,g,j,he]
 · linarith only [h3,h8,d,f,g,j,he]
 · linarith only [h4,h8,g,he]
 · linarith only [h4,h5,h8,e,he]
 · linarith only [h8,g,he]
 · linarith only [h8,h9,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n117(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,2),(0,8),(0,3),(0,4),(0,7),(1,7),(2,3),(0,5),(2,8),(0,6),(3,8),(2,7),(3,7),(3,9),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,7,8),(0,2,3,8),(0,2,7,8),(0,3,7,8),(0,5,7,8),(0,2,3,4),(0,2,3,7),(1,2,3,7),(0,2,3,5),(2,3,7,8),(2,5,7,8),(0,2,3,6),(3,5,7,8),(3,4,8,9),(3,5,7,9),(3,5,8,9),(4,5,7,8),(4,5,7,9),(4,5,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,b,c,e,j,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h4,h8,c,e,f,j,he]
 · linarith only [h4,h8,h9,b,c,d,e,f,j,he]
 · linarith only [h1,d,he]
 · linarith only [h0,b,d,e,f,g,j,he]
 · linarith only [h0,b,d,e,f,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h8,c,e,j,he]
 · linarith only [h4,h5,h8,b,c,d,e,g,j,he]
 · linarith only [h0,b,d,e,f,g,j,he]
 · linarith only [h4,h8,b,c,d,e,j,he]
 · linarith only [h7,b,c,d,e,j,he]
 · linarith only [h4,b,c,d,e,j,he]
 · linarith only [h4,h9,b,d,e,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h1,b,c,e,f,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h8,g,he]
 · linarith only [h8,h9,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n120(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 8=a 4+a 7)(k:a 2+a 7=a 4+a 6)(m:a 4+a 9=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,6,8,10,11,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n119(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 8=a 4+a 7)(k:a 2+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(2,6),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,4,5),(3,4,6,7),(2,3,4,6),(2,3,5,6),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,b,f,he]
 · linarith only [h0,b,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,d,e,g,k,he]
 · linarith only [h1,d,f,j,he]
 · exact n120 a H b c d e f g j k he
 · linarith only [h1,b,c,e,f,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h7,c,g,he]
 · linarith only [h0,b,c,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n118(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 8=a 4+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(2,3),(0,5),(2,5),(2,7),(1,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(0,2,3,5),(2,3,5,7),(2,3,6,7),(2,4,5,7),(2,4,6,7),(1,2,3,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,f,he]
 · linarith only [h8,h9,b,c,d,e,g,j,he]
 · linarith only [h8,b,c,d,e,j,he]
 · linarith only [h8,b,c,d,e,g,j,he]
 · exact n119 a H b c d e f g j he
 · linarith only [h0,d,f,he]
 · linarith only [h8,c,g,j,he]
 · linarith only [h8,h9,c,e,g,j,he]
 · linarith only [h8,c,e,j,he]
 · linarith only [h1,d,f,j,he]
 · linarith only [h7,c,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n121(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,2),(0,3),(0,4),(1,6),(1,7),(2,3),(0,5),(2,5),(2,6),(2,7),(1,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,6),(1,2,5,6),(1,3,5,6),(1,2,3,7),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(0,2,3,5),(2,3,5,6),(2,3,5,7),(2,3,6,7),(1,2,3,5),(3,4,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,h8,h9,d,f,g,he]
 · linarith only [h3,h9,d,f,g,j,he]
 · linarith only [h7,b,c,f,g,j,he]
 · linarith only [h3,h4,h9,d,e,f,g,j,he]
 · linarith only [h3,h4,h9,d,e,f,g,j,he]
 · linarith only [h3,h9,d,e,f,j,he]
 · linarith only [h8,h9,b,e,f,g,j,he]
 · linarith only [h7,b,c,e,f,j,he]
 · linarith only [h3,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h1,d,f,j,he]
 · linarith only [h8,g,he]
 · linarith only [h8,h9,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n114(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(2,3),(0,5),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,6),(1,2,5,6),(0,2,3,5),(2,3,6,7),(1,2,3,5),(3,4,7,8),(4,5,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,h8,h9,d,f,g,he]
 · exact n115 a H b c d e f g he
 · linarith only [h3,f,he]
 · exact n117 a H b c d e f g he
 · linarith only [h0,d,f,he]
 · exact n118 a H b c d e f g he
 · exact n121 a H b c d e f g he
 · linarith only [h8,g,he]
 · linarith only [h8,h9,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n123(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7)(j:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(1,3),(2,3),(2,4),(2,5),(2,6),(2,8),(1,5),(3,5),(3,6),(3,8),(4,5),(3,7),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,5,6),(2,4,5,6),(2,3,5,8),(2,3,6,8),(2,4,5,8),(2,3,7,8),(2,4,7,8),(2,5,7,8),(1,2,3,5),(1,2,4,5),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,5,7,8),(3,4,5,7),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h7,e,g,j,he]
 · linarith only [h8,b,c,d,e,g,j,he]
 · linarith only [h8,h9,c,g,j,he]
 · linarith only [h7,j,he]
 · linarith only [h7,b,d,e,g,j,he]
 · linarith only [h8,c,e,j,he]
 · linarith only [h8,h9,b,c,d,e,j,he]
 · linarith only [h4,h8,h9,b,c,d,e,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,f,he]
 · linarith only [h7,b,d,e,g,j,he]
 · linarith only [h8,h9,b,c,d,g,j,he]
 · linarith only [h8,b,c,d,e,j,he]
 · linarith only [h4,h8,b,c,d,e,j,he]
 · linarith only [h5,b,d,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h1,b,c,e,f,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h4,h9,c,g,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n124(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7)(j:a 3+a 8=a 4+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,2),(0,3),(0,4),(2,3),(0,5),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(0,2,3,5),(2,3,5,6),(2,4,5,6),(1,2,3,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,f,he]
 · linarith only [h6,b,d,e,g,j,he]
 · linarith only [h8,b,c,d,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h6,e,g,j,he]
 · linarith only [h6,e,g,j,he]
 · linarith only [h8,c,e,j,he]
 · linarith only [h1,d,f,j,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n125(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,3),(0,4),(1,6),(1,7),(2,3),(0,5),(2,5),(2,6),(2,7),(1,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,6),(1,2,5,6),(1,3,5,6),(1,2,3,7),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(0,2,3,5),(2,3,5,6),(2,3,5,7),(2,3,6,7),(1,2,3,5),(3,4,8,9),(3,6,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,h8,h9,c,d,f,g,he]
 · linarith only [h3,h9,c,d,f,g,j,he]
 · linarith only [h7,b,c,f,g,j,he]
 · linarith only [h3,h4,h9,c,d,e,f,g,j,he]
 · linarith only [h3,h4,h9,c,d,e,f,g,j,he]
 · linarith only [h3,h9,d,e,f,j,he]
 · linarith only [h8,h9,b,c,e,f,g,j,he]
 · linarith only [h7,b,c,e,f,j,he]
 · linarith only [h3,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h1,d,f,j,he]
 · linarith only [h3,h4,h9,c,g,he]
 · linarith only [h5,j,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n122(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,6,7),(1,2,3,5),(1,2,4,5),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n123 a H b c d e f g he
 · linarith only [h0,d,f,he]
 · linarith only [h0,f,he]
 · exact n124 a H b c d e f g he
 · exact n125 a H b c d e f g he
 · linarith only [h4,h9,c,g,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n94(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := generation_right a hgr
 clear hg hb
 rcases h with he | he | he | he | he | he
 · exact n122 a H b c d e f he
 · exact n114 a H b c d e f he
 · exact n95 a H b c d e f he
 · linarith only [h5,e,he]
 · linarith only [h5,h8,e,he]
 · linarith only [h5,h6,c,he]
set_option maxHeartbeats 1000000 in
private def n248(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h6.le
 apply terminal a ![0,2,4,6,8,10,12,13,14,15,16] (a 7-a 6) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n247(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(0,4),(1,7),(0,5),(0,6),(2,7),(1,6),(2,6),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,6,7),(0,2,6,7),(0,3,6,7),(0,4,6,7),(0,5,6,7),(1,2,6,7),(1,3,6,7),(1,4,6,7),(1,5,6,7),(2,3,6,7),(2,4,6,7),(2,5,6,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,d,e,f,g,j,k,he]
 · linarith only [h8,h9,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,e,f,g,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,e,f,g,j,k,he]
 · linarith only [h8,h9,d,e,f,g,j,k,he]
 · linarith only [h8,d,e,f,g,j,k,he]
 · linarith only [h8,c,g,he]
 · exact n248 a H b c d e f g j k he
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n250(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 1+a 7=a 2+a 6)(m:a 1+a 6=a 3+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,7,8,9,10,11] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n251(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 1+a 7=a 2+a 6)(m:a 1+a 6=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,8,9,10,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n249(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 1+a 7=a 2+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,9),(4,5),(3,7),(4,9),(3,8),(4,8),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,9),(3,4,8,9),(3,5,8,9),(3,7,8,9),(3,4,5,7),(4,5,8,9),(4,7,8,9),(3,4,5,8),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,e,g,k,he]
 · exact n250 a H b c d e f g j k he
 · exact n251 a H b c d e f g j k he
 · linarith only [h8,b,d,e,g,j,k,he]
 · exact n250 a H b c d e f g j k (by linarith only [j,he])
 · linarith only [h8,e,g,j,k,he]
 · linarith only [h5,c,g,j,k,he]
 · exact n250 a H b c d e f g j k (by linarith only [b,d,e,g,k,he])
 · exact n251 a H b c d e f g j k (by linarith only [b,e,f,g,k,he])
 · linarith only [h0,d,e,f,g,j,k,he]
 · linarith only [h5,j,k,he]
 · exact n250 a H b c d e f g j k (by linarith only [b,e,f,g,k,he])
 · linarith only [h0,d,e,f,g,j,k,he]
 · linarith only [h8,h9,c,g,j,k,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n250 a H b c d e f g j k (by linarith only [b,d,e,g,j,k,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n252(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 3+a 9=a 4+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,10),(5,7),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(2,3,5,6),(3,4,6,7),(4,5,7,8),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,9,10),(4,7,8,10),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,e,g,j,k,he]
 · exact n250 a H b c d e f g j (by linarith only [b,d,e,g,k,he]) he
 · linarith only [h6,b,d,e,g,k,he]
 · exact n250 a H b c d e f g j (by linarith only [j,he]) (by linarith only [b,d,e,g,j,k,he])
 · exact n250 a H b c d e f g j (by linarith only [c,d,e,f,j,he]) (by linarith only [b,c,f,g,j,k,he])
 · linarith only [h6,c,d,e,f,k,he]
 · linarith only [h6,d,e,f,k,he]
 · exact n250 a H b c d e f g j (by linarith only [d,e,f,j,he]) (by linarith only [b,f,g,j,k,he])
 · linarith only [h0,d,f,g,k,he]
 · linarith only [h5,d,e,f,k,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n250 a H b c d e f g j (by linarith only [j,k,he]) (by linarith only [b,d,e,g,j,k,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n253(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,2,5,6),(1,2,5,6),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n248 a H b c d e f g j (by linarith only [d,f,j,he]) k
 · exact n250 a H b c d e f g j (by linarith only [d,e,g,j,k,he]) (by linarith only [b,he])
 · exact n248 a H b c d e f g j (by linarith only [f,he]) k
 · exact n250 a H b c d e f g j (by linarith only [b,d,j,he]) (by linarith only [b,d,e,g,j,k,he])
 · exact n250 a H b c d e f g j (by linarith only [c,e,j,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n250 a H b c d e f g j (by linarith only [d,f,j,k,he]) (by linarith only [b,d,e,f,g,j,k,he])
 · exact n248 a H b c d e f g j (by linarith only [d,f,g,j,he]) k
 · exact n250 a H b c d e f g j (by linarith only [d,e,f,j,he]) (by linarith only [b,d,e,f,g,j,k,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h5,e,g,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n246(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(1,7),(0,5),(1,5),(2,6),(2,7),(2,8),(3,7),(3,8),(4,8),(4,9),(4,10),(3,9),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(1,2,6,7),(2,3,7,8),(4,7,8,9),(4,5,9,10),(4,6,9,10),(4,7,8,10),(3,4,8,9),(3,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n247 a H b c d e f g j (by linarith only [d,f,j,he])
 · exact n249 a H b c d e f g j he
 · exact n249 a H b c d e f g j (by linarith only [b,c,d,e,j,he])
 · linarith only [h4,h9,e,g,he]
 · exact n249 a H b c d e f g j (by linarith only [d,e,f,j,he])
 · linarith only [h4,h8,g,he]
 · linarith only [h4,h9,e,g,he]
 · exact n252 a H b c d e f g j he
 · linarith only [h4,h9,d,e,f,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n253 a H b c d e f g j he
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n256(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 2+a 6=a 3+a 5)(k:a 4+a 8=a 5+a 6)(m:a 1+a 8=a 2+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h1.le
 apply terminal a ![0,2,3,5,7,9,11,12,13,14,15] (a 2-a 1) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,c,e,f,k,m]
   · dsimp; linarith only [hz,hscale,c,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n255(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 2+a 6=a 3+a 5)(k:a 4+a 8=a 5+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(0,4),(0,5),(0,6),(1,6),(1,7),(1,8),(2,7),(2,6),(2,9),(2,8),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,6,7),(0,2,6,7),(1,2,6,7),(1,2,7,8),(1,2,6,8),(2,3,8,9),(2,4,8,9),(3,4,8,9),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,c,e,f,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · exact n256 a H b c d e f g j k (by linarith only [c,e,he])
 · exact n256 a H b c d e f g j k he
 · exact n248 a H b c d e f g (by linarith only [d,f,k,he]) (by linarith only [b,j,k,he]) (by linarith only [b,c,f,g,j,k])
 · linarith only [h6,e,g,j,he]
 · linarith only [h0,c,d,e,f,g,j,k,he]
 · linarith only [h6,b,d,e,g,j,he]
 · linarith only [h0,c,e,f,k,he]
 · linarith only [h0,b,c,e,f,j,k,he]
 · linarith only [h0,b,c,e,f,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n254(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 2+a 6=a 3+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(0,4),(0,5),(0,6),(1,6),(2,7),(2,6),(3,7),(3,6),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,6,7),(0,2,6,7),(0,3,6,7),(0,4,6,7),(0,5,6,7),(2,3,6,7),(2,4,6,7),(2,5,6,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,b,e,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h1,h2,h3,h8,b,e,g,j,he]
 · linarith only [h1,h2,h3,h4,h8,b,e,g,j,he]
 · linarith only [h8,e,g,j,he]
 · linarith only [h8,h9,b,d,e,g,j,he]
 · linarith only [h8,h9,b,d,e,f,g,j,he]
 · linarith only [h8,b,d,e,g,j,he]
 · linarith only [h8,h9,b,d,e,f,g,j,he]
 · linarith only [h8,b,e,f,g,j,he]
 · exact n255 a H b c d e f g j he
 · linarith only [h8,b,c,f,g,j,he]
 · linarith only [h6,e,g,he]
 · linarith only [h6,e,g,he]
 · exact n255 a H b c d e f g j (by linarith only [b,c,f,g,j,he])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n259(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 7=a 4+a 6)(k:a 2+a 6=a 4+a 5)(m:a 0+a 6=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,4,5,6,7,9,10,11,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n260(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 7=a 4+a 6)(k:a 2+a 6=a 4+a 5)(m:a 0+a 6=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,3,4,5,6,8,9,10,11,12] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n261(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 7=a 4+a 6)(k:a 2+a 6=a 4+a 5)(m:a 1+a 6=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,5,6,7,8,10,11,12,13,14] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n262(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 7=a 4+a 6)(k:a 2+a 6=a 4+a 5)(m:a 1+a 7=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,6,7,8,9,11,12,13,14,15] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n258(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 7=a 4+a 6)(k:a 2+a 6=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(0,5),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(3,5),(2,7),(2,6),(3,7),(3,8),(3,9),(4,9),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,2,3,6),(0,2,4,6),(0,2,5,6),(0,3,5,6),(0,2,3,4),(0,2,3,5),(0,2,4,5),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,2,3,7),(1,2,4,7),(1,2,5,7),(1,3,5,7),(1,2,6,7),(2,3,5,7),(2,3,5,6),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,b,d,k,he]
 · exact n259 a H b c d e f g j k he
 · exact n260 a H b c d e f g j k he
 · exact n250 a H b c d e f g (by linarith only [b,k,he]) (by linarith only [b,j,k,he]) (by linarith only [b,he])
 · linarith only [h1,d,k,he]
 · linarith only [h1,d,he]
 · exact n250 a H b c d e f g (by linarith only [f,he]) (by linarith only [f,j,he]) (by linarith only [f,k,he])
 · linarith only [h1,f,he]
 · exact n260 a H b c d e f g j k (by linarith only [b,k,he])
 · exact n250 a H b c d e f g (by linarith only [d,f,he]) (by linarith only [d,f,j,he]) (by linarith only [d,f,k,he])
 · exact n261 a H b c d e f g j k he
 · exact n259 a H b c d e f g j k (by linarith only [d,he])
 · exact n260 a H b c d e f g j k (by linarith only [f,he])
 · exact n250 a H b c d e f g (by linarith only [k,he]) (by linarith only [j,k,he]) he
 · exact n262 a H b c d e f g j k he
 · exact n261 a H b c d e f g j k (by linarith only [j,he])
 · exact n259 a H b c d e f g j k (by linarith only [f,j,he])
 · exact n260 a H b c d e f g j k (by linarith only [b,d,f,j,he])
 · exact n250 a H b c d e f g (by linarith only [j,he]) he (by linarith only [j,k,he])
 · linarith only [h0,d,j,k,he]
 · linarith only [h0,d,k,he]
 · linarith only [h0,b,e,j,k,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n264(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 7=a 4+a 6)(k:a 3+a 9=a 5+a 8)(m:a 1+a 5=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,3,4,5,6,9,10,11,13,14] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,f,m]
   · dsimp; linarith only [hz,hscale,b,d,f,m]
   · dsimp; linarith only [hz,hscale,b,d,f,m]
   · dsimp; linarith only [hz,hscale,b,d,f,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n263(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 7=a 4+a 6)(k:a 3+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,9),(4,7),(4,8),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n251 a H b c d e f g he (by linarith only [j,he]) (by linarith only [b,e,f,g,j,k,he])
 · exact n264 a H b c d e f g j k he
 · exact n251 a H b c d e f g (by linarith only [d,f,he]) (by linarith only [d,f,j,he]) (by linarith only [b,d,e,g,j,k,he])
 · linarith only [h0,b,d,e,f,g,j,k,he]
 · linarith only [h0,b,d,e,f,g,j,k,he]
 · linarith only [h0,d,e,f,g,j,k,he]
 · linarith only [h0,d,k,he]
 · linarith only [h0,d,e,f,g,j,he]
 · linarith only [h0,d,e,f,g,j,he]
 · linarith only [h6,e,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h0,f,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n257(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,9),(4,5),(3,7),(4,9),(3,8),(4,8),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,3,4),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,9),(3,4,8,9),(3,5,8,9),(3,7,8,9),(3,4,5,7),(4,5,8,9),(4,7,8,9),(3,4,5,8),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n249 a H b c d e f g he (by linarith only [j,he])
 · linarith only [h8,b,d,e,g,j,he]
 · exact n258 a H b c d e f g j he
 · linarith only [h8,e,g,j,he]
 · linarith only [h5,c,g,j,he]
 · exact n258 a H b c d e f g j (by linarith only [b,d,e,g,j,he])
 · exact n263 a H b c d e f g j he
 · linarith only [h0,d,e,f,g,j,he]
 · linarith only [h5,j,he]
 · exact n258 a H b c d e f g j (by linarith only [b,e,f,g,j,he])
 · linarith only [h0,d,e,f,g,j,he]
 · linarith only [h8,h9,c,g,j,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n258 a H b c d e f g j (by linarith only [b,d,e,g,j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n265(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(4,10),(5,7),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,9,10),(4,7,8,10),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,b,e,f,g,j,he]
 · exact n258 a H b c d e f g (by linarith only [b,e,f,g,j,he]) he
 · linarith only [h6,d,e,f,g,j,he]
 · linarith only [h6,d,e,f,g,j,he]
 · exact n258 a H b c d e f g he (by linarith only [b,e,f,g,j,he])
 · exact n258 a H b c d e f g (by linarith only [c,d,e,f,he]) (by linarith only [b,c,d,f,g,j,he])
 · linarith only [h6,c,e,j,he]
 · linarith only [h6,e,j,he]
 · exact n258 a H b c d e f g (by linarith only [d,e,f,he]) (by linarith only [b,d,f,g,j,he])
 · linarith only [h4,g,j,he]
 · linarith only [h5,e,j,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n258 a H b c d e f g (by linarith only [d,f,j,he]) (by linarith only [b,d,e,f,g,j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n266(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,3,4),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n253 a H b c d e f g he j
 · exact n255 a H b c d e f g he (by linarith only [b,c,f,g,j,he])
 · exact n258 a H b c d e f g he (by linarith only [b,d,e,g,j,he])
 · exact n255 a H b c d e f g (by linarith only [b,c,d,g,j,he]) (by linarith only [d,f,he])
 · exact n258 a H b c d e f g (by linarith only [c,e,he]) (by linarith only [b,c,d,e,g,j,he])
 · exact n258 a H b c d e f g (by linarith only [d,f,j,he]) (by linarith only [b,d,e,f,g,j,he])
 · exact n255 a H b c d e f g (by linarith only [b,f,g,he]) (by linarith only [c,j,he])
 · exact n258 a H b c d e f g (by linarith only [d,e,f,he]) (by linarith only [b,d,e,f,g,j,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h5,e,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n245(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,3,4),(2,3,5,6),(3,4,6,7),(4,5,8,9),(4,7,8,9),(4,5,8,10),(4,5,9,10),(4,6,9,10),(4,7,8,10),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n246 a H b c d e f g he
 · exact n254 a H b c d e f g he
 · exact n257 a H b c d e f g he
 · exact n265 a H b c d e f g he
 · linarith only [h4,h9,e,g,he]
 · exact n254 a H b c d e f g (by linarith only [b,f,g,he])
 · exact n257 a H b c d e f g (by linarith only [d,e,f,he])
 · linarith only [h4,h8,g,he]
 · linarith only [h4,h9,e,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n266 a H b c d e f g he
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n338(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 1+a 8=a 2+a 6)(m:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,3,4,5,7,9,10,11,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,c,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n337(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 1+a 8=a 2+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,7),(0,5),(1,5),(1,6),(2,6),(2,7),(3,6),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,6,7),(1,3,6,7),(0,1,4,5),(2,3,6,7),(3,4,8,9),(3,4,8,10),(3,4,9,10),(3,5,9,10),(3,6,9,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,c,e,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · exact n248 a H b c d e he g (by linarith only [f,he]) (by linarith only [j,he]) (by linarith only [c,g,j,k])
 · exact n338 a H b c d e f g j k he
 · exact n338 a H b c d e f g j k (by linarith only [b,c,d,g,j,k,he])
 · exact n248 a H b c d e (by linarith only [f,g,j,he]) g (by linarith only [g,j,he]) (by linarith only [f,g,he]) (by linarith only [c,g,j,k])
 · exact n338 a H b c d e f g j k (by linarith only [b,d,e,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h3,h8,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,k,he]
 · linarith only [h1,c,d,e,f,j,k,he]
 · linarith only [h1,c,e,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n339(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 2+a 8=a 3+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,b,c,d,g,j,k,he]
 · linarith only [h8,c,d,f,g,j,k,he]
 · linarith only [h8,b,c,d,g,k,he]
 · linarith only [h8,d,e,f,g,j,he]
 · exact n338 a H b c d e f g j (by linarith only [d,f,he]) (by linarith only [c,e,k])
 · linarith only [h8,c,d,f,g,j,he]
 · linarith only [h8,h9,c,d,f,g,j,he]
 · linarith only [h8,c,g,he]
 · exact n338 a H b c d e f g j (by linarith only [c,g,j,he]) (by linarith only [c,e,k])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n340(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 3+a 9=a 4+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,e,g,j,k,he]
 · linarith only [h6,b,e,f,g,j,k,he]
 · linarith only [h6,e,g,k,he]
 · linarith only [h8,d,e,f,g,j,he]
 · exact n338 a H b c d e f g j (by linarith only [d,f,he]) (by linarith only [b,c,f,g,j,k,he])
 · linarith only [h8,c,d,f,g,j,he]
 · linarith only [h8,h9,c,d,f,g,j,he]
 · linarith only [h8,c,g,he]
 · exact n338 a H b c d e f g j (by linarith only [c,g,j,he]) (by linarith only [b,d,k,he])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n336(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,7),(1,8),(0,5),(1,5),(1,6),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,6,7),(1,2,6,8),(1,2,7,8),(1,3,7,8),(2,3,7,8),(3,4,8,9),(3,5,8,9),(3,7,8,9),(4,5,8,9),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,e,g,j,he]
 · exact n337 a H b c d e f g j he
 · linarith only [h8,c,g,j,he]
 · linarith only [h3,h8,b,c,d,g,j,he]
 · exact n339 a H b c d e f g j he
 · exact n340 a H b c d e f g j he
 · linarith only [h3,h9,d,f,g,j,he]
 · linarith only [h3,h4,h9,e,g,he]
 · linarith only [h6,d,e,f,g,j,he]
 · linarith only [h8,h9,d,e,f,g,j,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n337 a H b c d e f g j (by linarith only [c,g,j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n342(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 2+a 7=a 3+a 6)(k:a 2+a 6=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(0,6),(3,5),(3,6),(2,6),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,5,6),(0,3,5,6),(2,3,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n338 a H b c d e f g he (by linarith only [b,c,d,e,j,k,he]) j
 · exact n250 a H b c d e (by linarith only [f,k,he]) g (by linarith only [k,he]) (by linarith only [b,d,j,k,he]) he
 · exact n250 a H b c d e he g (by linarith only [f,he]) (by linarith only [b,d,f,j,he]) (by linarith only [f,k,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,b,d,k,he]
 · exact n250 a H b c d e (by linarith only [b,f,k,he]) g (by linarith only [b,k,he]) (by linarith only [d,j,k,he]) (by linarith only [b,he])
 · linarith only [h1,d,k,he]
 · linarith only [h0,d,k,he]
 · exact n250 a H b c d e (by linarith only [b,j,he]) g (by linarith only [b,f,j,he]) (by linarith only [d,f,he]) (by linarith only [b,f,j,k,he])
 · exact n338 a H b c d e f g (by linarith only [b,c,e,f,j,k,he]) (by linarith only [d,f,he]) j
 · exact n250 a H b c d e (by linarith only [b,c,e,j,he]) g (by linarith only [b,c,e,f,j,he]) (by linarith only [c,d,e,f,he]) (by linarith only [b,c,e,f,j,k,he])
 · linarith only [h0,d,e,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n341(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,9),(4,5),(3,7),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,9),(3,4,7,9),(3,4,8,9),(3,7,8,9),(3,4,5,7),(4,7,8,9),(4,5,9,10),(4,6,9,10),(4,7,8,10),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n249 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he]) (by linarith only [d,f,j,he])
 · linarith only [h4,h8,e,g,j,he]
 · linarith only [h8,e,g,j,he]
 · exact n342 a H b c d e f g j he
 · linarith only [h8,b,d,e,g,j,he]
 · linarith only [h5,b,c,d,g,j,he]
 · linarith only [h8,b,c,d,e,j,he]
 · exact n342 a H b c d e f g j (by linarith only [e,g,j,he])
 · linarith only [h4,h9,b,d,e,g,j,he]
 · linarith only [h5,b,d,j,he]
 · linarith only [h4,h9,e,g,he]
 · exact n249 a H b c d e (by linarith only [b,e,j,he]) g (by linarith only [b,e,f,j,he]) (by linarith only [d,e,f,he])
 · linarith only [h4,h8,g,he]
 · linarith only [h4,h9,e,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n342 a H b c d e f g j (by linarith only [b,d,e,g,j,he])
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n345(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8)(k:a 1+a 7=a 2+a 6)(m:a 2+a 8=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h1.le
 apply terminal a ![0,2,3,5,7,8,10,11,12,13,14] (a 2-a 1) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,b,c,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n344(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8)(k:a 1+a 7=a 2+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(0,1,4,5),(2,3,6,7),(2,3,6,8),(2,3,7,8),(3,4,8,9),(3,4,8,10),(3,4,9,10),(3,6,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,d,e,f,g,j,he]
 · exact n250 a H b c d e he g (by linarith only [f,he]) k (by linarith only [b,e,g,j,k,he])
 · exact n250 a H b c d e (by linarith only [b,d,f,k,he]) g (by linarith only [b,d,k,he]) k (by linarith only [d,e,f,g,j,he])
 · exact n345 a H b c d e f g j k he
 · exact n250 a H b c d e (by linarith only [b,c,d,e,f,k,he]) g (by linarith only [b,c,d,e,k,he]) k (by linarith only [c,d,f,g,j,he])
 · exact n250 a H b c d e (by linarith only [d,j,he]) g (by linarith only [d,f,j,he]) k (by linarith only [b,d,e,g,k,he])
 · exact n345 a H b c d e f g j k (by linarith only [b,c,d,f,j,k,he])
 · exact n250 a H b c d e (by linarith only [e,f,k,he]) g (by linarith only [e,k,he]) k (by linarith only [b,f,g,j,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,d,f,g,j,he]
 · linarith only [h1,d,f,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n346(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8)(k:a 2+a 8=a 3+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,10),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,6,7,10),(4,6,8,10),(4,6,9,10),(4,7,8,10),(4,7,9,10),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n250 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he]) (by linarith only [c,d,e,f,k,he]) (by linarith only [c,d,f,g,j,k])
 · linarith only [h4,c,g,j,k,he]
 · linarith only [h4,c,g,j,k,he]
 · exact n250 a H b c d e (by linarith only [c,d,g,j,k,he]) g (by linarith only [c,d,f,g,j,k,he]) (by linarith only [b,c,d,e,f,g,he,j,k]) (by linarith only [c,d,f,g,j,k])
 · linarith only [h4,b,c,d,g,j,k,he]
 · exact n250 a H b c d e (by linarith only [b,c,e,k,he]) g (by linarith only [b,c,e,f,k,he]) (by linarith only [d,f,he]) (by linarith only [c,d,f,g,j,k])
 · linarith only [h6,c,e,j,he]
 · linarith only [h6,c,e,j,he]
 · linarith only [h6,e,j,he]
 · exact n250 a H b c d e (by linarith only [b,g,k,he]) g (by linarith only [b,f,g,k,he]) (by linarith only [c,d,e,f,g,he]) (by linarith only [c,d,f,g,j,k])
 · linarith only [h4,g,he]
 · linarith only [h4,g,j,he]
 · linarith only [h5,e,j,he]
 · linarith only [h8,h9,e,g,j,he]
 · linarith only [h8,c,g,he]
 · exact n250 a H b c d e (by linarith only [b,c,e,j,k,he]) g (by linarith only [b,c,e,f,j,k,he]) (by linarith only [d,f,j,he]) (by linarith only [c,d,f,g,j,k])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n343(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(1,7),(0,5),(1,5),(2,5),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,10),(4,9),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,2,5,7),(1,2,6,7),(2,3,7,8),(3,4,8,9),(3,7,8,9),(4,5,9,10),(4,6,9,10),(4,7,8,10),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,d,e,f,g,j,he]
 · linarith only [h6,d,e,f,g,j,he]
 · exact n344 a H b c d e f g j he
 · exact n346 a H b c d e f g j he
 · exact n252 a H b c d e (by linarith only [d,j,he]) g (by linarith only [d,f,j,he]) he
 · linarith only [h3,h4,h9,e,g,he]
 · exact n344 a H b c d e f g j (by linarith only [d,e,f,he])
 · linarith only [h4,g,j,he]
 · linarith only [h5,e,j,he]
 · linarith only [h8,h9,e,g,j,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n344 a H b c d e f g j (by linarith only [d,f,j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n347(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(0,1,4,5),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n337 a H b c d e f g he (by linarith only [c,g,j,he])
 · exact n253 a H b c d e he g (by linarith only [f,he]) j
 · exact n342 a H b c d e f g he (by linarith only [b,d,e,g,j,he])
 · exact n342 a H b c d e f g (by linarith only [b,c,d,e,he]) (by linarith only [b,c,d,e,g,he,j])
 · exact n344 a H b c d e f g he (by linarith only [d,f,j,he])
 · exact n337 a H b c d e f g (by linarith only [d,f,g,he]) (by linarith only [c,d,f,j,he])
 · exact n344 a H b c d e f g (by linarith only [e,j,he]) (by linarith only [d,e,f,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h5,e,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n335(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(0,1,4,5),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n336 a H b c d e f g he
 · exact n246 a H b c d e he g (by linarith only [f,he])
 · exact n341 a H b c d e f g he
 · exact n341 a H b c d e f g (by linarith only [b,c,d,e,he])
 · exact n343 a H b c d e f g he
 · linarith only [h4,h9,e,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n347 a H b c d e f g he
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n359(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n245 v J (by linarith only [b,c,d,e,f,g,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,z5,z6,z8,z10])
set_option maxHeartbeats 1000000 in
private def n388(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 7+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n335 v J (by linarith only [b,c,d,e,f,g,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,z5,z6,z8,z10])
set_option maxHeartbeats 1000000 in
private def n413(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8)(k:a 4+a 10=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,3),(0,4),(1,6),(2,3),(0,5),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,6),(1,2,5,6),(1,3,5,6),(1,4,5,6),(0,2,3,5),(2,3,5,6),(2,4,5,6),(1,2,3,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,4,5,10),(3,4,6,10),(3,4,7,10),(3,4,8,10),(3,4,9,10),(3,6,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h6,b,e,f,g,j,he]
 · linarith only [h1,b,c,d,f,g,j,k,he]
 · linarith only [h3,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,b,c,d,f,g,j,k,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,g,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,d,f,g,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,d,f,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,f,g,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h4,g,j,he]
 · linarith only [h4,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n412(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(2,3),(0,5),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(3,9),(4,7),(4,8),(4,10),(4,9),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,6),(1,2,5,6),(1,3,5,6),(0,2,3,5),(2,3,5,6),(1,2,3,5),(3,4,7,9),(3,4,8,9),(3,7,8,9),(4,5,9,10),(4,6,9,10),(4,7,8,10),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,h8,h9,d,f,g,he]
 · linarith only [h3,h9,d,f,g,j,he]
 · linarith only [h6,b,e,f,g,j,he]
 · linarith only [h3,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h1,d,f,j,he]
 · linarith only [h3,h4,h9,e,g,he]
 · exact n413 a H b c d e f g j (by linarith only [c,g,he])
 · linarith only [h4,g,j,he]
 · linarith only [h5,e,j,he]
 · linarith only [h8,h9,e,g,j,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n413 a H b c d e f g j (by linarith only [c,e,g,he,j])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n404(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n412 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z4,z5,z8,z9])
set_option maxHeartbeats 1000000 in
private def n410(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 2+a 7=a 3+a 6)(k:a 2+a 6=a 4+a 5)(m:a 0+a 6=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,6,8,9,10,11,12] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,d,k,m]
   · dsimp; linarith only [hz,hscale,b,d,k,m]
   · dsimp; linarith only [hz,hscale,b,d,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n409(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 2+a 7=a 3+a 6)(k:a 2+a 6=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,4),(2,3),(0,5),(2,5),(1,5),(3,5),(3,6),(2,6),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,4,6),(0,2,3,6),(0,2,5,6),(0,1,5,6),(0,3,5,6),(0,2,3,4),(1,2,3,4),(0,1,4,5),(0,2,3,5),(1,2,3,5),(2,3,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,b,d,f,k,he]
 · exact n410 a H b c d e f g j k he
 · linarith only [h0,b,d,k,he]
 · linarith only [h1,d,k,he]
 · linarith only [h1,d,he]
 · exact n410 a H b c d e f g j k (by linarith only [b,k,he])
 · linarith only [h1,f,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,d,k,he]
 · linarith only [h1,b,f,j,he]
 · exact n410 a H b c d e f g j k (by linarith only [b,c,d,e,f,j,k,he])
 · linarith only [h1,b,c,e,f,j,he]
 · linarith only [h0,d,e,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n411(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 2+a 7=a 3+a 6)(k:a 4+a 8=a 5+a 6):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n409 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z2,z3,z6,z7]) (by linarith only [b,c,d,e,f,g,j,k,z2,z4,z5,z6])
set_option maxHeartbeats 1000000 in
private def n408(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,b,f,he]
 · linarith only [h4,h8,e,g,j,he]
 · linarith only [h8,e,g,j,he]
 · exact n409 a H b c d e f g j he
 · linarith only [h8,b,d,e,g,j,he]
 · linarith only [h1,b,f,j,he]
 · exact n411 a H b c d e f g j he
 · linarith only [h1,b,c,e,f,j,he]
 · linarith only [h4,h8,c,g,he]
 · linarith only [h8,c,g,he]
 · exact n409 a H b c d e f g j (by linarith only [b,d,e,g,j,he])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n416(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 6+a 9=a 7+a 8)(k:a 1+a 4=a 2+a 3)(m:a 0+a 6=a 3+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h6.le
 apply terminal a ![0,2,4,6,8,12,14,15,16,17,18] (a 7-a 6) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,b,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · right; exact pair_count ![0,2,4,6,8,12,14,15,16,17,18] [1,2,3,4,5,6,7,8,9,10,15,20,21,31,32,42,43,53,54,62,63,64,65,75,76,87] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 1000000 in
private def n417(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 6+a 9=a 7+a 8)(k:a 1+a 4=a 2+a 3)(m:a 4+a 10=a 6+a 7):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n416 v J (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,m,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,m,z5,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z6,z7,z8,z9]) (by linarith only [b,c,d,e,f,g,j,k,m,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z3,z4,z6])
set_option maxHeartbeats 1000000 in
private def n415(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 6+a 9=a 7+a 8)(k:a 1+a 4=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(1,7),(1,4),(0,5),(2,6),(2,7),(2,8),(1,5),(3,7),(3,8),(4,8),(4,9),(4,10),(3,9),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,4,6),(0,1,5,6),(1,2,6,7),(0,1,4,5),(2,3,7,8),(4,5,9,10),(4,6,9,10),(3,4,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h4,h8,h9,d,f,g,k,he]
 · exact n416 a H b c d e f g j k (by linarith only [b,f,he])
 · exact n410 a H b c d e f g (by linarith only [b,d,k,he]) (by linarith only [b,d,e,g,j,k,he]) (by linarith only [d,e,g,j,k,he])
 · linarith only [h0,d,f,k,he]
 · exact n410 a H b c d e f g (by linarith only [c,e,he]) (by linarith only [b,c,d,e,g,j,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n417 a H b c d e f g j k (by linarith only [c,g,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · exact n410 a H b c d e f g (by linarith only [b,d,j,he]) (by linarith only [b,d,e,g,j,he]) (by linarith only [d,e,g,j,k,he])
 · linarith only [h5,e,g,j,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n407(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 6+a 9=a 7+a 8)(m:a 3+a 8=a 4+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,3,4,5,8,10,11,12,13,14] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,c,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n406(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,7),(2,3),(0,5),(1,6),(2,6),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,7),(1,2,6,7),(1,3,6,7),(1,5,6,7),(0,2,3,5),(1,2,3,6),(1,2,3,5),(3,5,6,7),(3,4,7,8),(3,5,6,8),(3,5,7,8),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,e,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · exact n407 a H b c d e f g j k he
 · linarith only [h0,c,d,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,c,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · exact n407 a H b c d e f g j k (by linarith only [d,e,f,g,j,he])
 · linarith only [h0,c,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h5,e,g,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n414(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8)(j:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(2,3),(0,5),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,4),(1,2,3,6),(1,2,5,6),(0,1,4,5),(0,2,3,5),(2,3,6,7),(1,2,3,5),(3,4,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · exact n415 a H b c d e f g j he
 · linarith only [h3,h9,d,e,f,g,j,he]
 · exact n406 a H b c d e f g he j
 · linarith only [h1,f,he]
 · linarith only [h3,f,he]
 · exact n409 a H b c d e f g he (by linarith only [b,d,e,g,j,he])
 · linarith only [h0,d,f,he]
 · exact n409 a H b c d e f g (by linarith only [b,c,d,e,he]) (by linarith only [b,c,d,e,g,he,j])
 · exact n413 a H b c d e f g he (by linarith only [c,e,g,he,j])
 · linarith only [h5,e,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n403(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,6),(2,3),(2,4),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,6),(1,2,4,6),(1,2,5,6),(2,3,6,7),(1,2,3,5),(1,2,4,5),(3,4,7,8),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h3,h8,h9,d,f,g,he]
 · linarith only [h3,h8,h9,d,f,g,he]
 · exact n404 a H b c d e f g he
 · exact n408 a H b c d e f g he
 · linarith only [h0,d,f,he]
 · linarith only [h0,f,he]
 · exact n408 a H b c d e f g (by linarith only [b,c,d,e,he])
 · exact n412 a H b c d e f g he
 · linarith only [h4,h9,g,he]
 · linarith only [h4,h9,e,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h6,e,g,he]
 · exact n414 a H b c d e f g he
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n421(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7)(j:a 2+a 7=a 3+a 6)(k:a 6+a 9=a 7+a 8)(m:a 4+a 8=a 5+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,6,9,10,11,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,c,e,f,j,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n420(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7)(j:a 2+a 7=a 3+a 6)(k:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(2,3),(0,5),(2,5),(2,6),(1,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(0,2,3,5),(2,3,5,6),(2,4,5,6),(1,2,3,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,b,c,e,g,j,k,he]
 · linarith only [h0,b,c,d,e,g,j,k,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,b,c,d,e,g,j,k,he]
 · linarith only [h1,b,f,j,he]
 · exact n421 a H b c d e f g j k he
 · linarith only [h1,b,c,e,f,j,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h5,c,e,g,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n419(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7)(j:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7),(5,6,7,8),(5,6,7,9),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,b,f,he]
 · linarith only [h4,h8,h9,c,e,g,j,he]
 · linarith only [h8,h9,c,e,g,j,he]
 · linarith only [h8,b,c,d,e,g,j,he]
 · linarith only [h8,h9,b,c,d,e,g,j,he]
 · linarith only [h1,b,f,j,he]
 · linarith only [h8,h9,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n420 a H b c d e f g j he
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n423(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7)(j:a 4+a 9=a 5+a 8)(k:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,4),(1,6),(2,3),(0,5),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,6),(1,2,5,6),(1,3,5,6),(1,4,5,6),(0,2,3,5),(2,3,5,6),(2,4,5,6),(1,2,3,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,6,8,9),(3,4,5,10),(3,4,6,10),(3,4,7,10),(3,4,8,10),(3,4,9,10),(3,6,8,10),(3,6,9,10),(4,6,8,9),(4,6,8,10),(4,6,9,10),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h6,b,c,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h3,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,d,f,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,d,f,j,he]
 · linarith only [h3,h4,h8,c,e,g,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,d,e,f,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h3,h4,h8,c,e,g,k,he]
 · linarith only [h4,c,e,g,j,k,he]
 · linarith only [h4,c,e,g,j,k,he]
 · linarith only [h4,c,e,g,j,k,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h5,c,e,g,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n422(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(2,3),(0,5),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(3,9),(4,7),(4,8),(5,8),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,6),(1,2,5,6),(1,3,5,6),(0,2,3,5),(2,3,5,6),(1,2,3,5),(3,4,7,9),(3,4,8,9),(3,5,8,9),(3,6,8,9),(3,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,h8,h9,c,d,f,g,he]
 · linarith only [h3,h9,c,d,f,g,j,he]
 · linarith only [h6,b,c,e,f,g,j,he]
 · linarith only [h3,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h1,d,f,j,he]
 · linarith only [h3,j,he]
 · linarith only [h3,h4,h9,c,g,he]
 · linarith only [h3,h4,h9,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,h9,c,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n423 a H b c d e f g j he
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n425(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7)(j:a 6+a 9=a 7+a 8)(k:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,2),(0,3),(0,4),(1,7),(1,8),(2,3),(0,5),(1,6),(2,6),(1,5),(3,6),(3,7),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,7),(1,2,6,7),(1,3,6,7),(1,5,6,7),(1,2,3,8),(1,2,6,8),(1,3,6,8),(1,3,7,8),(1,4,7,8),(1,5,6,8),(1,5,7,8),(0,2,3,5),(1,2,3,6),(1,2,3,5),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,h9,c,d,e,f,g,j,he]
 · linarith only [h1,c,e,g,j,k,he]
 · linarith only [h3,h9,b,c,d,g,j,k,he]
 · linarith only [h3,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h3,h9,c,d,e,f,g,j,he]
 · linarith only [h1,c,e,g,j,k,he]
 · linarith only [h3,h9,b,d,g,j,k,he]
 · linarith only [h3,h9,b,d,e,g,j,k,he]
 · linarith only [h3,h9,b,d,e,g,j,k,he]
 · linarith only [h3,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h3,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,d,f,he]
 · linarith only [h3,h9,c,d,e,f,g,j,he]
 · linarith only [h0,d,f,he]
 · linarith only [h3,h9,c,d,f,g,j,k,he]
 · linarith only [h3,h9,c,d,f,g,j,k,he]
 · linarith only [h3,h9,d,f,g,j,k,he]
 · linarith only [h3,h9,d,e,f,g,j,k,he]
 · linarith only [h0,e,f,g,k,he]
 · linarith only [h3,h9,d,f,g,k,he]
 · linarith only [h3,h9,c,d,f,g,k,he]
 · linarith only [h4,h8,c,e,g,j,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h5,c,e,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n424(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7)(j:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(2,3),(0,5),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(1,2,3,6),(1,2,5,6),(0,2,3,5),(2,3,6,7),(1,2,3,5),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,h9,c,d,e,f,g,j,he]
 · exact n425 a H b c d e f g j he
 · linarith only [h3,f,he]
 · exact n420 a H b c d e f g he j
 · linarith only [h0,d,f,he]
 · exact n420 a H b c d e f g (by linarith only [b,c,d,e,he]) j
 · exact n423 a H b c d e f g he j
 · linarith only [h4,h8,c,e,g,j,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h5,c,e,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n418(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(2,3),(0,5),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(0,2,3,4),(0,2,3,5),(2,3,6,7),(1,2,3,5),(3,4,7,8),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,d,he]
 · linarith only [h3,f,he]
 · exact n419 a H b c d e f g he
 · linarith only [h0,d,f,he]
 · exact n419 a H b c d e f g (by linarith only [b,c,d,e,he])
 · exact n422 a H b c d e f g he
 · linarith only [h4,h9,c,g,he]
 · linarith only [h4,h9,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,h9,c,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n424 a H b c d e f g he
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n358(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := generation_right a hgr
 clear hg hb
 rcases h with he | he | he | he | he | he
 · exact n418 a H b c d e f he
 · exact n403 a H b c d e f he
 · exact n359 a H b c d e f he
 · exact n388 a H b c d e f he
 · linarith only [h5,e,he]
 · linarith only [h5,h6,c,he]
end Nodes
theorem cover11RootA_branch3 (a : Fin 11 → ℕ) (hs : StrictMono a) (hz : a 0=0)
   (hg : (Finset.univ.image a).gcd id=1) (hl : 17 ≤ a 10)
   (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
   (hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q)
   (hroot : a 0+a 4=a 1+a 3)
   (hbranch : a 0+a 5=a 2+a 4) :
   26 ≤ (restrictedSumset (Finset.univ.image a)).card  := by
 by_contra hn
 have hb : (restrictedSumset (Finset.univ.image a)).card < 26 := Nat.lt_of_not_ge hn
 have H (_ : Unit) := And.intro hs (And.intro hz (And.intro hg (And.intro hl (And.intro hb (And.intro hgl hgr)))))
 have ht := third_left a hgl
 have hr := third_right a hgr
 rcases fourth_right a hgr with h | h | h
 · exact n94 a H ht hr hroot h hbranch
 · exact n358 a H ht hr hroot h hbranch
 · have h67 := hs (show (6 : Fin 11) < 7 by decide)
   linarith only [hr,h,h67]

end H4Base11RootA

theorem OMA.solution : OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1_H3_R1.H3 := by
  intro a hs hz hg hl hgl hgr hr hb
  exact H4Base11RootA.cover11RootA_branch3 a hs hz hg hl hgl hgr hr hb
