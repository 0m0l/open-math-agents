import OMAReductions.R_arxiv_2608_04760_R1_H4_R1_H2_R1
namespace H4Base11RootB
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1



open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1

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
    (hc : v 10 < 17 ∨ 26 ≤ (restrictedSumset (Finset.univ.image v)).card) : False := by
  have he := primitive_scale a v d hg hv
  subst a
  rcases hc with hc | hc <;> omega




open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1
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




open OMA.S_arxiv_2608_04760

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

private def CoverContext (a : Fin 11 → ℕ) : Prop :=
  StrictMono a ∧ a 0=0 ∧ (Finset.univ.image a).gcd id=1 ∧
    17 ≤ a 10 ∧ (restrictedSumset (Finset.univ.image a)).card < 26 ∧
    (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) ∧ (∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q)

section Nodes
variable (a : Fin 11 → ℕ) (H : Unit → CoverContext a)
include H

private def n478(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4)(m :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,9,10,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

private def n479(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4)(m :a 4+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,10,11,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n477(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(1,5),(2,5),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,9),(4,8),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,f,j,he]
  · linarith only [h0,b,d,f,k,he]
  · linarith only [h8,b,d,e,f,g,j,k,he]
  · exact n478 a H b c d e f g j k he
  · linarith only [h6,b,c,d,f,g,j,k,he]
  · linarith only [h8,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,f,g,k,he]
  · exact n478 a H b c d e f g j k (by linarith only [b,d,e,g,k,he])
  · exact n479 a H b c d e f g j k he
  · exact n478 a H b c d e f g j k (by linarith only [b,d,e,f,g,j,k,he])
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n480(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(1,6),(0,4),(1,5),(2,6),(2,8),(2,5),(3,5),(3,6),(3,7),(3,10),(4,5),(4,6),(4,8),(4,7),(5,7),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(1,4,5,6),(0,1,3,4),(2,3,5,6),(2,4,5,6),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,5,8),(2,4,6,8),(2,4,7,8),(2,5,7,8),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,10),(3,4,6,10),(3,4,8,10),(3,4,7,10),(3,5,7,10),(3,5,8,10),(3,6,8,10),(3,6,9,10),(3,7,9,10),(4,5,7,8),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,b,e,f,g,j,k,he]
  · linarith only [h8,h9,b,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h0,d,f,j,he]
  · linarith only [h8,e,g,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h5,c,g,k,he]
  · linarith only [h5,c,g,k,he]
  · linarith only [h8,c,e,k,he]
  · linarith only [h8,b,c,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,b,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h5,b,c,d,e,f,g,j,k,he]
  · linarith only [h5,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,j,k,he]
  · linarith only [h8,b,c,d,e,f,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,d,e,f,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h0,d,f,g,j,he]
  · linarith only [h0,b,d,f,g,j,k,he]
  · linarith only [h8,b,c,e,f,k,he]
  · linarith only [h8,e,he]
  · exact hfalse

private def n482(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 2+a 7=a 4+a 6)(m :a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,11,13,14,16] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n481(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 2+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,7),(0,4),(1,5),(2,5),(3,5),(3,6),(2,7),(4,7),(1,9),(4,9),(4,10),(3,7),(3,9),(5,9),(3,10),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,7),(1,3,5,7),(1,3,6,7),(0,1,3,4),(2,3,5,7),(2,3,6,7),(1,2,5,9),(1,3,5,9),(1,3,6,9),(1,2,7,9),(1,4,7,9),(1,3,7,9),(4,5,9,10),(4,7,9,10),(3,4,7,9),(3,4,7,10),(3,4,9,10),(3,5,9,10),(3,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h0,d,k,he]
  · linarith only [h0,d,f,j,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h0,d,f,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,c,d,e,k,he]
  · linarith only [h0,c,e,f,j,k,he]
  · linarith only [h0,c,d,e,k,he]
  · exact n479 a H b c d e f g j (by linarith only [b,f,g,j,he]) (by linarith only [b,d,e,f,g,j,k,he])
  · linarith only [h0,b,d,f,g,j,k,he]
  · linarith only [h0,b,c,e,k,he]
  · linarith only [h8,h9,b,c,d,e,f,j,k,he]
  · exact n482 a H b c d e f g j k (by linarith only [b,c,e,f,g,k,he])
  · linarith only [h8,b,e,f,k,he]
  · linarith only [h0,b,d,f,g,j,k,he]
  · linarith only [h6,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n483(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,7),(2,5),(3,5),(3,6),(3,7),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,9),(5,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,3,4),(2,3,5,7),(2,3,6,7),(2,5,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,10),(4,5,7,10),(4,5,9,10),(4,5,8,10),(4,6,9,10),(4,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,b,f,k,he]
  · linarith only [h0,f,k,he]
  · linarith only [h0,d,j,k,he]
  · linarith only [h8,h9,c,d,e,f,j,k,he]
  · exact n478 a H b c d e f g j (by linarith only [b,c,f,g,j,he]) k
  · linarith only [h0,c,d,e,f,j,k,he]
  · linarith only [h0,c,d,e,j,k,he]
  · exact n478 a H b c d e f g j (by linarith only [b,d,e,g,k,he]) k
  · linarith only [h8,h9,c,d,e,f,j,k,he]
  · linarith only [h8,h9,c,d,e,f,j,k,he]
  · exact n478 a H b c d e f g j (by linarith only [b,f,g,j,he]) k
  · linarith only [h0,d,e,j,k,he]
  · linarith only [h0,f,g,he]
  · linarith only [h0,d,f,g,j,k,he]
  · linarith only [h8,e,he]
  · exact hfalse

private def n485(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 5+a 9=a 6+a 8)(m :a 1+a 7=a 2+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h5.le
  apply terminal a ![0,2,4,6,10,12,13,15,16,17,18] (a 6-a 5) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · right; exact pair_count ![0,2,4,6,10,12,13,15,16,17,18] [1,2,3,4,5,6,7,8,9,10,14,16,20,21,31,32,42,43,51,52,53,54,64,65,76,86] (by decide +kernel) (by decide +kernel)

private def n486(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 5+a 9=a 6+a 8)(m :a 3+a 9=a 4+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,12,14,16,18] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · right; exact pair_count ![0,1,2,3,5,6,8,12,14,16,18] [1,2,3,4,5,6,7,8,9,10,14,16,17,18,19,20,21,28,32,39,43,54,64,65,76,86] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private def n484(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(0,5),(1,6),(1,7),(0,4),(1,5),(2,6),(2,7),(2,8),(3,7),(3,8),(4,8),(4,9),(4,10),(3,9),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,6),(0,1,5,6),(0,1,3,5),(1,2,6,7),(0,1,3,4),(2,3,7,8),(4,5,9,10),(4,7,9,10),(3,4,8,9),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · exact n478 a H b c d e f g j (by linarith only [b,j,he]) (by linarith only [d,e,f,g,j,k,he])
  · linarith only [h0,d,f,j,he]
  · exact n485 a H b c d e f g j k he
  · linarith only [h0,d,f,j,he]
  · exact n478 a H b c d e f g j (by linarith only [c,g,j,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
  · exact n478 a H b c d e f g j (by linarith only [b,f,g,j,he]) (by linarith only [d,e,f,g,j,k,he])
  · linarith only [h4,h8,e,k,he]
  · exact n486 a H b c d e f g j k he
  · linarith only [h5,e,k,he]
  · linarith only [h5,e,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n476(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(2,3,6,7),(2,4,6,7),(3,4,6,7),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · exact n477 a H b c d e f g j (by linarith only [b,f,he])
  · linarith only [h0,d,f,j,he]
  · exact n480 a H b c d e f g j he
  · exact n481 a H b c d e f g j he
  · exact n483 a H b c d e f g j he
  · exact n477 a H b c d e f g j (by linarith only [b,c,f,g,j,he])
  · exact n484 a H b c d e f g j he
  · linarith only [h8,e,he]
  · exact hfalse

private def n489(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5)(k :a 4+a 9=a 6+a 7)(m :a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,8,9,11,12,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n488(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5)(k :a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,7),(2,5),(2,6),(3,6),(3,7),(3,8),(4,6),(4,7),(5,6),(4,8),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,6,7),(2,4,6,7),(2,5,6,7),(3,4,6,7),(3,5,6,7),(3,4,6,8),(3,4,7,8),(3,5,6,8),(4,5,6,7),(4,5,6,8),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n478 a H b c d e f g he (by linarith only [j,he]) (by linarith only [b,c,d,e,j,k,he])
  · linarith only [h1,d,he]
  · linarith only [h0,c,e,f,j,k,he]
  · linarith only [h1,c,d,e,f,j,k,he]
  · linarith only [h3,c,e,j,k,he]
  · exact n478 a H b c d e f g (by linarith only [b,c,d,e,j,k,he]) (by linarith only [b,c,d,e,k,he]) he
  · linarith only [h1,b,c,d,e,j,k,he]
  · exact n489 a H b c d e f g j k he
  · linarith only [h1,b,c,d,g,j,he]
  · exact n478 a H b c d e f g (by linarith only [b,d,e,f,g,j,k,he]) (by linarith only [b,d,e,f,g,j,k,he]) (by linarith only [b,c,f,g,j,he])
  · linarith only [h0,b,c,e,j,k,he]
  · linarith only [h0,b,e,g,j,k,he]
  · linarith only [h0,c,e,f,g,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n490(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5)(k :a 4+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,7),(2,9),(2,5),(2,6),(3,6),(3,7),(3,8),(4,7),(4,8),(5,9),(5,8),(4,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,6,7),(2,3,6,9),(2,3,7,9),(2,3,8,9),(2,4,7,9),(2,4,8,9),(2,5,8,9),(3,4,7,8),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n479 a H b c d e f g he (by linarith only [j,he]) k
  · linarith only [h1,d,he]
  · linarith only [h0,b,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,c,f,g,j,k,he]
  · linarith only [h0,f,j,k,he]
  · exact n479 a H b c d e f g (by linarith only [b,c,d,g,j,k,he]) (by linarith only [b,c,d,g,j,k,he]) k
  · linarith only [h1,d,f,j,k,he]
  · linarith only [h3,j,k,he]
  · linarith only [h1,b,c,d,g,j,he]
  · linarith only [h0,b,j,k,he]
  · linarith only [h0,b,e,f,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n487(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,7),(2,5),(2,6),(3,6),(3,7),(3,8),(4,7),(4,9),(4,8),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · exact n477 a H b c d e f g he (by linarith only [j,he])
  · linarith only [h1,d,he]
  · linarith only [h8,e,g,j,he]
  · linarith only [h1,b,c,d,g,j,he]
  · exact n488 a H b c d e f g j (by linarith only [c,g,he])
  · exact n490 a H b c d e f g j he
  · exact n488 a H b c d e f g j (by linarith only [b,c,f,g,j,he])
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n492(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6)(k :a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,8),(0,4),(2,4),(2,9),(2,5),(2,6),(1,7),(2,7),(2,8),(3,9),(3,8),(4,8),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,8),(1,2,5,8),(1,2,6,8),(1,2,7,8),(0,1,3,4),(2,3,8,9),(2,4,8,9),(2,5,8,9),(2,6,8,9),(1,2,4,7),(1,2,5,7),(1,2,6,7),(3,4,8,9),(3,5,8,9),(3,6,8,9),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,c,d,f,g,j,k,he]
  · linarith only [h0,c,d,f,g,j,k,he]
  · linarith only [h0,d,f,j,k,he]
  · exact n478 a H b c d e f g (by linarith only [k,he]) (by linarith only [b,c,f,g,he]) j
  · linarith only [h8,c,e,f,j,k,he]
  · exact n478 a H b c d e f g (by linarith only [b,c,d,e,j,k,he]) (by linarith only [b,d,e,f,g,j,he]) j
  · linarith only [h0,b,c,e,f,j,k,he]
  · linarith only [h0,b,c,e,f,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,c,d,f,g,j,k,he]
  · linarith only [h0,c,d,f,g,j,k,he]
  · linarith only [h0,d,j,he]
  · linarith only [h7,c,e,j,he]
  · linarith only [h4,c,e,j,k,he]
  · linarith only [h4,c,e,g,j,k,he]
  · exact n478 a H b c d e f g (by linarith only [c,d,e,f,g,j,k,he]) (by linarith only [b,c,d,e,j,k,he]) j
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n493(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6)(k :a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(3,4,5,6),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,5,6,8),(3,5,7,8),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h5,c,e,f,j,k,he]
  · linarith only [h8,e,g,j,he]
  · linarith only [h5,c,g,j,he]
  · linarith only [h7,j,he]
  · linarith only [h8,c,e,j,he]
  · exact n478 a H b c d e f g (by linarith only [c,d,e,f,g,j,k,he]) (by linarith only [b,c,d,e,j,k]) j
  · linarith only [h4,c,e,g,j,k,he]
  · linarith only [h5,c,e,k,he]
  · linarith only [h5,e,g,k,he]
  · exact n478 a H b c d e f g (by linarith only [c,d,e,f,g,j,k,he]) (by linarith only [b,c,d,e,j,k]) j
  · exact n478 a H b c d e f g (by linarith only [c,d,e,f,g,j,k,he]) (by linarith only [b,c,d,e,j,k]) j
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n491(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,7),(2,5),(3,5),(3,6),(3,8),(3,7),(4,7),(4,8),(4,9),(4,10),(5,7),(5,9),(5,8),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,7),(2,3,6,7),(3,4,7,8),(3,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,5,7,10),(4,5,9,10),(4,5,8,10),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h8,c,e,j,he]
  · linarith only [h4,h8,c,e,j,he]
  · exact n492 a H b c d e f g j he
  · linarith only [h1,c,d,e,f,j,he]
  · exact n493 a H b c d e f g j (by linarith only [c,g,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · exact n492 a H b c d e f g j (by linarith only [c,he])
  · linarith only [h1,d,e,f,j,he]
  · linarith only [h4,h5,h8,e,he]
  · linarith only [h6,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n495(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,5),(3,5),(3,6),(3,8),(4,5),(3,7),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,5,7,8),(3,4,5,7),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h3,e,g,j,k,he]
  · linarith only [h3,c,e,j,k,he]
  · linarith only [h3,c,e,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,e,g,j,k,he]
  · exact n478 a H b c d e f g (by linarith only [c,d,e,f,g,j,k,he]) (by linarith only [b,c,d,e,j,k,he]) k
  · linarith only [h1,c,d,e,f,k,he]
  · exact n478 a H b c d e f g (by linarith only [d,e,f,g,j,k,he]) (by linarith only [b,d,e,g,k,he]) k
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,e,f,k,he]
  · exact n478 a H b c d e f g (by linarith only [d,e,f,g,j,k,he]) (by linarith only [b,d,e,j,k,he]) k
  · linarith only [h4,h8,e,j,he]
  · linarith only [h5,e,j,he]
  · linarith only [h5,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n496(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 4+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,6),(0,3),(1,3),(1,4),(1,5),(0,4),(2,6),(2,8),(2,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,7),(4,9),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,6),(0,1,4,6),(0,1,5,6),(0,2,5,6),(0,3,5,6),(0,1,3,4),(2,3,5,6),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,7,8),(3,4,7,8),(3,4,8,9),(3,4,7,9),(3,5,8,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h3,h9,f,g,he]
  · linarith only [h5,f,he]
  · linarith only [h0,c,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,b,c,d,f,g,j,k,he]
  · linarith only [h1,d,he]
  · linarith only [h0,b,c,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,c,f,j,k,he]
  · linarith only [h3,h9,b,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,f,g,k,he]
  · linarith only [h3,h9,c,g,k,he]
  · linarith only [h4,c,g,j,k,he]
  · linarith only [h5,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n494(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n484 a H b c d e f g he j
  · linarith only [h1,d,he]
  · exact n488 a H b c d e f g he (by linarith only [b,c,f,g,j,he])
  · exact n495 a H b c d e f g j he
  · exact n488 a H b c d e f g (by linarith only [b,f,j,he]) (by linarith only [c,g,he])
  · exact n496 a H b c d e f g j (by linarith only [c,g,he])
  · exact n488 a H b c d e f g (by linarith only [b,f,g,he]) (by linarith only [c,j,he])
  · linarith only [h4,h8,e,j,he]
  · linarith only [h5,e,j,he]
  · linarith only [h5,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n475(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | hfalse
  · exact n476 a H b c d e f g he
  · linarith only [h1,d,he]
  · exact n487 a H b c d e f g he
  · exact n491 a H b c d e f g he
  · exact n487 a H b c d e f g (by linarith only [b,c,f,g,he])
  · exact n494 a H b c d e f g he
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n499(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(1,8),(0,4),(1,5),(2,8),(1,6),(1,7),(2,7),(3,8),(3,10),(3,7),(3,9),(4,8),(4,7),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,7,8),(1,3,7,8),(1,4,7,8),(0,1,3,4),(2,3,7,8),(2,4,7,8),(3,4,7,8),(3,4,8,10),(3,4,7,10),(3,4,9,10),(3,5,9,10),(3,6,9,10),(3,7,9,10),(3,4,8,9),(3,4,7,9),(4,5,9,10),(4,6,9,10),(4,7,9,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,b,c,f,g,k,he]
  · linarith only [h8,h9,b,c,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h0,d,f,j,he]
  · linarith only [h8,c,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h0,b,d,f,g,k,he]
  · linarith only [h8,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,d,f,g,j,k,he]
  · linarith only [h8,h9,b,d,f,g,j,k,he]
  · linarith only [h8,h9,b,d,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,f,g,j,k,he]
  · linarith only [h0,b,c,d,f,g,k,he]
  · linarith only [h8,b,f,g,j,k,he]
  · linarith only [h8,h9,b,f,g,j,k,he]
  · linarith only [h8,h9,b,e,f,g,j,k,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n500(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,6),(1,7),(0,4),(1,5),(2,6),(2,7),(2,8),(2,5),(3,5),(3,6),(3,7),(3,8),(4,8),(4,10),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(1,2,6,7),(1,2,5,7),(1,3,5,7),(1,3,6,7),(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,5,7,8),(3,5,7,8),(4,5,7,8),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,9,10),(4,7,9,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,h9,c,d,f,g,j,k,he]
  · linarith only [h8,b,c,d,g,k,he]
  · linarith only [h8,h9,c,d,e,f,j,k,he]
  · linarith only [h8,h9,c,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,e,g,k,he]
  · linarith only [h8,b,c,d,e,k,he]
  · linarith only [h0,d,f,j,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,b,f,k,he]
  · linarith only [h0,f,k,he]
  · linarith only [h0,d,j,k,he]
  · linarith only [h8,h9,c,d,f,j,k,he]
  · linarith only [h8,h9,c,d,f,j,k,he]
  · linarith only [h0,c,d,j,k,he]
  · linarith only [h8,h9,c,d,f,g,j,k,he]
  · linarith only [h8,h9,c,d,e,f,g,j,k,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

private def n502(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 4+a 9=a 5+a 8)(m :a 4+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,10,11,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n501(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(1,5),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,10),(4,9),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(3,4,8,9),(4,5,9,10),(4,6,9,10),(4,7,9,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,f,j,he]
  · linarith only [h7,b,c,f,g,k,he]
  · linarith only [h8,h9,b,e,f,g,k,he]
  · linarith only [h7,b,c,e,f,k,he]
  · linarith only [h0,d,j,k,he]
  · exact n502 a H b c d e f g j k (by linarith only [c,g,he])
  · linarith only [h4,g,k,he]
  · linarith only [h8,h9,e,g,k,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n498(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(2,3,6,7),(3,4,7,8),(4,5,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · exact n499 a H b c d e f g j (by linarith only [b,f,he])
  · linarith only [h0,d,f,j,he]
  · exact n499 a H b c d e f g j (by linarith only [e,g,j,he])
  · exact n500 a H b c d e f g j he
  · exact n501 a H b c d e f g j he
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n503(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,8),(0,3),(1,3),(0,5),(0,6),(0,7),(1,7),(0,4),(2,8),(2,7),(3,7),(3,8),(3,9),(4,8),(4,7),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,8),(0,1,7,8),(0,2,7,8),(0,3,7,8),(0,4,7,8),(0,1,3,5),(0,1,3,6),(0,1,3,7),(0,1,3,4),(2,3,7,8),(2,4,7,8),(3,4,7,8),(3,4,8,9),(3,4,7,9),(3,5,8,9),(4,5,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h3,h8,h9,c,e,f,g,he]
  · linarith only [h8,b,c,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,h8,c,d,g,j,he]
  · linarith only [h3,h8,c,d,g,j,he]
  · linarith only [h3,f,he]
  · linarith only [h3,h4,b,j,he]
  · linarith only [h3,h4,h5,b,e,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h8,c,g,j,he]
  · linarith only [h3,h8,c,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,g,j,he]
  · linarith only [h3,h9,b,f,g,j,he]
  · linarith only [h7,b,c,f,g,j,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n505(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 3+a 7=a 4+a 6)(k :a 4+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,7),(2,5),(1,6),(3,6),(3,7),(4,7),(4,9),(3,8),(4,8),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(1,2,4,6),(1,2,5,6),(4,5,8,9),(3,4,7,8),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,c,e,f,g,j,k,he]
  · linarith only [h8,b,c,e,f,g,k,he]
  · linarith only [h0,d,e,f,g,j,he]
  · linarith only [h7,d,e,f,j,k,he]
  · exact n502 a H b c d e f g (by linarith only [c,d,e,f,g,j,k,he]) he k
  · linarith only [h8,c,e,j,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n504(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,7),(2,5),(1,6),(3,8),(3,6),(3,7),(4,7),(4,10),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(1,2,4,6),(1,2,5,6),(3,4,7,8),(3,5,7,8),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,9,10),(4,7,9,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,d,e,f,g,j,he]
  · linarith only [h0,d,e,g,j,he]
  · linarith only [h8,c,e,j,he]
  · linarith only [h4,h8,c,e,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,d,e,f,j,he]
  · exact n505 a H b c d e f g j (by linarith only [c,g,he])
  · linarith only [h4,h8,g,he]
  · linarith only [h4,h5,h8,e,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n507(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 4+a 9=a 5+a 8)(k :a 4+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,4,6,7),(2,5,6,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h7,b,c,f,g,j,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h7,b,c,e,f,j,he]
  · linarith only [h1,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,b,c,e,f,g,j,k,he]
  · exact n502 a H b c d e f g (by linarith only [c,d,e,f,g,j,k,he]) j k
  · linarith only [h1,c,d,e,f,g,j,k,he]
  · linarith only [h7,c,e,j,he]
  · linarith only [h7,c,g,he]
  · linarith only [h4,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n506(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,10),(4,9),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(3,4,8,9),(4,5,9,10),(4,6,9,10),(4,7,9,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h7,b,c,f,g,j,he]
  · linarith only [h8,h9,b,e,f,g,j,he]
  · linarith only [h7,b,c,e,f,j,he]
  · linarith only [h1,d,f,j,he]
  · exact n507 a H b c d e f g j (by linarith only [c,g,he])
  · linarith only [h4,g,j,he]
  · linarith only [h8,h9,e,g,j,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n497(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · exact n498 a H b c d e f g he
  · linarith only [h1,d,he]
  · exact n503 a H b c d e f g he
  · exact n504 a H b c d e f g he
  · exact n506 a H b c d e f g he
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n509(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,5),(0,6),(1,6),(1,7),(0,4),(2,7),(2,9),(2,8),(3,7),(3,8),(3,9),(3,10),(4,7),(4,9),(4,8),(4,10),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(2,3,7,9),(2,3,8,9),(2,4,7,9),(2,4,8,9),(2,5,8,9),(2,6,8,9),(2,3,7,8),(2,4,7,8),(3,4,7,8),(3,4,7,9),(3,4,8,9),(3,5,8,9),(3,6,8,9),(3,4,7,10),(3,4,9,10),(3,4,8,10),(3,5,8,10),(3,5,9,10),(3,6,8,10),(3,6,9,10),(3,7,9,10),(4,5,8,9),(4,6,8,9),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,6,9,10),(4,7,9,10),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h7,c,g,j,he]
  · linarith only [h7,c,g,j,he]
  · linarith only [h3,h9,g,j,he]
  · linarith only [h3,h9,c,g,j,he]
  · linarith only [h3,h4,h9,c,g,j,he]
  · linarith only [h3,h8,h9,b,c,f,g,j,he]
  · linarith only [h6,e,g,j,he]
  · linarith only [h3,h8,h9,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,h9,b,c,f,g,j,he]
  · linarith only [h3,h4,h9,c,g,he]
  · linarith only [h1,b,d,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,h9,b,c,f,g,j,he]
  · linarith only [h3,h8,h9,b,c,f,g,j,he]
  · linarith only [h3,h4,h9,c,g,he]
  · linarith only [h3,h4,h8,h9,c,g,he]
  · linarith only [h3,h4,h5,h8,e,he]
  · linarith only [h7,b,c,f,g,j,he]
  · linarith only [h8,h9,b,c,f,g,j,he]
  · linarith only [h7,b,f,g,j,he]
  · linarith only [h6,b,c,e,f,g,j,he]
  · linarith only [h8,h9,b,c,f,g,j,he]
  · linarith only [h8,h9,b,c,f,g,j,he]
  · linarith only [h8,h9,b,c,e,f,g,j,he]
  · linarith only [h7,c,g,he]
  · linarith only [h7,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n510(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(2,4),(2,7),(2,5),(3,5),(3,6),(3,8),(4,5),(3,7),(4,7),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,4,5,6),(0,1,3,4),(2,3,5,7),(2,3,6,7),(2,4,5,7),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,5,7,8),(3,4,5,7),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h4,h9,c,d,e,f,g,j,he]
  · linarith only [h4,h9,c,d,e,f,g,j,he]
  · linarith only [h7,b,d,e,g,j,he]
  · linarith only [h8,b,c,d,e,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h7,e,g,j,he]
  · linarith only [h8,h9,c,g,j,he]
  · linarith only [h8,c,e,j,he]
  · linarith only [h4,h8,c,e,j,he]
  · linarith only [h5,j,he]
  · linarith only [h7,c,g,he]
  · linarith only [h7,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n511(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(3,4,8,9),(3,6,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h7,b,c,f,g,j,he]
  · linarith only [h8,h9,b,c,e,f,g,j,he]
  · linarith only [h7,b,c,e,f,j,he]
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
private def n508(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · exact n509 a H b c d e f g he
  · exact n510 a H b c d e f g he
  · exact n511 a H b c d e f g he
  · linarith only [h4,h9,c,g,he]
  · linarith only [h7,c,g,he]
  · linarith only [h7,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

private def n474(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := generation_right a hgr
  clear hg hb
  rcases h with he | he | he | he | he | he
  · exact n508 a H b c d e f he
  · exact n497 a H b c d e f he
  · exact n475 a H b c d e f he
  · linarith only [h5,e,he]
  · linarith only [h5,h8,e,he]
  · linarith only [h5,h6,c,he]

private def n516(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 5+a 9=a 6+a 8)(m :a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,7,8,10,11,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,c,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n515(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,7),(0,4),(0,5),(1,6),(2,6),(2,7),(1,5),(3,7),(3,8),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(3,4,7,8),(3,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,e,g,j,k,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,f,he]
  · linarith only [h0,c,d,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,f,g,j,he]
  · exact n516 a H b c d e f g j k he
  · linarith only [h0,f,j,k,he]
  · linarith only [h5,e,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n514(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,7),(0,4),(0,5),(1,6),(2,6),(2,7),(1,5),(3,7),(3,8),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(3,4,7,8),(3,5,7,8),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,e,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h4,h5,d,j,he]
  · linarith only [h1,f,he]
  · linarith only [h0,c,d,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,c,f,g,j,he]
  · exact n515 a H b c d e f g j he
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n518(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6)(k :a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,10),(1,5),(3,5),(3,6),(3,8),(4,5),(4,6),(4,8),(4,7),(4,9),(4,10),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,10),(2,3,6,10),(2,3,8,10),(2,4,5,10),(2,4,6,10),(2,4,8,10),(2,4,7,10),(2,4,9,10),(2,5,9,10),(2,7,9,10),(1,2,4,5),(3,4,5,6),(3,4,5,8),(3,4,6,8),(3,4,7,8),(4,5,9,10),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,e,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,e,j,he]
  · exact n516 a H b c d e f g (by linarith only [b,c,d,e,j,k,he]) k (by linarith only [c,d,e,f,j])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h2,h3,h4,h8,e,k,he]
  · linarith only [h0,f,he]
  · linarith only [h3,e,g,j,k,he]
  · linarith only [h5,c,g,j,he]
  · linarith only [h5,c,g,j,he]
  · linarith only [h3,c,e,g,j,k,he]
  · linarith only [h3,d,e,f,g,j,k,he]
  · linarith only [h3,d,f,g,j,he]
  · linarith only [h5,e,k,he]
  · linarith only [h5,e,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n517(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,7),(1,5),(3,5),(3,6),(3,8),(3,7),(4,8),(4,7),(4,9),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,7),(2,3,6,7),(1,2,4,5),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,f,he]
  · linarith only [h8,c,e,j,he]
  · linarith only [h5,d,e,f,g,j,he]
  · linarith only [h5,d,e,f,g,j,he]
  · exact n518 a H b c d e f g j he
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n519(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,7),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,10),(1,5),(1,6),(3,7),(3,9),(3,6),(3,8),(3,10),(4,10),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,7),(1,2,6,7),(1,3,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,6,7),(2,3,7,8),(2,3,6,8),(2,3,7,10),(2,3,9,10),(2,3,6,10),(2,3,8,10),(2,7,9,10),(1,2,5,6),(3,7,9,10),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h2,h3,h8,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,b,c,e,f,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h2,h3,h4,h5,h8,e,he]
  · linarith only [h0,c,f,g,j,he]
  · linarith only [h8,h9,c,d,e,f,g,j,he]
  · linarith only [h8,h9,c,e,g,j,he]
  · linarith only [h6,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n521(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(2,8),(1,5),(3,5),(2,7),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(2,3,5,8),(2,3,7,8),(2,4,7,8),(2,5,7,8),(1,2,4,5),(2,3,5,7),(3,4,7,8),(3,5,7,8),(3,4,7,9),(3,4,8,9),(3,5,7,9),(3,5,8,9),(4,5,7,8),(4,5,7,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,b,e,g,j,k,he]
  · linarith only [h0,b,c,e,j,k,he]
  · linarith only [h0,b,c,e,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,f,he]
  · linarith only [h0,b,e,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h5,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n522(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(1,5),(1,6),(3,6),(1,7),(3,8),(3,7),(3,9),(4,9),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,6,7),(2,3,6,8),(2,3,7,8),(2,3,6,9),(2,3,8,9),(2,3,7,9),(2,3,6,10),(2,3,8,10),(2,3,7,10),(2,3,9,10),(2,4,9,10),(2,5,9,10),(2,6,9,10),(2,7,9,10),(1,2,5,6),(1,2,5,7),(1,2,6,7),(1,3,6,7),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,k,he]
  · linarith only [h0,b,c,k,he]
  · linarith only [h2,h3,c,d,f,k,he]
  · linarith only [h2,h3,h9,c,d,f,g,k,he]
  · linarith only [h2,h3,h4,h8,e,j,he]
  · linarith only [h0,c,d,g,k,he]
  · linarith only [h2,h3,h9,b,c,d,e,g,j,k,he]
  · linarith only [h2,h3,b,c,d,e,g,j,k,he]
  · linarith only [h3,b,c,d,e,g,j,k,he]
  · linarith only [h5,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n520(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,6,7),(3,4,7,8),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · exact n515 a H b c d e f g he j
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · exact n521 a H b c d e f g j he
  · exact n522 a H b c d e f g j he
  · exact n522 a H b c d e f g j (by linarith only [c,d,f,g,j,he])
  · linarith only [h5,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n513(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(1,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(3,4,6,7),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · exact n514 a H b c d e f g he
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,he]
  · linarith only [h1,f,he]
  · exact n517 a H b c d e f g he
  · exact n519 a H b c d e f g he
  · exact n520 a H b c d e f g he
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n524(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(1,6),(1,7),(0,4),(0,5),(2,8),(1,5),(2,7),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,7,8),(2,4,7,8),(2,5,7,8),(3,4,7,8),(3,5,7,8),(3,4,7,9),(3,4,8,9),(3,5,7,9),(3,5,8,9),(4,5,7,8),(4,5,7,9),(4,5,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · linarith only [h8,c,e,j,he]
  · linarith only [h4,h8,c,d,e,f,j,he]
  · linarith only [h4,h8,c,d,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,e,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n525(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,6),(1,7),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,10),(1,5),(3,5),(3,6),(3,7),(3,9),(3,8),(4,9),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,3,5,10),(2,3,6,10),(2,3,7,10),(2,3,9,10),(2,3,8,10),(2,4,9,10),(2,5,9,10),(2,6,9,10),(2,7,9,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,b,c,d,g,j,he]
  · linarith only [h2,h3,h8,b,c,d,e,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,h9,b,c,d,e,g,j,he]
  · linarith only [h8,b,c,d,e,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,c,j,he]
  · linarith only [h2,h3,c,d,f,j,he]
  · linarith only [h2,h3,h4,h8,g,he]
  · linarith only [h2,h3,h4,h5,h8,e,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n526(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(1,6),(1,7),(0,4),(0,5),(2,5),(2,6),(2,7),(2,9),(1,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,9),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,3,5,9),(2,3,6,9),(2,3,7,9),(2,3,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h7,b,c,f,g,j,he]
  · linarith only [h2,h3,h9,b,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,h9,b,e,f,g,j,he]
  · linarith only [h7,b,c,e,f,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,f,j,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n523(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(1,2,4,5),(3,4,7,8),(4,5,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · exact n524 a H b c d e f g he
  · linarith only [h0,f,he]
  · exact n525 a H b c d e f g he
  · exact n526 a H b c d e f g he
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n528(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 7)(j :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,6),(1,7),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,10),(1,5),(3,5),(3,6),(3,7),(3,9),(4,5),(3,8),(4,9),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(1,4,5,6),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(1,4,5,7),(2,3,5,6),(2,4,5,6),(2,3,5,7),(2,3,6,7),(2,4,5,7),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,5,8),(2,3,5,10),(2,3,6,10),(2,3,7,10),(2,3,9,10),(2,4,5,10),(2,3,8,10),(2,4,9,10),(2,5,9,10),(2,6,8,10),(2,6,9,10),(2,7,9,10),(3,4,5,6),(3,4,5,7),(3,4,5,9),(3,6,8,9),(3,4,5,8),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h2,h3,h8,b,c,d,g,j,he]
  · linarith only [h6,b,d,e,g,j,he]
  · linarith only [h8,b,c,d,g,j,he]
  · linarith only [h2,h3,h4,h8,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h6,b,d,e,g,j,he]
  · linarith only [h8,b,c,d,e,j,he]
  · linarith only [h8,h9,b,c,d,e,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,c,j,he]
  · linarith only [h2,h3,c,d,f,j,he]
  · linarith only [h2,h3,h4,h9,c,g,he]
  · linarith only [h2,h3,h4,h8,h9,c,g,he]
  · linarith only [h2,h3,h4,h5,h8,e,he]
  · linarith only [h6,e,g,j,he]
  · linarith only [h6,e,g,j,he]
  · linarith only [h6,c,e,g,j,he]
  · linarith only [h3,c,d,f,g,j,he]
  · linarith only [h8,h9,c,e,g,j,he]
  · linarith only [h3,c,d,f,g,j,he]
  · linarith only [h7,c,g,he]
  · linarith only [h7,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n529(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 7)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,6),(1,7),(0,4),(0,5),(2,5),(2,6),(2,7),(2,9),(1,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,9),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,3,5,9),(2,3,6,9),(2,3,7,9),(2,3,8,9),(2,6,8,9),(3,6,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h7,b,c,f,g,j,he]
  · linarith only [h2,h3,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,h9,b,c,e,f,g,j,he]
  · linarith only [h7,b,c,e,f,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,f,j,he]
  · linarith only [h2,h3,h4,h9,c,g,he]
  · linarith only [h6,c,d,e,f,g,j,he]
  · linarith only [h5,j,he]
  · linarith only [h7,c,g,he]
  · linarith only [h7,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n527(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(1,2,4,5),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,f,he]
  · exact n528 a H b c d e f g he
  · exact n529 a H b c d e f g he
  · linarith only [h4,h9,c,g,he]
  · linarith only [h7,c,g,he]
  · linarith only [h7,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

private def n512(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := generation_right a hgr
  clear hg hb
  rcases h with he | he | he | he | he | he
  · exact n527 a H b c d e f he
  · exact n523 a H b c d e f he
  · exact n513 a H b c d e f he
  · linarith only [h5,e,he]
  · linarith only [h5,h8,e,he]
  · linarith only [h5,h6,c,he]

set_option maxHeartbeats 1000000 in
private def n532(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,7),(0,5),(3,5),(3,6),(3,8),(3,7),(4,7),(4,9),(5,6),(5,7),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,7),(2,3,6,7),(2,5,6,7),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,7,8),(3,5,6,8),(3,5,7,8),(3,5,6,7),(4,5,6,7),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h8,c,e,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h4,h8,c,e,j,he]
  · linarith only [h4,j,he]
  · linarith only [h0,b,d,f,j,he]
  · linarith only [h1,b,c,d,e,f,j,he]
  · linarith only [h0,b,c,d,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n533(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,5),(1,6),(1,7),(1,8),(1,10),(0,4),(2,4),(2,5),(2,7),(0,5),(0,6),(3,6),(3,7),(3,8),(3,9),(3,10),(2,6),(2,8),(4,9),(4,10),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,2,4,7),(1,2,5,7),(1,3,6,7),(1,2,6,7),(1,2,4,8),(1,2,5,8),(1,2,7,8),(1,3,6,8),(1,3,7,8),(1,2,6,8),(1,2,4,10),(1,2,5,10),(1,2,7,10),(1,3,6,10),(1,3,7,10),(1,3,8,10),(1,3,9,10),(1,2,6,10),(1,2,8,10),(1,4,9,10),(1,7,9,10),(2,3,6,7),(0,2,4,5),(0,1,5,6),(0,2,4,6),(0,2,5,6),(3,4,9,10),(3,7,9,10),(2,3,6,8),(2,3,7,8),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,c,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,c,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,c,d,f,j,he]
  · linarith only [h3,h4,h8,b,c,d,e,g,j,he]
  · linarith only [h3,h8,c,d,e,f,j,he]
  · linarith only [h0,b,f,he]
  · linarith only [h3,b,c,d,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,c,f,g,j,he]
  · linarith only [h0,b,c,d,f,j,he]
  · linarith only [h3,h4,h5,h8,e,he]
  · linarith only [h3,h4,h8,c,d,e,f,j,he]
  · linarith only [h3,d,f,j,he]
  · linarith only [h8,h9,c,e,g,j,he]
  · linarith only [h6,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n535(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(2,8),(0,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(2,3,5,6),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,7,8),(2,5,6,8),(2,5,7,8),(0,1,4,5),(0,2,4,5),(3,5,6,7),(3,4,7,8),(3,5,6,8),(3,5,7,8),(3,4,7,9),(3,4,8,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,b,e,g,j,k,he]
  · linarith only [h0,b,c,e,j,k,he]
  · linarith only [h0,b,c,e,g,j,k,he]
  · linarith only [h0,b,c,e,g,j,k,he]
  · linarith only [h3,h9,c,e,g,j,k,he]
  · linarith only [h3,h9,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,c,d,e,f,g,j,k,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h3,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,c,d,e,f,k,he]
  · linarith only [h3,h9,d,e,f,k,he]
  · linarith only [h3,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,e,f,k,he]
  · linarith only [h3,c,d,e,f,k,he]
  · linarith only [h3,h9,d,e,f,k,he]
  · linarith only [h5,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n536(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,5),(0,4),(2,4),(2,5),(2,6),(2,7),(2,9),(0,5),(1,6),(3,7),(3,6),(4,6),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(2,3,6,7),(2,4,6,7),(2,5,6,7),(2,3,7,9),(2,3,6,9),(2,4,6,9),(2,4,7,9),(2,4,8,9),(2,5,6,9),(2,5,7,9),(2,5,8,9),(0,2,4,5),(1,2,4,6),(1,2,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,9,10),(4,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,g,j,k,he]
  · linarith only [h0,b,c,g,j,k,he]
  · linarith only [h1,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,d,g,k,he]
  · linarith only [h3,c,e,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,f,g,j,k,he]
  · linarith only [h0,b,c,d,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,f,g,j,k,he]
  · linarith only [h0,b,c,d,f,k,he]
  · linarith only [h4,g,he]
  · linarith only [h4,h8,e,j,he]
  · linarith only [h5,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n537(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,8),(1,9),(1,10),(0,4),(2,4),(2,5),(0,5),(0,6),(3,6),(3,7),(3,8),(3,9),(3,10),(2,6),(4,6),(2,8),(2,7),(4,8),(4,9),(4,10),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,8),(1,2,5,8),(1,3,6,8),(1,3,7,8),(1,2,6,8),(1,4,6,8),(1,2,7,8),(1,2,4,9),(1,2,5,9),(1,3,6,9),(1,3,7,9),(1,3,8,9),(1,2,6,9),(1,4,6,9),(1,2,8,9),(1,2,7,9),(1,4,8,9),(1,2,4,10),(1,2,5,10),(1,3,6,10),(1,3,7,10),(1,3,8,10),(1,3,9,10),(1,2,6,10),(1,4,6,10),(1,2,8,10),(1,2,7,10),(1,4,8,10),(1,4,9,10),(1,7,9,10),(0,2,4,5),(0,2,4,6),(0,2,5,6),(3,4,6,7),(3,4,6,8),(3,4,6,9),(3,4,8,9),(3,4,6,10),(3,4,8,10),(3,4,9,10),(3,7,9,10),(2,3,6,8),(2,3,7,8),(2,4,6,8),(2,3,6,7),(2,4,6,7),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,f,g,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,f,g,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,c,d,f,g,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,f,g,j,k,he]
  · linarith only [h1,c,d,f,j,k,he]
  · linarith only [h3,h9,b,c,d,e,g,j,k,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,f,g,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,f,j,k,he]
  · linarith only [h3,h4,h8,e,j,he]
  · linarith only [h3,h9,d,e,f,g,k,he]
  · linarith only [h3,d,f,j,k,he]
  · linarith only [h4,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,c,d,e,f,g,k,he]
  · linarith only [h4,c,d,e,f,g,j,k,he]
  · linarith only [h4,c,e,g,j,k,he]
  · linarith only [h5,e,j,he]
  · linarith only [h5,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n534(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(2,7),(0,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,6,7),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,7,8),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · exact n535 a H b c d e f g j he
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n536 a H b c d e f g j he
  · exact n537 a H b c d e f g j (by linarith only [c,g,he])
  · linarith only [h5,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n531(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(0,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,6,7),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n532 a H b c d e f g he
  · exact n533 a H b c d e f g he
  · exact n534 a H b c d e f g he
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n539(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 8)(j :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,5),(1,6),(1,7),(0,4),(2,4),(2,5),(2,6),(2,7),(2,8),(2,10),(0,5),(3,5),(3,6),(3,7),(3,9),(3,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,2,4,7),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,3,5,10),(2,3,6,10),(2,3,7,10),(2,3,9,10),(2,3,8,10),(2,4,9,10),(2,5,9,10),(2,6,9,10),(2,7,9,10),(0,2,4,5),(4,5,9,10),(4,6,9,10),(4,7,9,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,b,c,d,g,j,he]
  · linarith only [h4,h8,b,c,d,e,f,g,j,he]
  · linarith only [h4,h8,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,h9,b,c,d,e,g,j,he]
  · linarith only [h8,b,c,d,e,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,c,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h4,h8,d,f,g,he]
  · linarith only [h4,h8,h9,d,e,f,g,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,b,c,d,f,j,he]
  · linarith only [h4,h8,g,he]
  · linarith only [h4,h5,h8,e,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n540(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 8)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,4),(1,5),(1,6),(1,7),(1,9),(0,4),(2,4),(2,5),(2,6),(2,7),(0,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,2,4,7),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(1,2,4,9),(1,2,5,9),(1,2,6,9),(1,2,7,9),(1,3,5,9),(1,3,6,9),(1,3,7,9),(1,3,8,9),(1,4,8,9),(2,3,5,6),(2,3,5,7),(2,3,6,7),(0,1,4,5),(0,2,4,5),(3,4,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,f,j,he]
  · linarith only [h1,d,f,j,he]
  · linarith only [h3,h9,d,f,g,j,he]
  · linarith only [h3,h4,h9,d,e,f,g,j,he]
  · linarith only [h3,h9,d,e,f,j,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,b,d,f,j,he]
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n538(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(0,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,7,8),(4,5,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n539 a H b c d e f g he
  · exact n540 a H b c d e f g he
  · linarith only [h8,g,he]
  · linarith only [h8,h9,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n542(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 7)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,5),(1,6),(1,7),(1,9),(0,4),(2,4),(2,5),(2,6),(2,7),(0,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,2,4,7),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,3,6,7),(1,2,4,9),(1,2,5,9),(1,2,6,9),(1,2,7,9),(1,3,5,9),(1,3,6,9),(1,3,7,9),(1,3,8,9),(1,4,8,9),(1,6,8,9),(2,3,5,6),(2,3,5,7),(2,3,6,7),(0,2,4,5),(3,4,8,9),(3,6,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,f,j,he]
  · linarith only [h1,d,f,j,he]
  · linarith only [h3,h8,h9,b,c,d,g,j,he]
  · linarith only [h3,h9,c,d,f,g,j,he]
  · linarith only [h3,h4,h9,c,d,e,f,g,j,he]
  · linarith only [h3,h9,d,e,f,j,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,b,d,f,j,he]
  · linarith only [h3,h4,h9,c,g,he]
  · linarith only [h5,j,he]
  · linarith only [h7,c,g,he]
  · linarith only [h7,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n541(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(0,5),(3,6),(3,7),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n542 a H b c d e f g he
  · linarith only [h4,h9,c,g,he]
  · linarith only [h7,c,g,he]
  · linarith only [h7,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

private def n530(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8)(f :a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := generation_right a hgr
  clear hg hb
  rcases h with he | he | he | he | he | he
  · exact n541 a H b c d e f he
  · exact n538 a H b c d e f he
  · exact n531 a H b c d e f he
  · linarith only [h5,e,he]
  · linarith only [h5,h8,e,he]
  · linarith only [h5,h6,c,he]

private def n473(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := generation_left a hgl
  clear hg hb
  rcases h with he | he | he | he | he | he
  · linarith only [h3,h4,b,he]
  · linarith only [h1,h4,d,he]
  · exact n474 a H b c d e he
  · linarith only [h4,d,he]
  · exact n512 a H b c d e he
  · exact n530 a H b c d e he

private def n548(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4)(m :a 3+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,f,g,j,k,m]
  · left; decide +kernel

private def n549(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4)(m :a 3+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,9,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
  · left; decide +kernel

private def n550(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4)(m :a 3+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,9,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
  · left; decide +kernel

private def n551(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4)(m :a 3+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,9,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

private def n552(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4)(m :a 3+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,9,14,15] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n547(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(1,5),(1,6),(1,7),(2,7),(3,9),(3,10),(3,7),(3,8),(4,9),(4,7),(4,8),(4,10),(5,8),(6,8),(5,10),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(3,4,7,9),(3,4,8,9),(3,5,8,9),(3,6,8,9),(3,7,8,9),(3,4,9,10),(3,4,7,10),(3,4,8,10),(3,5,8,10),(3,6,8,10),(3,7,8,10),(3,4,7,8),(4,5,8,9),(4,6,8,9),(4,7,8,9),(4,5,8,10),(4,6,8,10),(4,7,8,10),(5,6,8,10),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,f,j,he]
  · exact n548 a H b c d e f g j k (by linarith only [b,e,f,g,j,k,he])
  · exact n549 a H b c d e f g j k (by linarith only [b,c,f,g,j,k,he])
  · exact n550 a H b c d e f g j k (by linarith only [c,g,he])
  · exact n551 a H b c d e f g j k he
  · exact n552 a H b c d e f g j k he
  · linarith only [h0,b,d,f,g,k,he]
  · linarith only [h8,b,c,d,f,g,j,k,he]
  · exact n548 a H b c d e f g j k (by linarith only [b,c,e,f,g,j,k,he])
  · exact n549 a H b c d e f g j k (by linarith only [c,he])
  · exact n550 a H b c d e f g j k (by linarith only [c,he])
  · exact n551 a H b c d e f g j k (by linarith only [e,he])
  · linarith only [h0,b,c,d,f,g,k,he]
  · exact n548 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
  · exact n549 a H b c d e f g j k (by linarith only [b,c,d,f,g,j,k,he])
  · exact n550 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
  · linarith only [h8,b,f,g,j,k,he]
  · exact n548 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
  · exact n549 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
  · linarith only [h8,g,he]
  · exact n548 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n553(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 2+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(0,5),(1,6),(1,7),(1,8),(1,10),(0,4),(1,5),(2,5),(0,6),(0,7),(3,9),(2,6),(2,7),(2,8),(4,9),(4,10),(3,7),(3,8),(3,10),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,5),(1,2,5,6),(1,2,5,7),(1,2,6,7),(1,2,5,8),(1,2,6,8),(1,2,7,8),(1,3,7,8),(1,2,5,10),(1,3,9,10),(1,2,6,10),(1,2,7,10),(1,2,8,10),(1,4,9,10),(1,3,7,10),(1,3,8,10),(0,1,3,4),(0,1,3,6),(0,1,5,6),(0,2,5,6),(0,1,3,7),(0,1,6,7),(0,1,5,7),(0,2,5,7),(0,2,6,7),(2,3,7,8),(3,4,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,f,j,he]
  · linarith only [h0,b,d,e,g,k,he]
  · linarith only [h0,b,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,k,he]
  · linarith only [h0,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,c,d,e,k,he]
  · linarith only [h0,c,d,e,k,he]
  · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,d,e,k,he]
  · linarith only [h8,h9,b,c,d,e,f,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,j,k,he]
  · linarith only [h8,h9,b,d,e,f,j,k,he]
  · linarith only [h0,e,f,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,j,k,he]
  · linarith only [h8,h9,b,d,e,f,j,k,he]
  · linarith only [h0,d,f,j,he]
  · linarith only [h0,b,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,g,k,he]
  · linarith only [h0,b,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,b,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,k,he]
  · linarith only [h0,c,d,e,f,j,k,he]
  · linarith only [h0,b,e,k,he]
  · exact hfalse

private def n555(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 3+a 7=a 4+a 6)(m :a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,10,12,13,15] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n554(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(1,5),(2,6),(2,7),(2,5),(1,6),(3,6),(3,7),(3,8),(4,8),(4,9),(4,10),(2,8),(5,7),(5,9),(5,8),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(1,2,5,6),(3,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,5,7,10),(4,5,9,10),(4,5,8,10),(2,3,6,8),(2,3,7,8),(2,5,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,f,j,he]
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,d,e,g,k,he]
  · linarith only [h0,c,e,f,k,he]
  · linarith only [h0,c,d,e,j,k,he]
  · linarith only [h8,h9,c,d,e,f,j,k,he]
  · exact n555 a H b c d e f g j k (by linarith only [c,g,he])
  · linarith only [h8,h9,c,d,e,f,j,k,he]
  · linarith only [h0,d,e,j,k,he]
  · linarith only [h8,h9,d,e,f,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,c,e,f,k,he]
  · exact hfalse

private def n557(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 5+a 9=a 6+a 8)(m :a 0+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,10,12,14,16] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

private def n558(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 5+a 9=a 6+a 8)(m :a 4+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h5.le
  apply terminal a ![0,2,4,6,10,12,13,14,15,16,17] (a 6-a 5) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale,c,f,g,k,m]
    · dsimp; linarith only [hz,hscale,c,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · right; exact pair_count ![0,2,4,6,10,12,13,14,15,16,17] [1,2,3,4,5,6,7,8,9,10,14,20,21,31,32,42,43,51,52,53,54,64,65,76,87,98] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private def n556(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(0,5),(1,6),(0,4),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,6),(0,1,5,6),(0,2,5,6),(0,1,3,5),(1,2,5,6),(0,1,3,4),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · exact n548 a H b c d e f g j (by linarith only [b,j,he]) (by linarith only [c,d,e,f,g,j,k,he])
  · exact n557 a H b c d e f g j k (by linarith only [b,f,he])
  · linarith only [h0,d,f,j,he]
  · exact n548 a H b c d e f g j (by linarith only [b,f,he]) (by linarith only [c,d,e,f,g,j,k,he])
  · linarith only [h0,d,f,j,he]
  · exact n548 a H b c d e f g j (by linarith only [e,g,j,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
  · exact n557 a H b c d e f g j k (by linarith only [b,c,d,f,g,he])
  · exact n548 a H b c d e f g j (by linarith only [b,f,j,k,he]) (by linarith only [c,d,e,f,g,j,k,he])
  · exact n558 a H b c d e f g j k (by linarith only [c,g,he])
  · exact n548 a H b c d e f g j (by linarith only [b,f,g,j,he]) (by linarith only [c,d,e,f,g,j,k,he])
  · exact hfalse

private def n560(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 5+a 9=a 7+a 8)(m :a 0+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,10,12,16,18] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · right; exact pair_count ![0,1,2,3,5,6,8,10,12,16,18] [1,2,3,4,5,6,7,8,9,10,14,16,17,18,19,20,21,30,32,41,43,54,64,65,76,87] (by decide +kernel) (by decide +kernel)

private def n561(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 5+a 9=a 7+a 8)(m :a 2+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,9,12,15,21,24] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · right; exact pair_count ![0,1,2,3,5,6,9,12,15,21,24] [1,2,3,4,5,6,7,8,9,10,14,16,17,18,19,20,21,27,28,29,30,31,32,41,43,52] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private def n559(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4)(k :a 5+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(0,5),(1,6),(0,4),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(6,8),(6,9),(5,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,6),(0,1,5,6),(0,2,5,6),(0,1,3,5),(1,2,5,6),(0,1,3,4),(2,3,6,7),(2,4,6,7),(3,4,6,7),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · exact n549 a H b c d e f g j (by linarith only [b,j,he]) (by linarith only [c,d,e,f,g,j,k,he])
  · exact n560 a H b c d e f g j k (by linarith only [b,f,he])
  · linarith only [h0,d,f,j,he]
  · exact n549 a H b c d e f g j (by linarith only [b,f,he]) (by linarith only [c,d,e,f,g,j,k,he])
  · linarith only [h0,d,f,j,he]
  · exact n549 a H b c d e f g j (by linarith only [e,g,j,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
  · exact n561 a H b c d e f g j k he
  · exact n560 a H b c d e f g j k (by linarith only [b,d,e,f,g,he])
  · exact n549 a H b c d e f g j (by linarith only [b,c,f,g,j,he]) (by linarith only [c,d,e,f,g,j,k,he])
  · linarith only [h5,e,g,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n546(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(2,3,6,7),(2,4,6,7),(3,4,6,7),(4,5,7,8),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n547 a H b c d e f g j (by linarith only [b,f,he])
  · linarith only [h0,d,f,j,he]
  · exact n547 a H b c d e f g j (by linarith only [e,g,j,he])
  · exact n553 a H b c d e f g j he
  · exact n554 a H b c d e f g j he
  · exact n547 a H b c d e f g j (by linarith only [b,c,f,g,j,he])
  · exact n556 a H b c d e f g j he
  · exact n559 a H b c d e f g j he
  · exact n556 a H b c d e f g j (by linarith only [e,g,he])
  · exact hfalse

private def n564(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5)(k :a 3+a 8=a 4+a 5)(m :a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,8,9,10,11,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

private def n565(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5)(k :a 3+a 8=a 4+a 5)(m :a 4+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,8,9,10,11,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

private def n566(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5)(k :a 3+a 8=a 4+a 5)(m :a 4+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,8,9,10,11,14,15] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n563(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5)(k :a 3+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(1,6),(2,5),(2,6),(3,6),(3,7),(3,8),(4,6),(4,9),(4,7),(4,8),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(1,2,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,c,e,g,j,k,he]
  · linarith only [h0,b,c,d,e,g,j,k,he]
  · linarith only [h0,b,c,g,j,k,he]
  · linarith only [h0,b,j,k,he]
  · linarith only [h0,b,e,g,j,k,he]
  · exact n564 a H b c d e f g j k (by linarith only [c,g,he])
  · exact n565 a H b c d e f g j k he
  · exact n566 a H b c d e f g j k he
  · exact n564 a H b c d e f g j k (by linarith only [b,c,f,g,j,he])
  · exact n565 a H b c d e f g j k (by linarith only [b,e,f,g,j,he])
  · exact n564 a H b c d e f g j k (by linarith only [b,c,e,f,g,he,j])
  · exact hfalse

private def n568(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5)(k :a 5+a 9=a 6+a 8)(m :a 3+a 9=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,9,10,11,12,13,14,15] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k,m]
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
private def n567(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5)(k :a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(0,4),(2,4),(2,5),(2,6),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,4,5,6),(0,1,3,4),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,4,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n548 a H b c d e f g he (by linarith only [j,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
  · exact n564 a H b c d e f g j (by linarith only [b,c,d,e,f,g,j,he]) (by linarith only [b,c,f,g,j,k])
  · exact n548 a H b c d e f g (by linarith only [b,f,j,he]) (by linarith only [b,f,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,he]
  · linarith only [h3,j,he]
  · linarith only [h1,b,d,j,he]
  · exact n548 a H b c d e f g (by linarith only [b,d,e,f,g,j,he]) (by linarith only [b,d,e,f,g,j,he]) (by linarith only [b,c,f,g,j,k,he])
  · linarith only [h1,b,d,e,g,j,he]
  · exact n564 a H b c d e f g j he (by linarith only [b,c,f,g,j,k])
  · exact n548 a H b c d e f g (by linarith only [b,c,d,e,f,g,j,he]) (by linarith only [b,c,d,e,f,g,j,he]) (by linarith only [b,f,j,k,he])
  · linarith only [h1,b,c,d,g,j,he]
  · exact n568 a H b c d e f g j k he
  · exact n564 a H b c d e f g j (by linarith only [k,he]) (by linarith only [b,c,f,g,j,k])
  · exact n548 a H b c d e f g (by linarith only [b,c,d,f,g,j,k,he]) (by linarith only [b,c,d,f,g,j,k,he]) (by linarith only [b,e,f,g,j,he])
  · linarith only [h1,b,d,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n569(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5)(k :a 5+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(0,4),(2,4),(2,9),(2,5),(2,6),(2,7),(2,8),(3,8),(4,6),(4,7),(4,8),(5,8),(4,9),(5,10),(5,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(0,1,3,4),(2,3,8,9),(2,4,6,9),(2,4,7,9),(2,4,8,9),(2,5,8,9),(2,4,6,7),(2,4,6,8),(2,4,7,8),(3,4,6,8),(3,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n549 a H b c d e f g he (by linarith only [j,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
  · exact n565 a H b c d e f g j (by linarith only [b,c,d,e,f,g,j,he]) (by linarith only [b,e,f,g,j,k])
  · exact n549 a H b c d e f g (by linarith only [b,f,j,he]) (by linarith only [b,f,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
  · linarith only [h1,d,he]
  · linarith only [h0,b,e,g,j,k,he]
  · exact n565 a H b c d e f g j (by linarith only [e,g,j,k,he]) (by linarith only [b,e,f,g,j,k])
  · exact n549 a H b c d e f g (by linarith only [b,c,d,e,f,g,he,j,k]) (by linarith only [b,c,d,e,f,g,he,j,k]) (by linarith only [b,f,he])
  · linarith only [h1,b,d,e,g,j,k,he]
  · linarith only [h3,b,e,f,g,j,k,he]
  · linarith only [h3,e,g,j,he]
  · linarith only [h1,b,c,d,e,g,j,he]
  · linarith only [h3,c,g,j,he]
  · exact n549 a H b c d e f g (by linarith only [b,c,d,e,f,g,j,he]) (by linarith only [b,c,d,e,f,g,j,he]) (by linarith only [b,f,j,k,he])
  · linarith only [h1,b,c,d,g,j,he]
  · linarith only [h0,b,e,f,g,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n562(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n547 a H b c d e f g he (by linarith only [j,he])
  · linarith only [h1,d,he]
  · linarith only [h1,b,d,j,he]
  · exact n547 a H b c d e f g (by linarith only [b,d,e,f,g,j,he]) (by linarith only [b,d,e,f,g,j,he])
  · linarith only [h1,b,d,e,g,j,he]
  · exact n563 a H b c d e f g j he
  · exact n547 a H b c d e f g (by linarith only [b,c,d,e,f,g,he,j]) (by linarith only [b,c,d,e,f,g,he,j])
  · linarith only [h1,b,c,d,g,j,he]
  · exact n567 a H b c d e f g j he
  · exact n569 a H b c d e f g j he
  · exact n567 a H b c d e f g j (by linarith only [e,g,he])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n571(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6)(k :a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(4,7),(4,8),(5,6),(5,7),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(1,2,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,5,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,he]
  · linarith only [h1,b,d,e,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,b,f,j,he]
  · linarith only [h4,j,he]
  · linarith only [h1,d,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,c,d,e,f,j,he]
  · linarith only [h1,c,d,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,c,d,f,g,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n570(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,7),(2,5),(1,6),(3,6),(3,7),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,9),(5,8),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(2,5,6,7),(1,2,4,6),(1,2,5,6),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,10),(4,5,7,10),(4,5,9,10),(4,5,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,b,f,j,he]
  · linarith only [h0,d,e,f,g,j,he]
  · linarith only [h0,d,e,g,j,he]
  · linarith only [h4,j,he]
  · linarith only [h1,d,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,c,d,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · exact n571 a H b c d e f g j (by linarith only [c,g,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,d,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n573(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,7),(2,5),(1,6),(3,6),(3,7),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(2,5,6,7),(1,2,4,6),(1,2,5,6),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h0,b,f,k,he]
  · linarith only [h0,d,e,f,g,k,he]
  · linarith only [h0,d,e,g,k,he]
  · linarith only [h4,k,he]
  · linarith only [h1,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,c,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,e,f,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n574(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,8),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,8),(2,3,6,8),(2,4,5,8),(2,4,6,8),(2,4,7,8),(2,5,6,8),(2,5,7,8),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,k,he]
  · exact n548 a H b c d e f g (by linarith only [b,c,d,e,f,g,k,he]) (by linarith only [b,c,d,e,f,g,k,he]) (by linarith only [b,f,j,he])
  · linarith only [h0,b,k,he]
  · linarith only [h4,h8,b,e,f,g,j,k,he]
  · linarith only [h0,b,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,c,e,g,k,he]
  · exact n548 a H b c d e f g (by linarith only [c,d,e,f,k,he]) (by linarith only [b,c,d,g,k,he]) (by linarith only [e,g,j,k,he])
  · linarith only [h1,d,f,k,he]
  · exact n548 a H b c d e f g (by linarith only [c,d,e,f,k,he]) (by linarith only [b,d,e,g,k,he]) (by linarith only [c,g,j,k,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,e,f,g,j,k,he]
  · exact n548 a H b c d e f g (by linarith only [c,d,e,f,g,j,k,he]) (by linarith only [b,c,d,e,g,he,j,k]) (by linarith only [k,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,c,d,e,f,g,j,k,he]
  · exact n548 a H b c d e f g (by linarith only [c,d,e,f,k,he]) (by linarith only [b,c,d,e,g,k,he]) (by linarith only [g,j,k,he])
  · exact hfalse

private def n576(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 4+a 10=a 6+a 7)(m :a 3+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,8,10,11,12,13,14,15] (a 2-a 1) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n575(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 4+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(0,5),(1,5),(0,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,6),(0,1,5,6),(0,2,5,6),(0,3,5,6),(0,4,5,6),(0,1,3,5),(0,1,3,4),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h3,h9,f,g,he]
  · linarith only [h0,c,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,b,c,d,f,g,j,k,he]
  · linarith only [h3,h9,b,c,d,f,g,j,k,he]
  · linarith only [h3,f,he]
  · linarith only [h1,d,he]
  · linarith only [h0,b,c,f,g,j,k,he]
  · linarith only [h3,h9,b,c,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · exact n576 a H b c d e f g j k he
  · linarith only [h1,d,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h4,c,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n572(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n556 a H b c d e f g he j
  · linarith only [h1,d,he]
  · exact n567 a H b c d e f g he j
  · exact n573 a H b c d e f g j he
  · exact n574 a H b c d e f g j he
  · exact n573 a H b c d e f g j (by linarith only [c,e,he])
  · exact n567 a H b c d e f g (by linarith only [b,f,j,he]) j
  · exact n575 a H b c d e f g j (by linarith only [c,g,he])
  · exact n567 a H b c d e f g (by linarith only [b,f,g,he]) j
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n578(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 7+a 8)(k :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,7),(2,5),(1,6),(3,9),(3,6),(3,7),(3,8),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(6,8),(5,10),(5,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(2,5,6,7),(1,2,4,6),(1,2,5,6),(3,4,8,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(3,6,8,9),(3,5,6,7),(3,5,6,8),(3,5,7,8),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,6,8,9),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,6,8,10),(4,5,9,10),(5,6,8,10),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h0,b,f,k,he]
  · linarith only [h0,d,e,f,g,k,he]
  · linarith only [h0,d,e,g,k,he]
  · linarith only [h3,e,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,e,f,g,j,k,he]
  · linarith only [h4,j,k,he]
  · linarith only [h4,k,he]
  · linarith only [h1,c,d,e,f,k,he]
  · linarith only [h4,c,e,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,c,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,e,f,k,he]
  · linarith only [h5,e,g,j,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n579(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 7+a 8)(k :a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(1,5),(0,4),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,8),(6,9),(5,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(2,4,5,6),(2,3,5,7),(2,3,6,7),(2,4,5,7),(2,4,6,7),(2,5,6,7),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,5,6,8),(3,5,7,8),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h3,h9,b,c,e,f,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h3,h9,b,c,f,j,k,he]
  · linarith only [h3,h9,b,c,f,g,j,k,he]
  · linarith only [h3,h9,b,c,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,c,g,j,k,he]
  · linarith only [h1,d,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,g,j,k,he]
  · linarith only [h3,h9,e,g,j,k,he]
  · linarith only [h4,c,e,g,j,k,he]
  · linarith only [h4,c,e,g,j,k,he]
  · linarith only [h4,c,e,g,j,k,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n580(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 7+a 8)(k :a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(1,4),(1,5),(0,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(0,1,3,6),(0,1,4,6),(0,1,5,6),(0,2,5,6),(0,3,5,6),(0,4,5,6),(0,1,3,4),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h3,h9,f,g,he]
  · linarith only [h5,f,he]
  · linarith only [h0,c,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h3,h9,b,c,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,c,d,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h4,c,e,j,k,he]
  · linarith only [h5,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n577(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(6,8),(6,9),(5,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n559 a H b c d e f g he j
  · linarith only [h1,d,he]
  · exact n569 a H b c d e f g he j
  · exact n578 a H b c d e f g j he
  · exact n569 a H b c d e f g (by linarith only [b,c,f,g,he]) j
  · exact n579 a H b c d e f g j he
  · exact n580 a H b c d e f g j (by linarith only [c,g,he])
  · exact n569 a H b c d e f g (by linarith only [b,e,f,g,j,he]) j
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n545(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 9) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,7,8),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · exact n546 a H b c d e f g he
  · linarith only [h1,d,he]
  · exact n562 a H b c d e f g he
  · exact n570 a H b c d e f g he
  · exact n562 a H b c d e f g (by linarith only [b,c,f,g,he])
  · exact n572 a H b c d e f g he
  · exact n577 a H b c d e f g he
  · exact n572 a H b c d e f g (by linarith only [e,g,he])
  · exact hfalse

private def n584(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 5=a 2+a 4)(k :a 0+a 6=a 2+a 4)(m :a 0+a 7=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,9,11,12,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,f,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n583(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 5=a 2+a 4)(k :a 0+a 6=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(1,3),(0,5),(1,7),(0,4),(0,6),(2,7),(1,6),(2,6),(3,7),(3,8),(3,9),(2,8),(4,8),(4,10),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,7),(0,1,6,7),(0,2,6,7),(0,1,3,5),(1,2,6,7),(0,1,3,4),(0,1,3,6),(3,4,8,9),(2,3,7,8),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,h9,d,e,f,g,j,k,he]
  · exact n548 a H b c d e f (by linarith only [e,j,k,he]) j (by linarith only [b,k]) (by linarith only [c,d,f,g,k,he])
  · exact n584 a H b c d e f g j k (by linarith only [b,j,k,he])
  · linarith only [h0,d,f,j,he]
  · exact n548 a H b c d e f (by linarith only [e,f,k,he]) j (by linarith only [b,k]) (by linarith only [c,d,g,j,k,he])
  · linarith only [h0,d,f,j,he]
  · linarith only [h0,d,f,j,k,he]
  · linarith only [h0,d,e,f,g,k,he]
  · exact n548 a H b c d e f (by linarith only [b,c,j,k,he]) j (by linarith only [b,k]) (by linarith only [b,c,d,e,f,g,k,he])
  · exact n548 a H b c d e f (by linarith only [f,j,k,he]) j (by linarith only [b,k]) (by linarith only [c,d,e,g,k,he])
  · exact n584 a H b c d e f g j k (by linarith only [b,e,j,k,he])
  · exact n548 a H b c d e f he j (by linarith only [b,k]) (by linarith only [c,d,e,f,g,j,k,he])
  · exact hfalse

private def n586(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 5=a 2+a 4)(k :a 1+a 7=a 2+a 6)(m :a 1+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,9,10,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,m]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n585(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 5=a 2+a 4)(k :a 1+a 7=a 2+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(3,10),(3,8),(4,7),(4,8),(5,8),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(0,1,3,4),(2,3,5,6),(3,4,7,10),(3,4,8,10),(3,5,8,10),(3,4,9,10),(3,5,9,10),(3,6,9,10),(3,4,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n548 a H b c d e f (by linarith only [e,k,he]) j (by linarith only [b,f,he]) (by linarith only [c,d,f,g,j,k,he])
  · exact n586 a H b c d e f g j k he
  · linarith only [h0,d,f,j,he]
  · exact n548 a H b c d e f (by linarith only [b,e,f,j,k,he]) j (by linarith only [j,he]) (by linarith only [b,c,d,g,j,k,he])
  · linarith only [h5,c,d,e,f,g,j,k,he]
  · exact n548 a H b c d e f (by linarith only [d,e,f,g,j,k,he]) j (by linarith only [b,d,g,j,k,he]) (by linarith only [c,j,k,he])
  · exact n586 a H b c d e f g j k (by linarith only [b,d,g,j,k,he])
  · linarith only [h0,d,e,k,he]
  · linarith only [h0,d,e,f,k,he]
  · linarith only [h8,h9,d,e,f,g,j,k,he]
  · linarith only [h0,c,d,e,k,he]
  · exact n548 a H b c d e f (by linarith only [g,j,k,he]) j (by linarith only [b,e,f,g,j,he]) (by linarith only [c,d,e,f,j,k,he])
  · exact n548 a H b c d e f he j (by linarith only [b,e,f,k,he]) (by linarith only [c,d,e,f,g,j,k,he])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n587(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 5=a 2+a 4)(k :a 2+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(0,5),(1,7),(1,8),(1,10),(0,4),(1,5),(2,5),(3,5),(0,7),(2,7),(2,8),(4,9),(4,10),(3,7),(3,8),(3,9),(3,10),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,5),(1,2,5,7),(1,3,5,7),(1,2,5,8),(1,3,5,8),(1,2,7,8),(1,3,7,8),(1,2,5,10),(1,3,5,10),(1,2,7,10),(1,2,8,10),(1,4,9,10),(1,3,7,10),(1,3,8,10),(1,3,9,10),(0,1,3,4),(0,1,3,7),(0,1,5,7),(0,2,5,7),(0,3,5,7),(2,3,5,7),(2,3,5,8),(2,3,7,8),(3,4,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,f,j,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h0,b,d,k,he]
  · linarith only [h0,d,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,j,k,he]
  · linarith only [h8,h9,b,c,d,f,j,k,he]
  · linarith only [h0,c,f,j,k,he]
  · linarith only [h8,h9,b,c,d,f,j,k,he]
  · linarith only [h8,h9,b,c,d,f,j,k,he]
  · linarith only [h0,c,d,k,he]
  · linarith only [h0,d,f,j,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,c,d,g,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h0,d,f,j,k,he]
  · linarith only [h0,b,c,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n588(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 5=a 2+a 4)(k :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(1,5),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(4,7),(4,8),(4,9),(4,10),(2,8),(5,7),(6,7),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(4,5,7,8),(4,6,7,8),(4,5,7,9),(4,6,7,9),(4,5,7,10),(4,6,7,10),(4,5,9,10),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,7,8),(2,5,7,8),(2,6,7,8),(5,6,7,9),(5,6,7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,f,j,he]
  · exact n584 a H b c d e f g j (by linarith only [b,j,he]) (by linarith only [c,d,e,k,he])
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,d,j,k,he]
  · exact n584 a H b c d e f g j (by linarith only [d,k,he]) (by linarith only [b,c,d,e,j,k,he])
  · linarith only [h8,h9,c,d,f,j,k,he]
  · linarith only [h0,d,e,g,j,k,he]
  · linarith only [h8,h9,c,d,f,j,k,he]
  · linarith only [h0,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,d,j,k,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,b,k,he]
  · linarith only [h0,b,f,k,he]
  · linarith only [h8,h9,b,c,d,e,g,j,k,he]
  · linarith only [h6,c,g,he]
  · linarith only [h6,c,e,g,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n582(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(0,5),(1,6),(1,7),(0,4),(1,5),(2,6),(2,7),(2,8),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,6),(0,1,5,6),(0,1,3,5),(1,2,6,7),(0,1,3,4),(2,3,7,8),(2,4,7,8),(3,4,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h4,h8,d,e,g,j,he]
  · exact n583 a H b c d e f g j (by linarith only [j,he])
  · linarith only [h0,d,f,j,he]
  · exact n585 a H b c d e f g j he
  · linarith only [h0,d,f,j,he]
  · exact n585 a H b c d e f g j (by linarith only [b,c,e,f,j,he])
  · exact n587 a H b c d e f g j he
  · exact n588 a H b c d e f g j he
  · exact n583 a H b c d e f g j (by linarith only [e,f,g,j,he])
  · exact n556 a H b c d e f he j (by linarith only [e,g])
  · exact hfalse

private def n591(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 2+a 6=a 3+a 5)(k :a 1+a 6=a 2+a 4)(m :a 1+a 7=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,8,9,11,13,14,16] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,b,f,j,k]
    · dsimp; linarith only [hz,hscale,b,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n590(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 2+a 6=a 3+a 5)(k :a 1+a 6=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,7),(0,4),(1,6),(2,7),(2,8),(2,5),(2,6),(3,7),(3,8),(3,9),(4,8),(4,10),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,7),(1,2,6,7),(0,1,3,4),(1,2,5,6),(2,3,7,8),(3,4,8,9),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n564 a H b c d e f (by linarith only [b,e,f,j,k,he]) j (by linarith only [c,d,e,f,k,he]) (by linarith only [c,g,k,he])
  · exact n591 a H b c d e f g j k (by linarith only [j,he])
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,f,k,he]
  · exact n564 a H b c d e f (by linarith only [c,j,he]) j (by linarith only [b,c,d,e,f,k,he]) (by linarith only [b,e,f,g,he])
  · linarith only [h0,d,e,f,g,k,he]
  · exact n564 a H b c d e f (by linarith only [b,f,j,he]) j (by linarith only [c,d,e,f,k,he]) (by linarith only [c,e,g,he])
  · exact n591 a H b c d e f g j k (by linarith only [e,j,k,he])
  · exact n564 a H b c d e f he j (by linarith only [b,c,d,e,f,j,k,he]) (by linarith only [b,c,e,f,g,he,j])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n589(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(0,4),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,4,5,6),(0,1,3,4),(3,4,5,6),(4,5,6,7),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n583 a H b c d e f g he (by linarith only [b,j,he])
  · exact n590 a H b c d e f g j he
  · exact n583 a H b c d e f g (by linarith only [b,f,j,he]) (by linarith only [f,he])
  · linarith only [h1,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h1,b,d,j,he]
  · exact n567 a H b c d e f (by linarith only [b,e,f,j,he]) j (by linarith only [e,g])
  · exact n567 a H b c d e f (by linarith only [c,he]) j (by linarith only [e,g])
  · exact n567 a H b c d e f (by linarith only [g,he]) j (by linarith only [e,g])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n593(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 3+a 7=a 4+a 6)(k :a 4+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(3,5),(3,6),(3,9),(4,5),(4,6),(4,7),(4,9),(5,6),(5,7),(5,8),(4,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(3,4,5,6),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(3,4,8,9),(4,5,6,7),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,8),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h5,c,e,f,j,k,he]
  · linarith only [h4,c,e,j,k,he]
  · linarith only [h8,h9,c,e,g,j,he]
  · linarith only [h8,h9,c,j,he]
  · linarith only [h8,c,e,j,he]
  · linarith only [h5,e,g,j,k,he]
  · exact n584 a H b c d e f g (by linarith only [c,d,e,f,g,j,k,he]) (by linarith only [c,d,e,j,k]) (by linarith only [b,c,d,f,g,he])
  · linarith only [h4,c,g,j,k,he]
  · linarith only [h4,c,g,j,k,he]
  · linarith only [h5,c,e,k,he]
  · linarith only [h8,h9,g,k,he]
  · linarith only [h5,e,g,k,he]
  · exact n584 a H b c d e f g (by linarith only [c,d,f,g,j,k,he]) (by linarith only [c,d,e,j,k]) (by linarith only [b,d,e,f,g,j,he])
  · linarith only [h8,h9,g,k,he]
  · linarith only [h5,k,he]
  · linarith only [h4,c,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n592(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,7),(2,8),(2,5),(3,5),(3,6),(3,7),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(6,7),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,7),(2,3,6,7),(2,5,6,7),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,7,8),(2,5,6,8),(2,5,7,8),(2,6,7,8),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(4,5,6,9),(4,5,7,9),(4,6,7,9),(4,5,6,10),(4,5,7,10),(4,6,7,10),(4,5,9,10),(5,6,7,9),(5,6,7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,b,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,e,j,he]
  · linarith only [h0,b,c,e,j,he]
  · exact n588 a H b c d e f g (by linarith only [b,c,d,e,j,he]) (by linarith only [c,e,j])
  · linarith only [h0,b,c,e,f,j,he]
  · linarith only [h4,h8,b,c,f,g,j,he]
  · linarith only [h4,j,he]
  · linarith only [h1,d,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,c,d,e,f,j,he]
  · exact n593 a H b c d e f g j he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,c,d,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,d,e,f,j,he]
  · linarith only [h6,c,g,he]
  · linarith only [h6,c,e,g,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n594(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,8),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · exact n585 a H b c d e f g he (by linarith only [c,e,j,he])
  · linarith only [h1,d,he]
  · exact n567 a H b c d e f (by linarith only [b,c,f,j,he]) he (by linarith only [e,g])
  · linarith only [h1,c,d,e,f,j,he]
  · exact n585 a H b c d e f g (by linarith only [c,d,e,f,j,he]) (by linarith only [d,f,j,he])
  · linarith only [h1,d,f,j,he]
  · exact n567 a H b c d e f (by linarith only [c,e,g,he,j]) (by linarith only [b,e,f,g,he]) (by linarith only [e,g])
  · exact n567 a H b c d e f he (by linarith only [b,c,f,j,he]) (by linarith only [e,g])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n596(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 4+a 8=a 6+a 7)(k :a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,7),(1,8),(0,4),(1,5),(2,6),(2,7),(2,8),(2,9),(2,5),(3,6),(3,7),(3,8),(3,9),(4,9),(5,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,6,7),(1,2,5,7),(1,3,6,7),(1,2,6,8),(1,2,7,8),(1,2,5,8),(1,3,6,8),(1,3,7,8),(0,1,3,4),(2,3,6,7),(2,3,6,8),(2,3,7,8),(2,3,6,9),(2,3,7,9),(2,3,8,9),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h5,c,e,j,k,he]
  · linarith only [h5,c,e,j,k,he]
  · exact n584 a H b c d e f g k (by linarith only [b,c,e,j,he]) (by linarith only [b,c,e,j,k,he])
  · linarith only [h8,h9,g,j,k,he]
  · linarith only [h5,j,k,he]
  · linarith only [h8,h9,e,g,j,k,he]
  · linarith only [h5,b,c,e,f,j,k,he]
  · exact n584 a H b c d e f g k (by linarith only [b,j,he]) (by linarith only [b,c,e,j,k,he])
  · linarith only [h0,d,f,k,he]
  · linarith only [h5,b,c,e,f,j,he]
  · linarith only [h8,h9,b,f,g,j,he]
  · linarith only [h5,b,f,j,he]
  · linarith only [h8,h9,b,f,g,j,he]
  · linarith only [h5,b,e,f,g,j,he]
  · exact n584 a H b c d e f g k (by linarith only [b,e,g,k,he]) (by linarith only [b,c,e,g,j,k,he])
  · linarith only [h5,c,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n597(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 4+a 8=a 6+a 7)(k :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,7),(2,8),(2,5),(2,6),(3,6),(3,7),(4,7),(5,6),(5,7),(5,8),(4,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,6,7),(2,5,6,7),(2,3,6,8),(2,3,7,8),(2,4,7,8),(2,5,6,8),(2,5,7,8),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n584 a H b c d e f g he (by linarith only [b,k,he]) (by linarith only [b,c,e,j,k,he])
  · linarith only [h1,d,he]
  · linarith only [h0,c,e,f,j,k,he]
  · linarith only [h3,c,e,j,k,he]
  · linarith only [h0,b,c,e,f,j,k,he]
  · linarith only [h0,f,j,k,he]
  · linarith only [h1,d,f,j,k,he]
  · exact n584 a H b c d e f g (by linarith only [b,c,d,e,j,k,he]) (by linarith only [c,d,e,j,k,he]) (by linarith only [d,j,he])
  · linarith only [h3,j,k,he]
  · linarith only [h1,b,c,d,e,j,k,he]
  · linarith only [h0,b,c,e,j,k,he]
  · linarith only [h0,b,c,e,f,j,k,he]
  · linarith only [h0,b,j,k,he]
  · linarith only [h0,c,f,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n595(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8)(j :a 4+a 8=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(4,7),(4,9),(5,7),(5,8),(4,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(4,5,7,9),(4,5,8,9),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n596 a H b c d e f g j he
  · linarith only [h1,d,he]
  · exact n597 a H b c d e f g j he
  · linarith only [h5,b,c,e,f,j,he]
  · linarith only [h5,b,c,e,f,j,he]
  · linarith only [h5,e,g,j,he]
  · exact n597 a H b c d e f g j (by linarith only [b,e,f,g,he])
  · linarith only [h5,j,he]
  · linarith only [h4,c,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n581(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,he]
  · linarith only [h0,d,f,he]
  · exact n582 a H b c d e f g he
  · exact n589 a H b c d e f g he
  · exact n592 a H b c d e f g he
  · exact n594 a H b c d e f g he
  · exact n595 a H b c d e f g he
  · exact n572 a H b c d e f (by linarith only [c,he]) (by linarith only [e,g])
  · exact n572 a H b c d e f (by linarith only [g,he]) (by linarith only [e,g])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n600(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 1+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,7),(0,3),(1,3),(0,5),(1,7),(0,4),(1,5),(2,7),(1,6),(2,6),(3,6),(3,7),(3,9),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(5,10),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,7),(0,1,5,7),(0,1,6,7),(0,2,6,7),(0,3,6,7),(0,4,5,7),(0,4,6,7),(0,5,6,7),(0,1,3,5),(1,2,6,7),(1,3,6,7),(1,4,5,7),(1,4,6,7),(1,5,6,7),(0,1,3,4),(2,3,6,7),(2,4,5,7),(2,4,6,7),(2,5,6,7),(1,4,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(3,7,8,9),(4,5,6,7),(5,7,8,9),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h6,b,j,k,he]
  · linarith only [h8,b,e,g,j,k,he]
  · linarith only [h8,h9,b,e,f,g,j,k,he]
  · linarith only [h8,h9,b,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h0,d,f,j,he]
  · linarith only [h8,b,e,f,g,k,he]
  · linarith only [h8,h9,b,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h0,d,f,j,he]
  · linarith only [h8,e,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h0,d,f,j,k,he]
  · linarith only [h0,d,f,k,he]
  · linarith only [h0,b,d,f,k,he]
  · linarith only [h8,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h6,b,c,d,f,g,j,k,he]
  · linarith only [h8,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,f,g,k,he]
  · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,f,g,k,he]
  · linarith only [h8,h9,b,d,f,g,j,k,he]
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,b,e,f,g,j,k,he]
  · linarith only [h6,e,g,he]
  · linarith only [h6,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

private def n602(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 2+a 7=a 3+a 6)(m :a 1+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,9,10,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j,m]
    · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n601(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,9),(4,7),(4,8),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,b,e,f,g,j,k,he]
  · exact n602 a H b c d e f g j k he
  · linarith only [h0,d,f,j,he]
  · linarith only [h8,e,g,k,he]
  · linarith only [h0,b,d,f,j,k,he]
  · exact n602 a H b c d e f g j k (by linarith only [e,g,j,k,he])
  · linarith only [h0,b,e,f,g,k,he]
  · linarith only [h0,b,e,f,g,k,he]
  · linarith only [h6,e,g,he]
  · linarith only [h6,e,g,he]
  · exact n602 a H b c d e f g j k (by linarith only [b,e,f,g,j,k,he])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n603(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(1,5),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(3,8),(4,8),(4,10),(2,8),(5,7),(5,8),(5,9),(5,10),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(3,5,7,8),(4,5,7,8),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,7,8,10),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,5,7,8),(5,7,8,9),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,h9,c,d,f,g,j,k,he]
  · linarith only [h8,b,c,d,g,k,he]
  · linarith only [h0,d,f,j,he]
  · linarith only [h8,h9,b,c,d,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,f,k,he]
  · linarith only [h0,d,j,k,he]
  · linarith only [h8,h9,c,d,f,j,k,he]
  · linarith only [h8,h9,c,d,f,j,k,he]
  · linarith only [h0,c,d,j,k,he]
  · linarith only [h0,c,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,b,f,k,he]
  · linarith only [h6,e,g,he]
  · linarith only [h6,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n604(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(1,5),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,10),(4,9),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(3,4,8,9),(3,7,8,9),(4,5,9,10),(4,6,9,10),(4,7,8,10),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,f,j,he]
  · linarith only [h6,b,e,f,g,k,he]
  · linarith only [h6,b,e,f,g,k,he]
  · exact n602 a H b c d e f g j he (by linarith only [e,g,j,k,he])
  · linarith only [h0,d,j,k,he]
  · linarith only [h8,h9,d,e,f,g,j,k,he]
  · exact n602 a H b c d e f g j (by linarith only [b,e,f,he]) (by linarith only [b,f,g,j,k,he])
  · linarith only [h4,g,k,he]
  · linarith only [h5,e,k,he]
  · linarith only [h8,h9,e,g,k,he]
  · linarith only [h6,e,g,he]
  · linarith only [h8,g,he]
  · linarith only [h6,g,he]
  · exact n602 a H b c d e f g j (by linarith only [b,f,k,he]) (by linarith only [b,e,f,g,j,k,he])
  · linarith only [h8,e,he]
  · exact hfalse

private def n606(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 6+a 9=a 7+a 8)(m :a 0+a 6=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h6.le
  apply terminal a ![0,2,4,6,10,12,14,15,16,17,18] (a 7-a 6) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale,e,g,j,k,m]
    · dsimp; linarith only [hz,hscale,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · right; exact pair_count ![0,2,4,6,10,12,14,15,16,17,18] [1,2,3,4,5,6,7,8,9,10,14,20,21,31,32,42,43,51,52,53,54,64,65,75,76,87] (by decide +kernel) (by decide +kernel)

private def n607(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 6+a 9=a 7+a 8)(m :a 3+a 9=a 4+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,10,12,14,16,18] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,j]
    · dsimp; linarith only [hz,hscale,b,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,f,j]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · right; exact pair_count ![0,1,2,3,5,6,10,12,14,16,18] [1,2,3,4,5,6,7,8,9,10,14,16,17,18,19,20,21,27,32,38,43,54,64,65,75,76] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private def n605(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4)(k :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(0,5),(1,6),(1,7),(0,4),(1,5),(2,6),(2,7),(2,8),(3,7),(3,8),(4,8),(4,9),(4,10),(3,9),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,6),(0,1,5,6),(0,1,3,5),(1,2,6,7),(0,1,3,4),(2,3,7,8),(4,5,9,10),(4,6,9,10),(3,4,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · exact n606 a H b c d e f g j k (by linarith only [j,he])
  · linarith only [h0,d,f,j,he]
  · exact n602 a H b c d e f g j (by linarith only [b,f,j,he]) (by linarith only [b,e,f,g,j,k,he])
  · linarith only [h0,d,f,j,he]
  · exact n602 a H b c d e f g j (by linarith only [c,e,he]) (by linarith only [b,c,e,f,g,j,k,he])
  · exact n602 a H b c d e f g j (by linarith only [b,e,f,he]) (by linarith only [b,e,f,g,j,k,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · exact n607 a H b c d e f g j k he
  · linarith only [h5,e,g,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n599(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n600 a H b c d e f g j (by linarith only [b,f,he])
  · linarith only [h0,d,f,j,he]
  · exact n601 a H b c d e f g j he
  · exact n603 a H b c d e f g j he
  · exact n604 a H b c d e f g j he
  · linarith only [h4,h9,e,g,he]
  · linarith only [h6,e,g,he]
  · linarith only [h8,g,he]
  · linarith only [h6,g,he]
  · exact n605 a H b c d e f g j he
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n608(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(1,3),(0,5),(0,6),(1,6),(0,4),(2,7),(2,6),(3,6),(3,7),(3,8),(3,9),(4,7),(5,6),(5,7),(5,8),(5,9),(5,10),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,7),(0,1,6,7),(0,2,6,7),(0,3,6,7),(0,5,6,7),(0,1,3,5),(0,1,3,6),(0,1,3,4),(2,3,6,7),(2,5,6,7),(3,5,6,7),(3,4,7,8),(3,5,6,8),(3,5,7,8),(3,4,7,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(3,7,8,9),(4,5,6,7),(5,7,8,9),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h3,h4,h9,b,e,j,he]
  · linarith only [h8,b,e,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,h8,d,e,g,j,he]
  · linarith only [h3,h8,h9,b,d,e,f,g,j,he]
  · linarith only [h3,f,he]
  · linarith only [h3,h4,b,j,he]
  · linarith only [h1,d,he]
  · linarith only [h8,e,g,j,he]
  · linarith only [h3,h4,h8,e,g,j,he]
  · linarith only [h3,h8,b,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,h8,b,c,f,g,j,he]
  · linarith only [h1,b,c,d,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,b,c,f,g,j,he]
  · linarith only [h3,h9,b,f,g,j,he]
  · linarith only [h3,h4,h9,e,g,he]
  · linarith only [h8,b,e,f,g,j,he]
  · linarith only [h6,e,g,he]
  · linarith only [h6,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n609(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(4,7),(4,8),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,6),(1,2,5,6),(1,3,5,6),(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,5,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,7,8,10),(5,7,8,9),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h4,h8,d,e,f,g,j,he]
  · linarith only [h4,h8,d,e,f,g,j,he]
  · linarith only [h8,b,d,e,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,b,f,j,he]
  · linarith only [h4,j,he]
  · linarith only [h1,d,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,c,d,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,d,e,f,j,he]
  · linarith only [h4,h9,e,g,he]
  · linarith only [h6,e,g,he]
  · linarith only [h6,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

private def n612(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 4+a 9=a 5+a 8)(k :a 2+a 7=a 3+a 6)(m :a 3+a 9=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,8,10,11,12,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n611(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 4+a 9=a 5+a 8)(k :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,4,6,9),(3,4,7,9),(3,4,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n602 a H b c d e f g he k (by linarith only [e,g,j,k,he])
  · linarith only [h1,d,he]
  · linarith only [h6,b,e,f,g,j,he]
  · linarith only [h1,b,d,k,he]
  · exact n602 a H b c d e f g (by linarith only [b,c,d,e,f,k,he]) k (by linarith only [b,c,d,f,g,j,k,he])
  · linarith only [h1,b,c,d,e,k,he]
  · exact n612 a H b c d e f g j k he
  · exact n602 a H b c d e f g (by linarith only [b,c,d,e,j,k,he]) k (by linarith only [b,c,d,g,he])
  · linarith only [h1,d,f,j,he]
  · linarith only [h0,f,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n610(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 4+a 9=a 5+a 8) : False := by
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
private def n614(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 6+a 9=a 7+a 8)(k :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(1,3),(0,5),(0,6),(1,6),(0,4),(2,7),(2,6),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,7),(0,1,6,7),(0,2,6,7),(0,3,6,7),(0,4,6,7),(0,1,3,5),(0,1,3,6),(0,1,3,4),(2,3,6,7),(2,4,6,7),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h3,h9,e,f,g,j,he]
  · linarith only [h0,b,e,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,d,g,j,k,he]
  · linarith only [h3,h9,d,g,j,k,he]
  · linarith only [h3,f,he]
  · linarith only [h3,h9,e,f,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,b,e,g,j,k,he]
  · linarith only [h3,h9,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,e,f,g,j,k,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n615(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 6+a 9=a 7+a 8)(k :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(1,6),(3,7),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,5,6,7),(1,2,4,6),(1,2,5,6),(1,3,5,6),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h0,b,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,b,d,e,g,j,k,he]
  · linarith only [h4,k,he]
  · linarith only [h1,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,c,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n613(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8)(j :a 6+a 9=a 7+a 8) : False := by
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
private def n598(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 8) : False := by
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
private def n617(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,5),(1,6),(0,4),(2,7),(2,8),(2,6),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,8),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(2,4,6,7),(2,3,6,8),(2,3,7,8),(2,4,6,8),(2,4,7,8),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,8,9),(3,6,8,9),(3,7,8,9),(4,5,8,9),(4,6,8,9),(4,7,8,9),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,7,8,10),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h8,h9,c,e,g,j,he]
  · linarith only [h3,h8,h9,c,e,g,j,he]
  · linarith only [h8,e,g,j,he]
  · linarith only [h8,h9,g,j,he]
  · linarith only [h3,h8,e,g,j,he]
  · linarith only [h3,h8,h9,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,e,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,h9,b,c,f,g,j,he]
  · linarith only [h3,h4,h9,c,g,he]
  · linarith only [h3,h4,h9,c,e,g,he]
  · linarith only [h6,b,c,e,f,g,j,he]
  · linarith only [h8,h9,b,c,f,g,j,he]
  · linarith only [h8,h9,b,c,e,f,g,j,he]
  · linarith only [h6,b,c,e,f,g,j,he]
  · linarith only [h8,h9,b,c,f,g,j,he]
  · linarith only [h8,h9,b,c,f,g,j,he]
  · linarith only [h8,h9,b,c,e,f,g,j,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n618(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,6),(0,4),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,8),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,4,5,6),(0,1,3,4),(2,3,5,6),(2,4,5,6),(2,3,5,7),(2,3,6,7),(2,4,5,7),(2,4,6,7),(2,5,6,7),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,7,8,10),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h4,h8,h9,c,d,e,f,g,j,he]
  · linarith only [h4,h8,h9,c,d,e,f,g,j,he]
  · linarith only [h8,h9,b,c,d,e,g,j,he]
  · linarith only [h8,b,c,d,e,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,j,he]
  · linarith only [h0,b,f,j,he]
  · linarith only [h8,h9,c,e,g,j,he]
  · linarith only [h1,d,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,c,d,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,d,e,f,j,he]
  · linarith only [h4,h9,c,g,he]
  · linarith only [h4,h9,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

private def n621(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 4+a 9=a 5+a 8)(k :a 4+a 10=a 5+a 9)(m :a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,9,10,11,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,m]
    · dsimp; linarith only [hz,hscale,b,f,m]
    · dsimp; linarith only [hz,hscale,b,d,f,m]
    · dsimp; linarith only [hz,hscale,b,d,f,m]
    · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n620(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 4+a 9=a 5+a 8)(k :a 4+a 10=a 5+a 9) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n621 a H b c d e f g j k he
  · linarith only [h1,d,he]
  · linarith only [h6,b,c,e,f,g,j,he]
  · linarith only [h1,d,e,f,k,he]
  · exact n621 a H b c d e f g j k (by linarith only [c,d,e,f,k,he])
  · linarith only [h1,c,d,f,k,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h4,c,g,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n619(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,10),(4,9),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(3,4,8,9),(3,6,8,9),(3,7,8,9),(4,5,9,10),(4,6,8,10),(4,6,9,10),(4,7,8,10),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h6,b,c,e,f,g,j,he]
  · linarith only [h1,d,f,j,he]
  · linarith only [h3,h4,h9,c,g,he]
  · linarith only [h3,h4,h9,c,e,g,he]
  · exact n620 a H b c d e f g j he
  · linarith only [h8,h9,c,g,j,he]
  · linarith only [h8,h9,c,g,j,he]
  · linarith only [h5,e,j,he]
  · linarith only [h5,j,he]
  · linarith only [h8,h9,c,e,g,j,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,h9,c,g,he]
  · linarith only [h6,c,e,g,he]
  · exact n620 a H b c d e f g j (by linarith only [e,j,he])
  · linarith only [h8,e,he]
  · exact hfalse

private def n624(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8)(k :a 1+a 5=a 2+a 4)(m :a 1+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h6.le
  apply terminal a ![0,3,6,9,15,18,21,22,23,24,25] (a 7-a 6) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale,b,c,e,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · right; exact pair_count ![0,3,6,9,15,18,21,22,23,24,25] [1,2,3,4,5,6,7,8,9,10,14,19,20,21,30,31,32,41,42,43,50,51,52,53,54,63] (by decide +kernel) (by decide +kernel)

private def n625(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8)(k :a 1+a 5=a 2+a 4)(m :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,12,14,16,18,20] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,f,k]
    · dsimp; linarith only [hz,hscale,b,f,k]
    · dsimp; linarith only [hz,hscale,b,d,f,k]
    · dsimp; linarith only [hz,hscale,b,d,f,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · right; exact pair_count ![0,1,2,3,5,6,12,14,16,18,20] [1,2,3,4,5,6,7,8,9,10,14,16,17,18,19,20,21,27,32,38,43,49,54,64,65,74] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private def n623(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8)(k :a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n624 a H b c d e f g j k (by linarith only [b,f,he])
  · linarith only [h0,d,f,k,he]
  · exact n621 a H b c d e f g (by linarith only [b,f,j,he]) (by linarith only [b,e,f,he]) k
  · exact n625 a H b c d e f g j k he
  · exact n621 a H b c d e f g he (by linarith only [e,j,he]) k
  · linarith only [h4,h8,c,e,g,j,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h5,c,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n626(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8)(k :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,5),(1,6),(0,4),(2,7),(2,8),(2,6),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(2,4,6,7),(2,3,6,8),(2,3,7,8),(2,4,6,8),(2,4,7,8),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,5,8,9),(3,6,8,9),(4,5,8,9),(4,6,8,9),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,6,9,10),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,b,c,e,g,j,k,he]
  · linarith only [h3,h9,c,g,j,k,he]
  · linarith only [h0,b,c,e,g,j,k,he]
  · linarith only [h0,b,c,e,g,j,k,he]
  · linarith only [h3,h9,g,j,k,he]
  · linarith only [h3,h9,e,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,e,g,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,h9,b,c,f,g,k,he]
  · linarith only [h3,h4,h8,c,e,g,j,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h5,c,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n627(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8)(k :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,4),(1,6),(0,4),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(2,3,5,7),(2,3,6,7),(2,4,5,7),(2,4,6,7),(2,5,6,7),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,6,8,9),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,6,9,10),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h4,h8,c,d,e,f,g,j,k,he]
  · linarith only [h3,b,c,d,e,g,j,k,he]
  · linarith only [h3,b,c,d,e,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,k,he]
  · linarith only [h0,b,f,k,he]
  · linarith only [h3,c,e,g,j,k,he]
  · linarith only [h1,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,c,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,f,j,k,he]
  · linarith only [h4,h8,c,e,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h4,h8,c,e,g,j,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h5,c,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n622(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n623 a H b c d e f g j he
  · linarith only [h1,d,he]
  · exact n626 a H b c d e f g j he
  · exact n627 a H b c d e f g j he
  · exact n620 a H b c d e f g he (by linarith only [e,j,he])
  · linarith only [h4,h8,c,e,g,j,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h5,c,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n616(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4)(g :a 5+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(3,4,6,7),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · exact n617 a H b c d e f g he
  · exact n618 a H b c d e f g he
  · exact n619 a H b c d e f g he
  · linarith only [h4,h9,c,g,he]
  · linarith only [h4,h9,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,h9,c,g,he]
  · linarith only [h6,c,e,g,he]
  · exact n622 a H b c d e f g he
  · linarith only [h8,e,he]
  · exact hfalse

private def n544(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := generation_right a hgr
  clear hg hb
  rcases h with he | he | he | he | he | he
  · exact n616 a H b c d e f he
  · exact n598 a H b c d e f he
  · exact n545 a H b c d e f he
  · exact n581 a H b c d e f he
  · linarith only [h5,e,he]
  · linarith only [h5,h6,c,he]

private def n632(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 3+a 7=a 4+a 5)(m :a 4+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,7,8,9,10,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
  · left; decide +kernel

private def n633(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 3+a 7=a 4+a 5)(m :a 4+a 10=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,7,8,9,10,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

private def n634(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 3+a 7=a 4+a 5)(m :a 4+a 10=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,7,8,9,10,13,14] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n631(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 3+a 7=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(1,5),(2,6),(3,6),(3,7),(4,6),(4,7),(4,10),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(1,2,4,5),(3,4,6,7),(4,5,7,10),(4,5,9,10),(4,5,8,10),(4,6,8,10),(4,6,9,10),(4,7,8,10),(4,7,9,10),(4,5,7,8),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,f,he]
  · linarith only [h3,e,g,k,he]
  · linarith only [h8,c,d,e,f,g,k,he]
  · linarith only [h3,d,e,f,g,k,he]
  · exact n632 a H b c d e f g j k (by linarith only [c,g,he])
  · exact n633 a H b c d e f g j k he
  · linarith only [h3,d,f,g,he]
  · exact n634 a H b c d e f g j k he
  · linarith only [h3,d,e,f,g,k,he]
  · linarith only [h3,c,d,e,f,g,k,he]
  · exact n632 a H b c d e f g j k (by linarith only [c,d,e,f,g,k,he])
  · exact n633 a H b c d e f g j k (by linarith only [d,f,g,k,he])
  · exact n632 a H b c d e f g j k (by linarith only [c,d,f,g,k,he])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n635(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(1,2,4,5),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · exact n632 a H b c d e f g j (by linarith only [b,d,e,g,j,he]) (by linarith only [b,c,e,f,g,j,k,he])
  · linarith only [h0,f,he]
  · linarith only [h0,d,e,g,j,he]
  · exact n632 a H b c d e f g j (by linarith only [c,g,he]) (by linarith only [d,f,g,k,he])
  · linarith only [h0,c,d,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,f,g,j,he]
  · exact n632 a H b c d e f g j (by linarith only [c,d,f,g,k,he]) (by linarith only [g,he])
  · linarith only [h0,e,f,g,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n630(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(1,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(1,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,f,he]
  · linarith only [h0,d,j,he]
  · exact n631 a H b c d e f g j he
  · linarith only [h0,d,e,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,e,f,g,j,he]
  · exact n631 a H b c d e f g j (by linarith only [c,d,f,g,he])
  · linarith only [h0,c,f,g,j,he]
  · exact n635 a H b c d e f g j he
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n637(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6)(k :a 2+a 9=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(1,5),(1,6),(3,9),(1,7),(3,7),(4,9),(3,8),(4,8),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,7,8),(1,2,5,6),(3,4,8,9),(3,5,8,9),(3,6,8,9),(3,7,8,9),(1,2,5,7),(1,2,6,7),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,f,he]
  · linarith only [h1,b,c,d,e,j,he]
  · linarith only [h0,d,e,g,j,he]
  · linarith only [h1,b,c,d,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,d,j,he]
  · linarith only [h1,b,c,d,e,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,f,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n636(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(0,5),(0,6),(2,6),(2,7),(2,8),(2,9),(2,10),(1,5),(1,6),(3,9),(1,7),(1,8),(3,10),(3,8),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,1,3,6),(0,1,4,6),(0,1,5,6),(2,3,8,9),(2,3,9,10),(2,3,8,10),(1,2,6,7),(1,2,6,8),(1,2,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,d,e,g,j,he]
  · exact n637 a H b c d e f g j (by linarith only [c,d,e,f,j,he])
  · linarith only [h1,b,d,e,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,d,j,he]
  · linarith only [h2,h3,b,c,d,e,j,he]
  · linarith only [h0,c,d,e,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n639(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 0+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(1,5),(2,6),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,4,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · exact n632 a H b c d e f g he (by linarith only [b,d,e,f,g,k,he]) (by linarith only [b,c,f,g,j,k,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,f,he]
  · linarith only [h4,d,k,he]
  · linarith only [h1,b,d,f,k,he]
  · exact n632 a H b c d e f g (by linarith only [b,d,e,f,g,k,he]) he (by linarith only [c,d,e,f,g,j,he])
  · linarith only [h1,b,d,e,f,g,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,e,f,g,k,he]
  · exact n632 a H b c d e f g (by linarith only [b,c,e,f,g,k,he]) (by linarith only [c,d,f,g,he]) (by linarith only [e,j,he])
  · linarith only [h1,b,c,f,g,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n640(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8)(k :a 3+a 9=a 4+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(0,5),(0,6),(2,6),(2,7),(2,8),(2,9),(2,10),(1,5),(1,6),(1,7),(1,8),(3,8),(3,9),(3,10),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,1,3,6),(0,1,4,6),(0,1,5,6),(2,3,8,9),(2,3,8,10),(2,3,9,10),(1,2,6,7),(1,2,6,8),(1,2,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,j,k,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,g,j,k,he]
  · linarith only [h0,d,e,g,j,k,he]
  · linarith only [h2,h3,b,c,d,e,g,j,k,he]
  · linarith only [h0,c,d,g,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n638(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(1,4),(1,6),(1,7),(0,4),(0,5),(2,6),(2,7),(2,8),(1,5),(3,7),(3,8),(4,8),(4,9),(4,10),(3,9),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,6),(0,1,4,6),(0,1,5,6),(1,2,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,7,8),(4,5,9,10),(3,4,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · exact n639 a H b c d e f g j (by linarith only [b,f,he])
  · exact n635 a H b c d e f g (by linarith only [e,g,he]) (by linarith only [e,g,j])
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · exact n639 a H b c d e f g j (by linarith only [c,f,g,he])
  · exact n640 a H b c d e f g j (by linarith only [d,f,g,j,he])
  · exact n640 a H b c d e f g j he
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n642(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 7+a 8)(k :a 1+a 6=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(1,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,8),(6,9),(5,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(1,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,f,he]
  · linarith only [h0,d,k,he]
  · exact n633 a H b c d e f g k he (by linarith only [d,f,g,j,he])
  · linarith only [h0,d,e,g,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,e,f,g,k,he]
  · exact n633 a H b c d e f g k (by linarith only [c,d,f,g,he]) (by linarith only [c,j,he])
  · linarith only [h0,c,f,g,k,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n643(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 7+a 8)(k :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(1,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,8),(6,9),(5,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(1,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,f,he]
  · linarith only [h1,b,d,e,g,k,he]
  · exact n633 a H b c d e f g (by linarith only [b,d,k,he]) he (by linarith only [d,f,g,j,he])
  · linarith only [h1,b,d,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,f,k,he]
  · exact n633 a H b c d e f g (by linarith only [b,c,f,g,k,he]) (by linarith only [c,d,f,g,he]) (by linarith only [c,j,he])
  · linarith only [h1,b,c,e,f,k,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n644(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 7+a 8)(k :a 2+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,5),(2,5),(2,9),(1,5),(0,6),(3,6),(3,7),(3,8),(3,9),(3,10),(2,6),(2,7),(2,8),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(6,8),(5,10),(5,9),(6,10),(7,10),(8,10),(9,10)]
    [(2,3,6,9),(2,3,7,9),(2,3,8,9),(2,4,8,9),(2,5,6,9),(2,5,7,9),(2,5,8,9),(2,6,8,9),(0,2,5,6),(0,1,5,6),(3,5,6,7),(3,5,6,8),(3,5,7,8),(3,4,8,9),(3,5,6,9),(3,5,7,9),(3,5,8,9),(3,6,8,9),(3,4,8,10),(3,4,9,10),(3,5,6,10),(3,5,7,10),(3,5,8,10),(3,6,8,10),(3,5,9,10),(2,3,6,7),(2,5,6,7),(2,3,6,8),(2,3,7,8),(2,5,6,8),(2,5,7,8),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,6,8,9),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,6,8,10),(4,5,9,10),(5,6,8,10),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h4,h5,h8,c,d,f,g,k,he]
  · linarith only [h4,h8,c,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h5,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,g,j,k,he]
  · linarith only [h4,j,k,he]
  · linarith only [h0,b,d,e,g,k,he]
  · linarith only [h3,b,e,g,k,he]
  · linarith only [h1,b,f,k,he]
  · linarith only [h0,b,c,d,e,f,k,he]
  · linarith only [h1,b,c,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,g,j,k,he]
  · linarith only [h1,b,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,e,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,j,k,he]
  · linarith only [h1,b,e,f,k,he]
  · linarith only [h3,k,he]
  · linarith only [h4,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,c,e,k,he]
  · linarith only [h0,b,c,d,e,f,k,he]
  · linarith only [h4,c,e,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,k,he]
  · linarith only [h5,e,g,j,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n645(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 7+a 8)(k :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,9),(0,3),(1,3),(1,4),(0,4),(0,5),(0,6),(0,7),(2,7),(2,8),(2,9),(2,10),(1,5),(1,6),(1,7),(1,8),(3,8),(1,9),(3,9),(3,10),(5,10),(4,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,9),(0,1,4,9),(0,2,7,9),(0,2,8,9),(0,1,5,9),(0,1,6,9),(0,1,7,9),(0,1,8,9),(0,3,8,9),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,1,3,6),(0,1,4,6),(0,1,5,6),(0,1,3,7),(0,1,4,7),(0,1,5,7),(0,1,6,7),(2,3,8,9),(2,3,8,10),(2,3,9,10),(1,2,7,8),(1,2,7,9),(1,2,8,9),(1,3,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,c,d,e,g,j,k,he]
  · linarith only [h3,d,e,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,e,g,j,k,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,e,g,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,e,k,he]
  · linarith only [h0,c,d,e,k,he]
  · linarith only [h2,h3,h9,b,c,d,e,g,j,k,he]
  · linarith only [h2,h3,b,d,e,g,j,k,he]
  · linarith only [h3,b,d,e,g,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n641(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9)(j :a 5+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(6,8),(6,9),(5,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,6,7),(2,4,6,7),(3,4,6,7),(4,5,7,8),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n642 a H b c d e f g j he
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · exact n643 a H b c d e f g j he
  · exact n644 a H b c d e f g j he
  · exact n645 a H b c d e f g j he
  · exact n645 a H b c d e f g j (by linarith only [c,d,e,f,he])
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n629(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 9) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(1,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(3,4,6,7),(4,5,7,8),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n630 a H b c d e f g he
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,he]
  · linarith only [h1,f,he]
  · exact n636 a H b c d e f g he
  · exact n636 a H b c d e f g (by linarith only [c,d,e,f,he])
  · exact n638 a H b c d e f g he
  · exact n641 a H b c d e f g he
  · exact n638 a H b c d e f g (by linarith only [e,g,he])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n648(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 7+a 8)(j :a 0+a 6=a 3+a 4)(k :a 1+a 6=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(1,3),(1,4),(1,7),(0,4),(0,5),(1,6),(2,7),(1,5),(3,7),(3,8),(3,9),(2,8),(4,8),(4,9),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,7),(0,1,4,7),(0,1,6,7),(0,1,5,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(3,4,8,9),(3,5,8,9),(2,3,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h8,h9,b,d,e,f,g,j,k,he]
  · linarith only [h8,h9,e,f,g,k,he]
  · exact n632 a H b c d e f (by linarith only [b,e,f,j,he]) k (by linarith only [d,k,he]) (by linarith only [b,c,e,g,j,k,he])
  · linarith only [h6,b,f,j,he]
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,b,j,k,he]
  · linarith only [h0,d,e,g,k,he]
  · linarith only [h0,b,d,e,g,j,k,he]
  · exact n632 a H b c d e f (by linarith only [c,f,j,he]) k (by linarith only [b,c,d,e,k,he]) (by linarith only [b,c,e,g,j,k,he])
  · linarith only [h0,e,f,g,k,he]
  · exact n632 a H b c d e f he k (by linarith only [b,d,e,f,j,k,he]) (by linarith only [b,c,e,f,g,j,k,he])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n647(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 7+a 8)(j :a 0+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,7),(1,5),(2,6),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,6,7),(3,4,8,9),(3,5,8,9),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · exact n648 a H b c d e f g j he
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · exact n639 a H b c d e f (by linarith only [e,f,j,he]) (by linarith only [e,g]) j
  · linarith only [h1,b,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,e,f,g,j,he]
  · exact n639 a H b c d e f he (by linarith only [e,g]) j
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n650(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 7=a 2+a 6)(k :a 4+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(1,2,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · exact n632 a H b c d e f (by linarith only [b,c,f,j,k,he]) (by linarith only [b,c,e,f,j,k,he]) (by linarith only [b,d,j,he]) (by linarith only [g,k])
  · linarith only [h0,f,he]
  · linarith only [h3,c,d,e,f,k,he]
  · linarith only [h3,c,d,e,f,k,he]
  · linarith only [h4,c,e,k,he]
  · exact n632 a H b c d e f (by linarith only [c,he]) (by linarith only [c,e,j,he]) (by linarith only [d,f,k,he]) (by linarith only [g,k])
  · exact n632 a H b c d e f (by linarith only [g,he]) (by linarith only [e,g,j,he]) (by linarith only [c,d,f,g,k,he]) (by linarith only [g,k])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n649(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 7=a 2+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,6),(3,7),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(1,2,3,4),(2,3,4,5),(2,3,4,6),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,he]
  · linarith only [h1,b,f,he]
  · linarith only [h8,h9,b,f,g,j,he]
  · linarith only [h0,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,f,j,he]
  · exact n650 a H b c d e f g j he
  · linarith only [h0,c,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · exact n635 a H b c d e f (by linarith only [c,he]) (by linarith only [c,e,j,he]) (by linarith only [c,g,he])
  · exact n635 a H b c d e f (by linarith only [g,he]) (by linarith only [e,g,j,he]) he
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n651(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 7+a 8)(j :a 2+a 8=a 3+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,6),(1,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8),(5,6,7,9),(5,6,7,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · linarith only [h1,b,c,d,e,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,e,f,j,he]
  · exact n650 a H b c d e f g (by linarith only [b,f,j,he]) he
  · linarith only [h1,b,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · exact n639 a H b c d e f (by linarith only [c,he]) (by linarith only [e,g]) (by linarith only [f,j,he])
  · linarith only [h6,c,g,he]
  · linarith only [h6,c,e,g,he]
  · exact n639 a H b c d e f he (by linarith only [e,g]) (by linarith only [c,f,j,he])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n653(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 7+a 8)(j :a 4+a 9=a 5+a 8)(k :a 1+a 7=a 2+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(1,2,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,d,he]
  · linarith only [h1,b,f,he]
  · linarith only [h8,h9,b,f,g,k,he]
  · linarith only [h1,b,e,f,g,j,he]
  · linarith only [h0,d,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,f,k,he]
  · linarith only [h0,c,f,g,j,k,he]
  · linarith only [h0,f,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n654(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 7+a 8)(j :a 4+a 9=a 5+a 8)(k :a 2+a 8=a 3+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(1,5),(3,5),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(1,2,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h1,b,e,f,g,j,he]
  · linarith only [h0,f,he]
  · linarith only [h1,b,c,d,e,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,e,f,k,he]
  · linarith only [h1,b,e,f,g,j,k,he]
  · linarith only [h1,b,c,e,f,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n652(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 7+a 8)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,7),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,9),(1,5),(1,6),(3,7),(3,8),(3,9),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,7),(1,2,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,7,8),(2,3,7,9),(2,3,8,9),(1,2,5,6),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · exact n653 a H b c d e f g j he
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · exact n654 a H b c d e f g j he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,f,j,he]
  · linarith only [h0,e,f,g,j,he]
  · exact n640 a H b c d e f he (by linarith only [e,g]) (by linarith only [d,f,j])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n646(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(1,4),(1,6),(1,7),(0,4),(0,5),(2,6),(2,7),(2,8),(1,5),(3,7),(3,8),(4,8),(4,9),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,6),(0,1,4,6),(0,1,5,6),(1,2,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,he]
  · exact n647 a H b c d e f g (by linarith only [b,f,he])
  · exact n649 a H b c d e f g he
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,he]
  · linarith only [h1,f,he]
  · exact n651 a H b c d e f g he
  · exact n652 a H b c d e f g he
  · exact n638 a H b c d e f he (by linarith only [e,g])
  · exact hfalse

private def n658(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 2+a 7=a 3+a 6)(k :a 6+a 9=a 7+a 8)(m :a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,7,9,10,11,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,b,c,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

set_option maxHeartbeats 1000000 in
private def n657(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 2+a 7=a 3+a 6)(k :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(1,2,4,5),(3,4,6,7),(4,5,7,8),(4,5,7,9),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,b,e,g,j,k,he]
  · linarith only [h0,f,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h1,b,c,e,f,j,he]
  · exact n658 a H b c d e f g j k he
  · linarith only [h1,b,f,j,k,he]
  · linarith only [h5,e,g,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n656(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(1,2,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h8,e,g,j,he]
  · linarith only [h0,f,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,f,j,he]
  · linarith only [h8,c,g,he]
  · exact n657 a H b c d e f g j he
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n659(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,10),(1,5),(3,5),(1,7),(3,9),(3,7),(3,10),(3,8),(4,10),(5,10),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,5,6),(2,3,5,7),(2,3,5,8),(2,3,7,8),(2,3,5,10),(2,3,9,10),(2,3,7,10),(2,3,8,10),(2,7,8,10),(1,2,5,7),(1,2,6,7),(1,3,5,7),(3,7,8,9),(3,7,8,10),(4,7,8,10),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,b,c,d,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h2,h3,h4,h9,e,g,he]
  · linarith only [h2,h3,h8,b,c,d,e,g,j,he]
  · linarith only [h0,c,d,e,j,he]
  · linarith only [h5,b,c,d,e,j,he]
  · linarith only [h3,c,d,e,f,g,j,he]
  · linarith only [h3,c,d,e,f,g,j,he]
  · linarith only [h3,c,d,e,f,g,j,he]
  · linarith only [h6,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n661(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 4+a 9=a 5+a 8)(k :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(1,5),(3,5),(1,7),(1,6),(3,7),(3,8),(3,9),(3,10),(4,10),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,5,6),(2,3,5,7),(2,3,5,8),(2,3,7,8),(2,3,5,9),(2,3,7,9),(2,3,8,9),(2,3,5,10),(2,3,7,10),(2,3,8,10),(2,3,9,10),(2,6,9,10),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,2,5,6),(1,3,5,6),(3,6,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,f,j,k,he]
  · linarith only [h6,b,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h6,b,e,f,g,j,he]
  · linarith only [h3,d,f,g,j,he]
  · linarith only [h4,g,j,he]
  · linarith only [h5,e,g,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n660(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(2,4),(2,5),(2,6),(2,7),(2,9),(1,5),(3,5),(3,7),(3,8),(4,8),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(1,2,4,6),(1,2,5,6),(1,3,5,6),(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,5,9),(2,3,7,9),(2,3,8,9),(2,4,8,9),(2,5,8,9),(2,6,8,9),(2,7,8,9),(1,2,4,5),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h2,h3,h9,b,d,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h6,b,e,f,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,f,j,he]
  · linarith only [h0,b,d,f,j,he]
  · linarith only [h2,h3,j,he]
  · linarith only [h2,h3,h4,h9,g,he]
  · linarith only [h2,h3,h4,h9,e,g,he]
  · linarith only [h0,f,he]
  · linarith only [h6,e,g,he]
  · linarith only [h6,e,g,he]
  · exact n661 a H b c d e f g j he
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n663(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 6+a 9=a 7+a 8)(k :a 1+a 6=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,7),(0,4),(0,5),(1,6),(2,6),(1,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,6,7),(1,3,6,7),(1,4,6,7),(1,5,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(3,4,6,7),(3,5,6,7),(3,4,6,8),(3,4,7,8),(3,5,6,8),(3,5,7,8),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,e,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,d,he]
  · linarith only [h4,h8,d,e,g,j,k,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,d,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n662(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8)(j :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,6,7),(3,4,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · exact n663 a H b c d e f g j he
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · exact n657 a H b c d e f g he j
  · exact n661 a H b c d e f g (by linarith only [c,d,e,f,j,he]) j
  · exact n661 a H b c d e f g he j
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n655(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(1,2,4,5),(3,4,7,8),(4,5,8,9),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · exact n656 a H b c d e f g he
  · linarith only [h0,f,he]
  · exact n659 a H b c d e f g he
  · exact n660 a H b c d e f g he
  · linarith only [h4,h9,e,g,he]
  · linarith only [h6,e,g,he]
  · linarith only [h8,g,he]
  · linarith only [h6,g,he]
  · exact n662 a H b c d e f g he
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n665(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 7)(j :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,10),(1,5),(3,5),(1,7),(3,9),(4,5),(3,7),(3,10),(3,8),(4,10),(5,10),(6,8),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(1,4,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,5,6),(2,4,5,6),(2,3,5,7),(2,4,5,7),(2,3,5,8),(2,4,5,8),(2,3,7,8),(2,3,5,10),(2,3,9,10),(2,4,5,10),(2,3,7,10),(2,3,8,10),(2,6,8,10),(2,7,8,10),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,4,5,7),(3,4,5,9),(3,6,8,9),(3,7,8,9),(3,4,5,7),(3,4,5,10),(3,6,8,10),(3,7,8,10),(3,4,5,8),(4,6,8,10),(4,7,8,10),(5,6,8,10),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h2,h3,h8,b,c,d,g,j,he]
  · linarith only [h8,h9,b,d,g,j,he]
  · linarith only [h8,b,c,d,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h2,h3,h4,h9,c,g,he]
  · linarith only [h2,h3,h4,h9,c,e,g,he]
  · linarith only [h2,h3,h4,h8,b,c,d,e,f,g,j,he]
  · linarith only [h0,c,d,e,j,he]
  · linarith only [h5,b,c,d,e,j,he]
  · linarith only [h8,h9,b,c,d,e,g,j,he]
  · linarith only [h8,h9,c,e,g,j,he]
  · linarith only [h3,c,d,f,g,j,he]
  · linarith only [h3,c,d,e,f,g,j,he]
  · linarith only [h5,c,e,j,he]
  · linarith only [h5,c,e,g,j,he]
  · linarith only [h3,d,f,g,j,he]
  · linarith only [h3,c,d,e,f,g,j,he]
  · linarith only [h8,h9,c,e,g,j,he]
  · linarith only [h3,d,f,g,j,he]
  · linarith only [h3,c,d,e,f,g,j,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n666(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 7)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(2,7),(2,9),(1,5),(3,5),(3,7),(3,8),(4,8),(5,8),(5,9),(5,10),(6,8),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,5,6),(2,3,5,7),(2,3,5,9),(2,3,7,9),(2,3,8,9),(2,4,8,9),(2,5,8,9),(2,6,8,9),(2,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h6,b,c,e,f,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,f,j,he]
  · linarith only [h0,b,d,f,j,he]
  · linarith only [h2,h3,j,he]
  · linarith only [h2,h3,h4,h9,c,g,he]
  · linarith only [h2,h3,h4,h9,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n668(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8)(k :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,5,6),(1,2,4,5),(3,4,6,7),(4,5,7,8),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,b,c,e,g,j,k,he]
  · linarith only [h0,f,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h1,b,c,e,f,k,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h5,c,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n669(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8)(k :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,4),(1,6),(0,4),(0,5),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(1,5),(3,5),(1,7),(4,5),(3,7),(3,8),(4,8),(4,9),(4,10),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,5,6),(1,3,5,6),(1,4,5,6),(0,1,4,5),(2,3,5,6),(2,4,5,6),(2,3,5,7),(2,4,5,7),(2,3,5,8),(2,4,5,8),(2,3,7,8),(2,3,5,9),(2,4,5,9),(2,3,7,9),(2,3,8,9),(2,4,8,9),(2,6,8,9),(2,3,5,10),(2,4,5,10),(2,3,7,10),(2,3,8,10),(2,4,8,10),(2,4,9,10),(2,6,8,10),(2,6,9,10),(1,2,5,7),(1,2,6,7),(1,3,5,7),(1,4,5,7),(3,4,5,7),(3,4,5,8),(4,6,8,9),(4,6,8,10),(4,6,9,10),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h2,h3,h9,b,c,d,e,g,j,k,he]
  · linarith only [h3,b,c,d,e,g,j,k,he]
  · linarith only [h3,b,c,d,e,g,j,k,he]
  · linarith only [h1,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,j,k,he]
  · linarith only [h0,b,c,e,j,k,he]
  · linarith only [h2,h3,h4,h8,c,e,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,j,k,he]
  · linarith only [h0,b,c,k,he]
  · linarith only [h2,h3,h9,c,d,f,g,k,he]
  · linarith only [h2,h3,h4,h8,c,e,g,j,he]
  · linarith only [h2,h3,h9,b,c,d,e,g,j,k,he]
  · linarith only [h0,c,d,e,k,he]
  · linarith only [h3,b,c,d,e,g,j,k,he]
  · linarith only [h3,b,c,d,e,g,j,k,he]
  · linarith only [h3,c,e,g,j,k,he]
  · linarith only [h3,c,e,g,j,k,he]
  · linarith only [h3,c,d,f,g,k,he]
  · linarith only [h3,d,f,g,k,he]
  · linarith only [h3,c,d,e,f,g,j,k,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h5,c,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n667(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(2,7),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(2,3,6,7),(1,2,4,5),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · exact n668 a H b c d e f g j he
  · linarith only [h0,f,he]
  · exact n669 a H b c d e f g j he
  · exact n669 a H b c d e f g j (by linarith only [c,d,e,f,j,he])
  · linarith only [h4,h8,c,e,g,j,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h5,c,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n664(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4)(g :a 5+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(1,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,4),(1,2,4,5),(3,4,7,8),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h1,d,he]
  · linarith only [h0,f,he]
  · exact n665 a H b c d e f g he
  · exact n666 a H b c d e f g he
  · linarith only [h4,h9,c,g,he]
  · linarith only [h4,h9,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,h9,c,g,he]
  · linarith only [h6,c,e,g,he]
  · exact n667 a H b c d e f g he
  · linarith only [h8,e,he]
  · exact hfalse

private def n628(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := generation_right a hgr
  clear hg hb
  rcases h with he | he | he | he | he | he
  · exact n664 a H b c d e f he
  · exact n655 a H b c d e f he
  · exact n629 a H b c d e f he
  · exact n646 a H b c d e f he
  · linarith only [h5,e,he]
  · linarith only [h5,h6,c,he]

set_option maxHeartbeats 1000000 in
private def n673(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 4+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(2,10),(0,5),(3,5),(3,6),(3,7),(3,8),(3,10),(2,7),(2,8),(4,7),(4,9),(4,10),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(2,3,5,10),(2,3,6,10),(2,3,7,10),(2,3,8,10),(2,4,7,10),(2,4,9,10),(2,5,9,10),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,7,8),(3,4,7,10),(3,4,9,10),(3,5,9,10),(2,3,5,7),(2,3,6,7),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,7,8),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h0,c,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,e,f,g,j,k,he]
  · linarith only [h8,h9,b,c,e,f,g,j,k,he]
  · linarith only [h8,d,e,f,k,he]
  · linarith only [h4,c,d,e,f,k,he]
  · linarith only [h4,c,d,e,f,k,he]
  · linarith only [h0,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,c,d,g,j,he]
  · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,d,g,j,he]
  · linarith only [h0,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,c,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,e,f,g,j,k,he]
  · linarith only [h4,c,d,e,f,k,he]
  · linarith only [h4,c,e,k,he]
  · exact hfalse

private def n675(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 6+a 9=a 7+a 8)(m :a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,8,9,10,11,12,13] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,c,d,e,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · left; decide +kernel

private def n676(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 6+a 9=a 7+a 8)(m :a 4+a 9=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,11,13,15,17,19,21] (a 1-a 0) hg hl hb
  · intro i; fin_cases i
    · dsimp; linarith only [hz]
    · dsimp; linarith only [hz,hscale]
    · dsimp; linarith only [hz,hscale,b,c,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
    · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
  · right; exact pair_count ![0,1,3,4,7,11,13,15,17,19,21] [1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21,26,32,42,43,53,54,64,65] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private def n674(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5)(k :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,3,4,5),(0,1,3,4),(2,3,4,5),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,f,he]
  · linarith only [h1,d,he]
  · linarith only [h3,d,f,he]
  · linarith only [h0,d,e,g,j,he]
  · exact n675 a H b c d e f g j k he
  · linarith only [h0,c,d,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,f,g,j,he]
  · exact n676 a H b c d e f g j k he
  · linarith only [h0,b,e,f,g,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n672(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 1+a 6=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,3,4,5),(0,1,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,f,he]
  · linarith only [h1,d,he]
  · linarith only [h3,d,f,he]
  · linarith only [h0,d,j,he]
  · linarith only [h0,b,e,f,g,j,he]
  · exact n673 a H b c d e f g j he
  · linarith only [h0,b,c,f,g,j,he]
  · exact n674 a H b c d e f g j he
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n677(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(2,7),(2,8),(0,5),(1,6),(3,6),(3,7),(3,8),(4,8),(5,6),(5,7),(5,8),(6,8),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,6,7),(2,5,6,7),(2,3,6,8),(2,3,7,8),(2,5,6,8),(2,5,7,8),(0,1,3,5),(0,1,4,5),(0,2,4,5),(1,2,4,6),(1,2,5,6),(3,5,6,7),(3,5,6,8),(3,5,7,8),(4,5,6,8),(4,5,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,e,j,he]
  · linarith only [h0,b,c,d,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,d,e,g,j,he]
  · linarith only [h4,j,he]
  · linarith only [h0,b,c,d,e,f,j,he]
  · linarith only [h4,c,e,j,he]
  · linarith only [h1,b,c,d,e,f,j,he]
  · linarith only [h0,b,c,d,e,f,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n678(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,4),(1,5),(1,6),(1,7),(1,8),(1,10),(0,4),(2,4),(2,5),(0,5),(0,6),(3,6),(3,7),(3,8),(3,9),(3,10),(2,6),(2,7),(4,9),(2,8),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,2,4,7),(1,2,5,7),(1,3,6,7),(1,2,6,7),(1,2,4,8),(1,2,5,8),(1,3,6,8),(1,3,7,8),(1,2,6,8),(1,2,7,8),(1,2,4,10),(1,2,5,10),(1,3,6,10),(1,3,7,10),(1,3,8,10),(1,3,9,10),(1,2,6,10),(1,2,7,10),(1,4,9,10),(1,2,8,10),(0,1,4,5),(0,2,4,5),(0,1,4,6),(0,1,5,6),(0,2,4,6),(0,2,5,6),(3,4,9,10),(2,3,6,7),(2,3,6,8),(2,3,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,c,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,c,e,f,j,he]
  · linarith only [h0,b,c,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,c,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,c,d,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h3,h4,b,c,d,f,g,j,he]
  · linarith only [h3,b,c,d,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,c,f,g,j,he]
  · linarith only [h0,b,c,d,f,j,he]
  · linarith only [h3,c,d,e,f,j,he]
  · linarith only [h3,h4,c,d,e,f,j,he]
  · linarith only [h3,d,f,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n680(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 6+a 9=a 7+a 8)(k :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,3,4,5),(0,1,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,f,he]
  · linarith only [h1,d,he]
  · linarith only [h3,d,f,he]
  · linarith only [h1,b,d,e,g,k,he]
  · linarith only [h3,d,f,k,he]
  · linarith only [h1,b,c,e,f,k,he]
  · linarith only [h3,c,d,e,f,k,he]
  · exact n675 a H b c d e f g (by linarith only [b,c,f,g,j,k,he]) j (by linarith only [d,f,j,k,he])
  · linarith only [h1,b,c,e,f,j,k,he]
  · linarith only [h3,d,f,j,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n681(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 6+a 9=a 7+a 8)(k :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(2,7),(2,8),(0,5),(1,6),(3,6),(3,7),(3,8),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,6,7),(2,5,6,7),(2,3,6,8),(2,3,7,8),(2,5,6,8),(2,5,7,8),(0,1,3,5),(0,1,4,5),(0,2,4,5),(1,2,4,6),(1,2,5,6),(3,5,6,7),(3,5,6,8),(3,5,7,8),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h1,b,c,d,e,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h0,b,c,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,d,g,k,he]
  · linarith only [h4,c,e,k,he]
  · linarith only [h0,b,c,d,e,f,k,he]
  · linarith only [h4,k,he]
  · linarith only [h1,b,c,d,e,f,k,he]
  · linarith only [h0,b,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,c,d,f,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n682(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 6+a 9=a 7+a 8)(k :a 4+a 9=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,6),(1,7),(1,8),(1,9),(1,10),(0,4),(2,4),(2,5),(0,5),(0,6),(0,7),(3,7),(3,8),(3,9),(3,10),(2,6),(2,7),(2,8),(2,9),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,6),(1,2,5,6),(1,2,4,7),(1,2,5,7),(1,2,6,7),(1,2,4,8),(1,2,5,8),(1,3,7,8),(1,2,6,8),(1,2,7,8),(1,2,4,9),(1,2,5,9),(1,3,7,9),(1,3,8,9),(1,2,6,9),(1,2,7,9),(1,2,8,9),(1,2,4,10),(1,2,5,10),(1,3,7,10),(1,3,8,10),(1,3,9,10),(1,2,6,10),(1,2,7,10),(1,2,8,10),(1,2,9,10),(1,4,9,10),(0,2,4,5),(0,2,4,6),(0,2,5,6),(0,1,6,7),(0,2,4,7),(0,2,5,7),(0,2,6,7),(3,4,9,10),(2,3,7,8),(2,3,7,9),(2,3,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,f,g,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,f,g,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h1,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,g,j,k,he]
  · linarith only [h3,b,c,d,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,f,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,d,e,f,g,j,k,he]
  · linarith only [h3,h9,d,f,g,k,he]
  · linarith only [h3,c,d,f,g,k,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n679(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9)(j :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(0,4),(2,4),(2,5),(2,6),(2,7),(0,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(0,1,3,4),(2,3,6,7),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,7,8),(4,5,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · exact n674 a H b c d e f g he j
  · linarith only [h1,d,he]
  · exact n680 a H b c d e f g j he
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n681 a H b c d e f g j he
  · exact n682 a H b c d e f g j (by linarith only [c,g,he])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n671(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 9) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(0,4),(2,4),(2,5),(2,6),(0,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,6,7),(4,5,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,he]
  · exact n672 a H b c d e f g he
  · linarith only [h1,d,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n677 a H b c d e f g he
  · exact n678 a H b c d e f g he
  · exact n679 a H b c d e f g he
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n685(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 6=a 2+a 5)(k :a 2+a 6=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,7),(0,5),(2,6),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,6,7),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,8,9),(3,5,8,9),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · exact n675 a H b c d e f (by linarith only [e,k,he]) j (by linarith only [e,g,k,he]) (by linarith only [b,c,d,e,j,k,he])
  · linarith only [h0,b,d,f,j,k,he]
  · linarith only [h0,b,f,j,k,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,d,e,g,j,he]
  · linarith only [h0,b,d,e,f,g,j,k,he]
  · linarith only [h0,b,e,f,g,j,he]
  · exact n675 a H b c d e f he j (by linarith only [g,he]) (by linarith only [b,c,d,e,j,k,he])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n684(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 7+a 8)(j :a 1+a 6=a 2+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(0,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(2,4,5,6),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,5,6),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · exact n685 a H b c d e f g j he
  · linarith only [h0,b,d,j,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,d,j,he]
  · linarith only [h0,b,e,f,g,j,he]
  · exact n674 a H b c d e f he j (by linarith only [g,he])
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n686(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 7+a 8)(j :a 3+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,7),(2,8),(0,5),(3,5),(3,6),(3,7),(4,7),(4,8),(4,10),(5,6),(5,7),(6,7),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,7),(2,3,6,7),(2,5,6,7),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,7,8),(2,5,6,8),(2,5,7,8),(2,6,7,8),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(4,5,6,10),(4,5,7,10),(4,6,7,10),(4,5,9,10),(5,6,7,9),(5,6,7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,e,j,he]
  · linarith only [h0,b,c,e,j,he]
  · linarith only [h0,b,c,d,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h4,j,he]
  · linarith only [h0,b,d,f,j,he]
  · linarith only [h1,b,c,d,e,f,j,he]
  · linarith only [h0,b,c,d,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,e,f,g,j,he]
  · linarith only [h0,b,d,e,f,j,he]
  · linarith only [h6,c,g,he]
  · linarith only [h6,c,e,g,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n683(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(0,4),(2,4),(2,5),(2,6),(0,5),(3,6),(3,7),(4,6),(4,7),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,6,7),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,he]
  · exact n684 a H b c d e f g he
  · linarith only [h1,d,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n686 a H b c d e f g he
  · exact n679 a H b c d e f (by linarith only [c,he]) (by linarith only [c,g,he])
  · exact n679 a H b c d e f (by linarith only [g,he]) he
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n688(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 8)(j :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,3),(1,4),(1,5),(1,6),(0,4),(2,4),(2,5),(2,6),(2,7),(2,8),(0,5),(3,5),(3,6),(3,7),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(6,8),(7,8),(7,9),(8,9),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,5,6,7),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,7,8),(2,5,6,8),(2,5,7,8),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,8,9),(5,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h8,b,c,d,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,c,d,e,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h1,b,d,j,he]
  · linarith only [h0,b,j,he]
  · linarith only [h0,b,c,d,e,f,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h4,c,e,j,he]
  · linarith only [h0,b,c,d,e,f,j,he]
  · linarith only [h1,b,c,d,e,f,j,he]
  · linarith only [h0,b,d,f,j,he]
  · linarith only [h6,e,g,he]
  · linarith only [h6,e,g,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n689(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 8)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,6),(0,3),(1,3),(1,4),(1,5),(1,6),(1,9),(0,4),(2,4),(2,5),(2,6),(0,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(0,1,3,6),(0,1,4,6),(0,1,5,6),(0,2,4,6),(0,2,5,6),(0,3,5,6),(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,2,4,9),(1,2,5,9),(1,2,6,9),(1,3,5,9),(1,3,6,9),(1,3,7,9),(1,3,8,9),(1,4,8,9),(1,7,8,9),(0,1,3,4),(2,3,5,6),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,8,9),(3,7,8,9),(4,7,8,9),(5,7,8,9),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h3,h8,h9,b,d,f,g,he]
  · linarith only [h3,h4,h9,b,d,f,g,j,he]
  · linarith only [h3,h9,b,d,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h6,e,f,g,j,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,f,j,he]
  · linarith only [h1,d,f,j,he]
  · linarith only [h3,h8,h9,b,d,e,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h3,h9,d,f,g,j,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,b,d,f,j,he]
  · linarith only [h3,h4,h9,e,g,he]
  · linarith only [h8,h9,e,g,j,he]
  · linarith only [h6,e,g,he]
  · linarith only [h6,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n691(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 8)(j :a 6+a 9=a 7+a 8)(k :a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(0,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,5,6),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h0,b,e,g,j,k,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h3,d,f,k,he]
  · linarith only [h3,d,f,k,he]
  · linarith only [h1,b,c,e,f,k,he]
  · linarith only [h3,c,d,e,f,k,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n692(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 8)(j :a 6+a 9=a 7+a 8)(k :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,5),(0,4),(2,4),(2,5),(2,6),(2,7),(2,8),(0,5),(3,5),(3,6),(1,6),(3,7),(3,8),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,5,6,7),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,5,6,8),(2,5,7,8),(0,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(3,5,6,7),(3,5,6,8),(3,5,7,8),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,d,k,he]
  · linarith only [h0,b,c,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,f,he]
  · linarith only [h4,b,c,d,e,f,g,j,k,he]
  · linarith only [h4,b,c,d,e,f,g,j,k,he]
  · linarith only [h3,b,c,d,e,g,j,k,he]
  · linarith only [h4,c,e,k,he]
  · linarith only [h0,b,c,d,e,f,k,he]
  · linarith only [h4,k,he]
  · linarith only [h1,b,c,d,e,f,k,he]
  · linarith only [h0,b,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,c,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n693(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 8)(j :a 6+a 9=a 7+a 8)(k :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,8),(1,9),(1,10),(0,4),(2,4),(2,5),(2,6),(0,5),(3,5),(0,7),(3,7),(3,8),(3,9),(3,10),(4,5),(2,7),(2,8),(4,8),(4,9),(4,10),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,8),(1,2,5,8),(1,2,6,8),(1,3,5,8),(1,3,7,8),(1,4,5,8),(1,2,7,8),(1,2,4,9),(1,2,5,9),(1,2,6,9),(1,3,5,9),(1,3,7,9),(1,3,8,9),(1,4,5,9),(1,2,7,9),(1,2,8,9),(1,4,8,9),(1,2,4,10),(1,2,5,10),(1,2,6,10),(1,3,5,10),(1,3,7,10),(1,3,8,10),(1,3,9,10),(1,4,5,10),(1,2,7,10),(1,2,8,10),(1,4,8,10),(1,4,9,10),(1,6,9,10),(2,3,5,6),(2,4,5,6),(0,2,4,5),(0,2,4,7),(0,2,5,7),(0,2,6,7),(0,3,5,7),(0,4,5,7),(3,4,5,7),(3,4,5,8),(3,4,5,9),(3,4,8,9),(3,4,5,10),(3,4,8,10),(3,4,9,10),(3,6,9,10),(2,3,5,7),(2,4,5,7),(2,3,5,8),(2,3,7,8),(2,4,5,8),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,c,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,f,k,he]
  · linarith only [h1,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,j,k,he]
  · linarith only [h1,d,e,f,j,k,he]
  · linarith only [h3,h9,b,d,e,g,j,k,he]
  · linarith only [h3,h9,d,f,g,k,he]
  · linarith only [h4,d,e,f,g,j,k,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,f,j,k,he]
  · linarith only [h4,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,j,k,he]
  · linarith only [h3,h9,e,g,j,k,he]
  · linarith only [h3,h9,d,e,f,g,k,he]
  · linarith only [h4,d,e,f,g,j,k,he]
  · linarith only [h3,h9,c,d,e,f,g,k,he]
  · linarith only [h3,c,d,e,f,j,k,he]
  · linarith only [h4,c,d,e,f,g,j,k,he]
  · linarith only [h4,g,k,he]
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n690(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 8)(j :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(2,7),(0,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(2,3,6,7),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · exact n691 a H b c d e f g j he
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n692 a H b c d e f g j he
  · exact n693 a H b c d e f g j he
  · linarith only [h5,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n687(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(0,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,7,8),(4,5,8,9),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n688 a H b c d e f g he
  · exact n689 a H b c d e f g he
  · linarith only [h4,h9,e,g,he]
  · linarith only [h6,e,g,he]
  · linarith only [h8,g,he]
  · linarith only [h6,g,he]
  · exact n690 a H b c d e f g he
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n695(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 7)(j :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,3),(1,3),(1,4),(1,5),(1,6),(1,9),(0,4),(2,4),(2,5),(2,6),(0,5),(3,5),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(6,8),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,2,4,9),(1,2,5,9),(1,2,6,9),(1,3,5,9),(1,3,6,9),(1,3,7,9),(1,3,8,9),(1,4,8,9),(1,6,8,9),(1,7,8,9),(0,1,3,4),(2,3,5,6),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,8,9),(3,6,8,9),(3,7,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
  · linarith only [h0,f,j,he]
  · linarith only [h1,d,f,j,he]
  · linarith only [h3,h8,h9,b,c,d,g,j,he]
  · linarith only [h3,h8,h9,b,c,d,e,g,j,he]
  · linarith only [h1,d,he]
  · linarith only [h3,h9,c,d,f,g,j,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,b,d,f,j,he]
  · linarith only [h3,h4,h9,c,g,he]
  · linarith only [h3,h4,h9,c,e,g,he]
  · linarith only [h5,j,he]
  · linarith only [h8,h9,c,e,g,j,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,e,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n697(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8)(k :a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,4),(2,4),(2,5),(2,6),(2,7),(2,8),(0,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(2,3,5,6),(2,4,5,6),(2,3,5,7),(2,3,6,7),(2,4,5,7),(2,4,6,7),(2,5,6,7),(2,3,5,8),(2,3,6,8),(2,4,5,8),(2,4,6,8),(2,4,7,8),(2,5,6,8),(2,5,7,8),(0,2,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,6,8,9),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,6,9,10),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,e,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,k,he]
  · linarith only [h0,b,k,he]
  · linarith only [h0,b,c,d,e,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,f,he]
  · linarith only [h3,c,e,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,k,he]
  · linarith only [h1,b,c,d,e,f,k,he]
  · linarith only [h0,b,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h4,h8,c,e,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h1,b,c,d,e,f,j,k,he]
  · linarith only [h0,b,c,d,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h4,h8,c,e,g,j,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h5,c,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n698(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8)(k :a 4+a 9=a 5+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(1,9),(1,10),(0,4),(2,4),(2,5),(2,6),(0,5),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(2,7),(4,7),(4,8),(4,9),(4,10),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,9),(1,2,5,9),(1,2,6,9),(1,3,5,9),(1,3,6,9),(1,3,7,9),(1,3,8,9),(1,4,5,9),(1,2,7,9),(1,4,7,9),(1,4,8,9),(1,6,8,9),(1,2,4,10),(1,2,5,10),(1,2,6,10),(1,3,5,10),(1,3,6,10),(1,3,7,10),(1,3,8,10),(1,3,9,10),(1,4,5,10),(1,2,7,10),(1,4,7,10),(1,4,8,10),(1,4,9,10),(1,6,8,10),(1,6,9,10),(2,3,5,6),(2,4,5,6),(0,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,5,8),(3,4,7,8),(3,4,5,9),(3,4,7,9),(3,4,8,9),(3,6,8,9),(3,4,5,10),(3,4,7,10),(3,4,8,10),(3,4,9,10),(3,6,8,10),(3,6,9,10),(2,3,5,7),(2,3,6,7),(2,4,5,7),(4,6,8,9),(4,6,8,10),(4,6,9,10),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,f,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h1,d,f,k,he]
  · linarith only [h3,h9,b,c,d,e,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,j,k,he]
  · linarith only [h1,d,e,f,j,k,he]
  · linarith only [h3,h9,b,c,d,e,g,j,k,he]
  · linarith only [h3,h9,b,c,d,e,g,j,k,he]
  · linarith only [h3,h9,c,d,f,g,k,he]
  · linarith only [h4,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,f,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,c,d,e,f,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,f,k,he]
  · linarith only [h3,h4,h8,c,e,g,j,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
  · linarith only [h0,b,d,e,f,j,k,he]
  · linarith only [h3,h9,c,e,g,j,k,he]
  · linarith only [h3,h4,h8,c,e,g,j,he]
  · linarith only [h3,h9,c,d,e,f,g,k,he]
  · linarith only [h3,d,f,j,k,he]
  · linarith only [h4,c,d,e,f,g,j,k,he]
  · linarith only [h4,c,e,g,j,k,he]
  · linarith only [h4,c,e,g,j,k,he]
  · linarith only [h4,c,e,g,j,k,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h5,c,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n696(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 7)(j :a 6+a 9=a 7+a 8) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(0,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n697 a H b c d e f g j he
  · exact n698 a H b c d e f g j he
  · linarith only [h4,h8,c,e,g,j,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h5,c,e,g,j,he]
  · exact hfalse

set_option maxHeartbeats 1000000 in
private def n694(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4)(g :a 5+a 10=a 6+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(0,4),(2,4),(2,5),(2,6),(0,5),(3,6),(3,7),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
    [(1,2,4,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,4,5),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  clear hg hb
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
  · linarith only [h0,b,f,he]
  · linarith only [h1,d,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h3,b,d,f,he]
  · linarith only [h0,b,f,he]
  · exact n695 a H b c d e f g he
  · linarith only [h4,h9,c,g,he]
  · linarith only [h4,h9,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h6,c,e,g,he]
  · linarith only [h8,h9,c,g,he]
  · linarith only [h6,c,e,g,he]
  · exact n696 a H b c d e f g he
  · linarith only [h8,e,he]
  · exact hfalse

private def n670(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9)(f :a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := generation_right a hgr
  clear hg hb
  rcases h with he | he | he | he | he | he
  · exact n694 a H b c d e f he
  · exact n687 a H b c d e f he
  · exact n671 a H b c d e f he
  · exact n683 a H b c d e f he
  · linarith only [h5,e,he]
  · linarith only [h5,h6,c,he]

private def n543(b :a 0+a 3=a 1+a 2)(c :a 7+a 10=a 8+a 9)(d :a 0+a 4=a 2+a 3)(e :a 6+a 10=a 7+a 9) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have h := generation_left a hgl
  clear hg hb
  rcases h with he | he | he | he | he | he
  · linarith only [h3,h4,b,he]
  · linarith only [h1,h4,d,he]
  · exact n544 a H b c d e he
  · linarith only [h4,d,he]
  · exact n628 a H b c d e he
  · exact n670 a H b c d e he

end Nodes
theorem cover11RootB (a : Fin 11 → ℕ) (hs : StrictMono a) (hz : a 0=0)
    (hg : (Finset.univ.image a).gcd id=1) (hl : 17 ≤ a 10)
    (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q)
    (hroot : a 0+a 4=a 2+a 3) :
    26 ≤ (restrictedSumset (Finset.univ.image a)).card := by
  by_contra hn
  have hb : (restrictedSumset (Finset.univ.image a)).card < 26 := Nat.lt_of_not_ge hn
  have H (_ : Unit) := And.intro hs (And.intro hz (And.intro hg (And.intro hl (And.intro hb (And.intro hgl hgr)))))
  clear hg hb
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
  have et := third_left a hgl
  have er := third_right a hgr
  have fr := fourth_right a hgr
  all_goals rcases fr with fr | fr | fr
  all_goals first | omega | exact n473 a H (by omega) (by omega) (by omega) (by omega) | exact n543 a H (by omega) (by omega) (by omega) (by omega)

end H4Base11RootB

theorem OMA.solution : OMA.R_arxiv_2608_04760_R1_H4_R1_H2_R1.H4 := by
  intro a hs hz hg hl hgl hgr hr
  exact H4Base11RootB.cover11RootB a hs hz hg hl hgl hgr hr
