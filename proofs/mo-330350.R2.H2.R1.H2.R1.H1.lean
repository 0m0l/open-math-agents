import OMAReductions.R_mo_330350_R2_H2_R1_H2_R1

namespace Astra5EFL
open Finset
abbrev Mask := Fin 32
def decode (m : Mask) : Finset (Fin 5) := univ.filter (fun i => m.val.testBit i.val)
def raw (s : Finset (Fin 5)) : ℕ := ∑ i ∈ s, (2:ℕ)^i.val
theorem raw_lt : ∀ s : Finset (Fin 5), raw s < 32 := by decide +kernel
def enc (s : Finset (Fin 5)) : Mask := ⟨raw s, raw_lt s⟩
theorem dec_enc : ∀ s : Finset (Fin 5), decode (enc s) = s := by decide +kernel

abbrev High (a : Mask) : Prop := 3 ≤ (decode a).card ∧ (decode a).card ≤ 4
abbrev Valid (a b : Mask) : Prop :=
  (a = 0 ∧ b = 0) ∨ (High a ∧ b = 0) ∨
    (High a ∧ High b ∧ (decode a ∩ decode b).card ≤ 1)
abbrev Allowed (a b s : Mask) : Prop :=
  (s = a ∧ High a) ∨ (s = b ∧ High b) ∨
    ((decode s).card = 2 ∧ (decode s ∩ decode a).card ≤ 1 ∧
      (decode s ∩ decode b).card ≤ 1)

def table : List ((ℕ × ℕ) × ℕ) := [
  ((0, 0), 4722445296141492322304),
  ((7, 0), 4634204225004371968),
  ((7, 25), 37781291749370209763328),
  ((7, 26), 302233767502272375291904),
  ((7, 28), 19342813156618266744979456),
  ((11, 0), 18889488449682876694528),
  ((11, 21), 9454010381177832603648),
  ((11, 22), 9518526697639728185344),
  ((11, 28), 19342813156618263256170496),
  ((13, 0), 18890623356586036822528),
  ((13, 19), 9448335845444408573952),
  ((13, 22), 9518526697436790916096),
  ((13, 26), 302233767502065949213696),
  ((14, 0), 18890654881780609384960),
  ((14, 19), 9448335845441589542912),
  ((14, 21), 9454010380972076303360),
  ((14, 25), 37781291749161903948800),
  ((15, 0), 18892962976589234044928),
  ((19, 0), 18892924695993744130048),
  ((19, 13), 9448335845444408573952),
  ((19, 14), 9448335845441589542912),
  ((19, 28), 19342813113834069346287616),
  ((21, 0), 18889519974743097737728),
  ((21, 11), 9454010381177832603648),
  ((21, 14), 9454010380972076303360),
  ((21, 26), 302231454903795136070656),
  ((22, 0), 18889472686948888936960),
  ((22, 11), 9518526697639728185344),
  ((22, 13), 9518526697436790916096),
  ((22, 25), 37778931863097821987840),
  ((23, 0), 20660353362693210505216),
  ((25, 0), 4665729284822860288),
  ((25, 7), 37781291749370209763328),
  ((25, 14), 37781291749161903948800),
  ((25, 22), 37778931863097821987840),
  ((26, 0), 4618441486856880640),
  ((26, 7), 302233767502272375291904),
  ((26, 13), 302233767502065949213696),
  ((26, 21), 302231454903795136070656),
  ((27, 0), 9671410015681684657405952),
  ((28, 0), 78812994821718016),
  ((28, 7), 19342813156618266744979456),
  ((28, 11), 19342813156618263256170496),
  ((28, 19), 19342813113834069346287616),
  ((29, 0), 618970019696733335125753856),
  ((30, 0), 4951760157148276499306020864)]
def code (a b : Mask) : ℕ :=
  ((table.find? fun p => decide (p.1 = (a.val,b.val))).map Prod.snd).getD 0
def paint (a b s : Mask) : Fin 5 :=
  ⟨((code a b / 8^s.val) % 8) % 5, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid_palette : ∀ a b : Mask, Valid a b →
    ∀ s t : Mask, Allowed a b s → Allowed a b t →
      s ≠ t → 0 < (decode s ∩ decode t).card → paint a b s ≠ paint a b t := by
  decide +kernel


theorem decode_zero : decode (0 : Mask) = ∅ := by decide +kernel

theorem no3 (a b c : Finset (Fin 5))
    (ha : 3 ≤ a.card) (hb : 3 ≤ b.card) (hc : 3 ≤ c.card)
    (hab : (a∩b).card ≤ 1) (hca : (c∩a).card ≤ 1) (hcb : (c∩b).card ≤ 1) : False := by
  classical
  have he := Finset.card_union_add_card_inter a b
  have hle : (a∪b).card ≤ 5 := by simpa using (a∪b).card_le_univ
  have hu : a ∪ b = univ := (a∪b).eq_univ_of_card (by simp; omega)
  have heq : (c∩a) ∪ (c∩b) = c := by rw [← Finset.inter_union_distrib_left,hu,Finset.inter_univ]
  have hle' := Finset.card_union_le (c∩a) (c∩b)
  rw [heq] at hle'
  omega

theorem generic :
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Fin 5 → Finset V),
    (∀ i, (D i).card < 5) → (∀ i j, i ≠ j → (D i ∩ D j).card ≤ 1) →
    (∀ i v, v ∈ D i → ∃ j, j ≠ i ∧ v ∈ D j) →
    (¬ ∃ p : V, ∀ i, p ∈ D i) →
    ∃ f : V → Fin 5, ∀ i, Set.InjOn f (D i : Set V) := by
  intro V _ _ D hlt hinter hsh hnp
  classical
  let S (v : V) : Finset (Fin 5) := univ.filter (fun i => v ∈ D i)
  have memS (v : V) (i : Fin 5) : i ∈ S v ↔ v ∈ D i := by simp [S]
  have hsmall (v : V) : (S v).card ≤ 4 := by
    have hle : (S v).card ≤ 5 := by simpa using (S v).card_le_univ
    by_contra hn
    have he : S v = univ := (S v).eq_univ_of_card (by simp; omega)
    apply hnp
    refine ⟨v,fun i => (memS v i).mp ?_⟩
    rw [he]; exact mem_univ i
  have htwo (v : V) (i : Fin 5) (hv : v ∈ D i) : 2 ≤ (S v).card := by
    obtain ⟨j,hji,hj⟩ := hsh i v hv
    exact Finset.one_lt_card.mpr ⟨i,(memS v i).mpr hv,j,(memS v j).mpr hj,hji.symm⟩
  have hint (u v : V) (hne : u ≠ v) : (S u ∩ S v).card ≤ 1 := by
    by_contra hn
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < (S u∩S v).card by omega)
    obtain ⟨hiu,hiv⟩ := Finset.mem_inter.mp hi
    obtain ⟨hju,hjv⟩ := Finset.mem_inter.mp hj
    have sub : ({u,v} : Finset V) ⊆ D i ∩ D j := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzu | hzv
      · subst z
        exact Finset.mem_inter.mpr ⟨(memS u i).mp hiu,(memS u j).mp hju⟩
      · subst z
        exact Finset.mem_inter.mpr ⟨(memS v i).mp hiv,(memS v j).mp hjv⟩
    have hc := (Finset.card_le_card sub).trans (hinter i j hij)
    rw [Finset.card_pair hne] at hc
    omega
  have hmaskHigh (v : V) (hv : 3 ≤ (S v).card) : High (enc (S v)) := by
    unfold High
    rw [dec_enc]
    exact ⟨hv,hsmall v⟩
  have hchoose : ∃ a b : Mask, Valid a b ∧
      ∀ v : V, 2 ≤ (S v).card → Allowed a b (enc (S v)) := by
    by_cases hbig : ∃ u : V, 3 ≤ (S u).card
    · obtain ⟨u,hu⟩ := hbig
      by_cases hbig2 : ∃ w : V, 3 ≤ (S w).card ∧ S w ≠ S u
      · obtain ⟨w,hw,hwu⟩ := hbig2
        have huw : u ≠ w := fun h => hwu (by rw [←h])
        have hiuw := hint u w huw
        refine ⟨enc (S u),enc (S w),Or.inr (Or.inr ⟨hmaskHigh u hu,hmaskHigh w hw,by simpa [dec_enc] using hiuw⟩),?_⟩
        intro v hv
        by_cases hvu : S v = S u
        · exact Or.inl ⟨congrArg enc hvu,hmaskHigh u hu⟩
        by_cases hvw : S v = S w
        · exact Or.inr (Or.inl ⟨congrArg enc hvw,hmaskHigh w hw⟩)
        have hnevu : v ≠ u := fun h => hvu (by rw [h])
        have hnevw : v ≠ w := fun h => hvw (by rw [h])
        have hivu := hint v u hnevu
        have hivw := hint v w hnevw
        have hs2 : (S v).card = 2 := by
          by_contra hn
          exact no3 (S u) (S w) (S v) hu hw (by omega) hiuw hivu hivw
        exact Or.inr (Or.inr (by simpa [dec_enc] using And.intro hs2 (And.intro hivu hivw)))
      · refine ⟨enc (S u),0,Or.inr (Or.inl ⟨hmaskHigh u hu,rfl⟩),?_⟩
        intro v hv
        by_cases hvu : S v = S u
        · exact Or.inl ⟨congrArg enc hvu,hmaskHigh u hu⟩
        have hnevu : v ≠ u := fun h => hvu (by rw [h])
        have hivu := hint v u hnevu
        have hs2 : (S v).card = 2 := by
          by_contra hn
          exact hbig2 ⟨v,by omega,hvu⟩
        exact Or.inr (Or.inr (by simpa [dec_enc,decode_zero] using And.intro hs2 hivu))
    · refine ⟨0,0,Or.inl ⟨rfl,rfl⟩,?_⟩
      intro v hv
      have hs2 : (S v).card = 2 := by
        by_contra hn
        exact hbig ⟨v,by omega⟩
      exact Or.inr (Or.inr (by simpa [dec_enc,decode_zero] using hs2))
  obtain ⟨a,b,hab,hallowed⟩ := hchoose
  refine ⟨fun v => paint a b (enc (S v)),?_⟩
  intro i u hu v hv he
  have hu' := htwo u i hu
  have hv' := htwo v i hv
  by_contra hne
  have huv := hint u v hne
  have hsne : enc (S u) ≠ enc (S v) := by
    intro heq
    have hs : S u = S v := by
      simpa [dec_enc] using congrArg decode heq
    rw [hs,Finset.inter_self] at huv
    omega
  have hpositive : 0 < (decode (enc (S u)) ∩ decode (enc (S v))).card := by
    rw [dec_enc,dec_enc]
    exact Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨(memS u i).mpr hu,(memS v i).mpr hv⟩⟩
  exact valid_palette a b hab (enc (S u)) (enc (S v)) (hallowed u hu') (hallowed v hv') hsne hpositive he

end Astra5EFL

theorem OMA.solution : OMA.R_mo_330350_R2_H2_R1_H2_R1.H1 :=
  Astra5EFL.generic
