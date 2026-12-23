import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @theSoenke
-- Exact 8-vertex flag-algebra SOS + random-cut certificate on 25 vertices (exactly 90 edges): all 410 triangle-free graphs on Fin 8.

namespace N25W90Proof
open Finset SimpleGraph
open scoped Classical
noncomputable def bad25 (H:SimpleGraph (Fin 25)) (c:Fin 25→ Bool):ℕ :=
  ∑ u:Fin 25,∑ v:Fin 25,if H.Adj u v∧c u=c v then 1 else 0
noncomputable def vol25 (H:SimpleGraph (Fin 25)):ℕ :=
  ∑ u:Fin 25,∑ v:Fin 25,if H.Adj u v then 1 else 0
def qm (a b:ℤ):ℤ:=a*b+(8- a)*(8- b)
lemma jB (a b:ℤ):qm a b=qm b a:=by
  unfold qm;ring
lemma yK (a b:ℤ) (ha:a=0∨a=8) (hb:b=0∨b=8) :
    qm a b=if (decide (a=8))=(decide (b=8)) then 64 else 0:=by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
lemma vY (x y:ℤ) :
    8*qm x y=(8- x)*qm 0 y+x*qm 8 y:=by
  unfold qm;ring
noncomputable def zJ (H:SimpleGraph (Fin 25)) (p:Fin 25→ ℤ):ℤ :=
  ∑ u:Fin 25,∑ v:Fin 25,if H.Adj u v then qm (p u) (p v) else 0
lemma vD (H:SimpleGraph (Fin 25)) (p:Fin 25→ ℤ) (w:Fin 25) :
    8*zJ H p =
      (8- p w)*zJ H (Function.update p w 0) +
      p w*zJ H (Function.update p w 8):=by
  unfold zJ
  rw[mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun u _=>?_
  rw[mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun v _=>?_
  by_cases huv:H.Adj u v
  · have hne:u≠v:=H.ne_of_adj huv
    simp only[huv,↓reduceIte]
    by_cases hu:u=w
    · subst hu
      have hv:v≠u:=hne.symm
      simp only[Function.update_self,Function.update_of_ne hv]
      exact vY (p u) (p v)
    · by_cases hv:v=w
      · subst hv
        simp only[Function.update_self,Function.update_of_ne hu]
        rw[jB (p u) (p v),jB (p u) 0,jB (p u) 8]
        exact vY (p v) (p u)
      · simp only[Function.update_of_ne hu,Function.update_of_ne hv]
        ring
  · simp[huv]
lemma xM (B:ℕ) (H:SimpleGraph (Fin 25))
    (hbad:∀ c:Fin 25→ Bool,B≤ bad25 H c) :
    ∀ k:ℕ,∀ p:Fin 25→ ℤ,
      (∀ v:Fin 25,0≤ p v∧p v≤8) →
      (∀ v:Fin 25,k≤ v.val→ p v=0∨p v=8) →
      64*(B:ℤ)≤ zJ H p:=by
  intro k
  induction k with
  | zero =>
    intro p _ h08
    let c:Fin 25→ Bool:=fun v=>decide (p v=8)
    have hq:zJ H p=64*(bad25 H c:ℤ):=by
      unfold zJ bad25
      push_cast
      rw[mul_sum]
      refine sum_congr rfl fun u _=>?_
      rw[mul_sum]
      refine sum_congr rfl fun v _=>?_
      have hu:=h08 u (Nat.zero_le _)
      have hv:=h08 v (Nat.zero_le _)
      by_cases huv:H.Adj u v
      · simp only[huv,true_and,↓reduceIte,c]
        rw[yK (p u) (p v) hu hv]
        split_ifs <;> norm_num
      · simp[huv]
    rw[hq]
    have hbc:(B:ℤ)≤(bad25 H c:ℤ):=by exact_mod_cast hbad c
    linarith
  | succ k ih =>
    intro p hbd h08
    by_cases hk:k<25
    · let w:Fin 25:=⟨k,hk⟩
      have hbd0:∀ v:Fin 25,0≤ Function.update p w 0 v∧Function.update p w 0 v≤8:=by
        intro v;by_cases hv:v=w
        · subst hv;simp
        · simp[Function.update_of_ne hv,hbd v]
      have hbd8:∀ v:Fin 25,0≤ Function.update p w 8 v∧Function.update p w 8 v≤8:=by
        intro v;by_cases hv:v=w
        · subst hv;simp
        · simp[Function.update_of_ne hv,hbd v]
      have h08_0:∀ v:Fin 25,k≤ v.val →
          Function.update p w 0 v=0∨Function.update p w 0 v=8:=by
        intro v hv
        by_cases hvw:v=w
        · subst hvw;simp
        · rw[Function.update_of_ne hvw]
          exact h08 v (by have:v.val≠k:=fun h=>hvw (Fin.ext h);omega)
      have h08_8:∀ v:Fin 25,k≤ v.val →
          Function.update p w 8 v=0∨Function.update p w 8 v=8:=by
        intro v hv
        by_cases hvw:v=w
        · subst hvw;simp
        · rw[Function.update_of_ne hvw]
          exact h08 v (by have:v.val≠k:=fun h=>hvw (Fin.ext h);omega)
      have hq0:=ih (Function.update p w 0) hbd0 h08_0
      have hq8:=ih (Function.update p w 8) hbd8 h08_8
      have haff:=vD H p w
      have hw0:0≤ p w:=(hbd w).1
      have hw8:0≤8- p w:=by linarith [(hbd w).2]
      have h1:(8- p w)*(64*(B:ℤ))≤(8- p w)*zJ H (Function.update p w 0) :=
        mul_le_mul_of_nonneg_left hq0 hw8
      have h2:p w*(64*(B:ℤ))≤ p w*zJ H (Function.update p w 8) :=
        mul_le_mul_of_nonneg_left hq8 hw0
      linarith
    · exact ih p hbd (fun v hv=>h08 v (by omega))
lemma kB (B:ℕ) (H:SimpleGraph (Fin 25))
    (hbad:∀ c:Fin 25→ Bool,B≤ bad25 H c)
    (p:Fin 25→ ℤ) (hbd:∀ v:Fin 25,0≤ p v∧p v≤8) :
    64*(B:ℤ)≤ zJ H p :=
  xM B H hbad 25 p hbd (fun v hv=>by omega)
lemma sum_emb_symm (H:SimpleGraph (Fin 25)) (F:SimpleGraph (Fin 8)→ ℤ) :
    (∑ g:Fin 8↪Fin 25,∑ σ:Equiv.Perm (Fin 8),F ((H.comap g).comap σ)) =
      40320*∑ g:Fin 8↪Fin 25,F (H.comap g):=by
  rw[Finset.sum_comm]
  have hterm:∀ σ:Equiv.Perm (Fin 8),
      (∑ g:Fin 8↪Fin 25,F ((H.comap g).comap σ)) =
        ∑ g:Fin 8↪Fin 25,F (H.comap g):=by
    intro σ
    let e:(Fin 8↪Fin 25) ≃ (Fin 8↪Fin 25) :=
      { toFun:=fun g=>σ.toEmbedding.trans g
        invFun:=fun g=>σ.symm.toEmbedding.trans g
        left_inv:=fun g=>by ext i;simp
        right_inv:=fun g=>by ext i;simp }
    exact Fintype.sum_equiv e _ _ (fun _=>rfl)
  simp_rw[hterm,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  norm_num
noncomputable def qo {N:ℕ} :
    (Fin 8↪Fin N) ≃
      (r:Fin 6↪Fin N)×(x:{x:Fin N // x ∉ Finset.univ.image r}) ×
        {y:Fin N // y∈((Finset.univ.image r)ᶜ).erase x.1} where
  toFun g :=
    ⟨(Fin.castLEEmb (by decide:6≤8)).trans g,
     ⟨g 6,by
       intro hx;rcases mem_image.1 hx with ⟨i,_,hi⟩
       have hi6:=i.isLt
       have:=congrArg Fin.val (g.injective hi)
       simp only[Fin.castLEEmb_apply,Fin.val_castLE] at this
       omega⟩,
     ⟨g 7,by
       refine mem_erase.2 ⟨fun h=>absurd (congrArg Fin.val (g.injective h)) (by decide),
         mem_compl.2 fun hx=>?_⟩
       rcases mem_image.1 hx with ⟨i,_,hi⟩
       have hi6:=i.isLt
       have:=congrArg Fin.val (g.injective hi)
       simp only[Fin.castLEEmb_apply,Fin.val_castLE] at this
       omega⟩⟩
  invFun p :=
    ⟨fun i=>if h:i.val<6 then p.1 ⟨i.val,h⟩ else if i.val=6 then p.2.1.1 else p.2.2.1,by
      intro a b hab
      have ha8:=a.isLt;have hb8:=b.isLt
      have hy_ne:p.2.2.1≠p.2.1.1:=(mem_erase.1 p.2.2.2).1
      have hy_nr:p.2.2.1 ∉ Finset.univ.image p.1:=mem_compl.1 (mem_erase.1 p.2.2.2).2
      by_cases ha6:a.val<6 <;> by_cases hb6:b.val<6
      · simp only[ha6,hb6,↓reduceDIte] at hab
        have h':(⟨a.val,ha6⟩:Fin 6)=⟨b.val,hb6⟩:=p.1.injective hab
        exact Fin.ext (Fin.mk.inj h')
      · simp only[ha6,hb6,↓reduceDIte] at hab
        split_ifs at hab
        · exact absurd (mem_image.2 ⟨⟨a.val,ha6⟩,mem_univ _,hab⟩) p.2.1.2
        · exact absurd (mem_image.2 ⟨⟨a.val,ha6⟩,mem_univ _,hab⟩) hy_nr
      · simp only[ha6,hb6,↓reduceDIte] at hab
        split_ifs at hab
        · exact absurd (mem_image.2 ⟨⟨b.val,hb6⟩,mem_univ _,hab.symm⟩) p.2.1.2
        · exact absurd (mem_image.2 ⟨⟨b.val,hb6⟩,mem_univ _,hab.symm⟩) hy_nr
      · simp only[ha6,hb6,↓reduceDIte] at hab
        by_cases hae:a.val=6 <;> by_cases hbe:b.val=6
        · exact Fin.ext (by omega)
        · simp only[hae,hbe,↓reduceIte] at hab;exact absurd hab.symm hy_ne
        · simp only[hae,hbe,↓reduceIte] at hab;exact absurd hab hy_ne
        · exact Fin.ext (by omega)⟩
  left_inv g:=by
    ext i
    have hi8:=i.isLt
    by_cases hi6:i.val<6
    · simp[hi6]
    · by_cases hi6e:i.val=6
      · have:i=6:=Fin.ext hi6e
        simp[this]
      · have:i=7:=Fin.ext (by omega)
        simp[this]
  right_inv p:=by
    rcases p with ⟨r,⟨x,hx⟩,⟨y,hy⟩⟩
    refine Sigma.ext ?_ ?_
    · ext i;simp[i.isLt]
    · refine heq_of_eq (Sigma.ext ?_ ?_)
      · ext;simp
      · refine heq_of_eq ?_;ext;simp
lemma qV {N:ℕ} (r:Fin 6↪Fin N)
    (x:{x:Fin N // x ∉ Finset.univ.image r})
    (y:{y:Fin N // y∈((Finset.univ.image r)ᶜ).erase x.1}) (i:Fin 6) :
    (qo.symm ⟨r,x,y⟩) ⟨i.val,by omega⟩=r i:=by
  simp[qo,i.isLt]
lemma jk {N:ℕ} (r:Fin 6↪Fin N)
    (x:{x:Fin N // x ∉ Finset.univ.image r})
    (y:{y:Fin N // y∈((Finset.univ.image r)ᶜ).erase x.1}) :
    (qo.symm ⟨r,x,y⟩) 6=x.1:=by
  simp[qo]
lemma jl {N:ℕ} (r:Fin 6↪Fin N)
    (x:{x:Fin N // x ∉ Finset.univ.image r})
    (y:{y:Fin N // y∈((Finset.univ.image r)ᶜ).erase x.1}) :
    (qo.symm ⟨r,x,y⟩) 7=y.1:=by
  simp[qo]
def zT (G:SimpleGraph (Fin 8)) (R:SimpleGraph (Fin 6)):Prop :=
  ∀ i j:Fin 6,G.Adj ⟨i.val,by omega⟩ ⟨j.val,by omega⟩↔R.Adj i j
noncomputable def vl (G:SimpleGraph (Fin 8)) (v:Fin 8):Fin 6→ Bool :=
  fun i=>decide (G.Adj v ⟨i.val,by omega⟩)
noncomputable def ze (B:ℕ) (R:SimpleGraph (Fin 6)) (P:Fin 6→ ℤ)
    (P_out:(Fin 6→ Bool)→ ℤ) (G:SimpleGraph (Fin 8)):ℤ :=
  if zT G R then
    (if G.Adj 6 7 then 342*qm (P_out (vl G 6)) (P_out (vl G 7)) else 0) +
    (∑ i:Fin 6,if G.Adj ⟨i.val,by omega⟩ 6 then 38*qm (P i) (P_out (vl G 6)) else 0) +
    (∑ i:Fin 6,∑ j:Fin 6,if R.Adj i j then qm (P i) (P j) else 0)-64*(B:ℤ)
  else 0
lemma xN (B:ℕ) (H:SimpleGraph (Fin 25))
    (hbad:∀ c:Fin 25→ Bool,B≤ bad25 H c)
    (R:SimpleGraph (Fin 6)) (P:Fin 6→ ℤ) (P_out:(Fin 6→ Bool)→ ℤ)
    (hP:∀ i:Fin 6,0≤ P i∧P i≤8)
    (hPo:∀ m:Fin 6→ Bool,0≤ P_out m∧P_out m≤8) :
    0≤ ∑ g:Fin 8↪Fin 25,ze B R P P_out (H.comap g):=by
  have hsp:=Fintype.sum_equiv (qo (N:=25))
    (fun g:Fin 8↪Fin 25=>ze B R P P_out (H.comap g))
    (fun q=>ze B R P P_out (H.comap (qo.symm q)))
    (fun g=>by simp)
  rw[hsp,Fintype.sum_sigma]
  refine sum_nonneg fun r _=>?_
  rw[Fintype.sum_sigma]
  by_cases hR:∀ i j:Fin 6,H.Adj (r i) (r j)↔R.Adj i j
  · let p:Fin 25→ ℤ:=fun v =>
      if h:∃ i:Fin 6,r i=v then P h.choose else P_out (fun i=>decide (H.Adj v (r i)))
    have hp_r:∀ i:Fin 6,p (r i)=P i:=by
      intro i
      have hex:∃ j:Fin 6,r j=r i:=⟨i,rfl⟩
      simp only[p,hex,↓reduceDIte]
      congr 1;exact r.injective hex.choose_spec
    have hp_out:∀ v:Fin 25,v ∉ Finset.univ.image r →
        p v=P_out (fun i=>decide (H.Adj v (r i))):=by
      intro v hv
      have hnex:¬ ∃ i:Fin 6,r i=v:=fun ⟨i,hi⟩=>hv (mem_image.2 ⟨i,mem_univ _,hi⟩)
      simp only[p,hnex,↓reduceDIte]
    have hp_bd:∀ v:Fin 25,0≤ p v∧p v≤8:=by
      intro v;by_cases hv:∃ i:Fin 6,r i=v
      · simp only[p,hv,↓reduceDIte];exact hP _
      · simp only[p,hv,↓reduceDIte];exact hPo _
    have hq:=kB B H hbad p hp_bd
    have hinner:∀ (x:{x:Fin 25 // x ∉ Finset.univ.image r})
        (y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1}),
        ze B R P P_out (H.comap (qo.symm ⟨r,x,y⟩)) =
          (if H.Adj x.1 y.1 then 342*qm (p x.1) (p y.1) else 0) +
          (∑ i:Fin 6,if H.Adj (r i) x.1 then 38*qm (p (r i)) (p x.1) else 0) +
          ((∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then qm (p (r i)) (p (r j)) else 0)-64*(B:ℤ)):=by
      intro x y
      have hy_nr:y.1 ∉ Finset.univ.image r:=mem_compl.1 (mem_erase.1 y.2).2
      have hmR:zT (H.comap (qo.symm ⟨r,x,y⟩)) R:=by
        intro i j;simp only[comap_adj,qV];exact hR i j
      have hm6:vl (H.comap (qo.symm ⟨r,x,y⟩)) 6=fun i=>decide (H.Adj x.1 (r i)):=by
        ext i;simp only[vl,comap_adj,jk,qV]
      have hm7:vl (H.comap (qo.symm ⟨r,x,y⟩)) 7=fun i=>decide (H.Adj y.1 (r i)):=by
        ext i;simp only[vl,comap_adj,jl,qV]
      unfold ze
      simp only[hmR,↓reduceIte,comap_adj,jk,jl,qV,
        hm6,hm7]
      rw[← hp_out x.1 x.2,←hp_out y.1 hy_nr]
      have hmid:(∑ i:Fin 6,if H.Adj (r i) x.1 then 38*qm (P i) (p x.1) else 0) =
          ∑ i:Fin 6,if H.Adj (r i) x.1 then 38*qm (p (r i)) (p x.1) else 0 :=
        sum_congr rfl fun i _=>by rw[hp_r i]
      have hrr:(∑ i:Fin 6,∑ j:Fin 6,if R.Adj i j then qm (P i) (P j) else 0) =
          ∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then qm (p (r i)) (p (r j)) else 0 :=
        sum_congr rfl fun i _=>sum_congr rfl fun j _=>by rw[hp_r i,hp_r j,←hR i j]
      rw[hmid,hrr];ring
    have hcard_r:(Finset.univ.image r).card=6:=by
      rw[card_image_of_injective _ r.injective,card_univ,Fintype.card_fin]
    have hcard_rc:((Finset.univ.image r)ᶜ).card=19:=by
      rw[card_compl,Fintype.card_fin,hcard_r]
    have hcard_x:Fintype.card {x:Fin 25 // x ∉ Finset.univ.image r}=19:=by
      rw[Fintype.card_subtype_compl,Fintype.card_coe,hcard_r,Fintype.card_fin]
    have hcard_y:∀ x:{x:Fin 25 // x ∉ Finset.univ.image r},
        Fintype.card {y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1}=18:=by
      intro x
      rw[Fintype.card_coe,card_erase_of_mem (mem_compl.2 x.2),hcard_rc]
    have hrew:(∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
        ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
          ze B R P P_out (H.comap (qo.symm ⟨r,x,y⟩))) =
        (∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
          ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
            if H.Adj x.1 y.1 then 342*qm (p x.1) (p y.1) else 0) +
        (∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
          ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
            ∑ i:Fin 6,if H.Adj (r i) x.1 then 38*qm (p (r i)) (p x.1) else 0) +
        (∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
          ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
            ((∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then qm (p (r i)) (p (r j)) else 0)-64*(B:ℤ))):=by
      simp_rw[hinner,sum_add_distrib]
    rw[hrew]
    have hp1:(∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
        ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
          if H.Adj x.1 y.1 then 342*qm (p x.1) (p y.1) else 0) =
        342*∑ x∈(Finset.univ.image r)ᶜ,∑ y∈(Finset.univ.image r)ᶜ,
          if H.Adj x y then qm (p x) (p y) else 0:=by
      rw[mul_sum,←Finset.sum_coe_sort (s:=(Finset.univ.image r)ᶜ)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x=>by simp) _ _ fun x=>?_
      have hy_sum:(∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
          if H.Adj x.1 y.1 then 342*qm (p x.1) (p y.1) else 0) =
          ∑ y∈((Finset.univ.image r)ᶜ).erase x.1,
            if H.Adj x.1 y then 342*qm (p x.1) (p y) else 0:=by
        rw[← Finset.sum_attach (((Finset.univ.image r)ᶜ).erase x.1)
          (fun y:Fin 25=>if H.Adj x.1 y then 342*qm (p x.1) (p y) else 0)]
        refine Finset.sum_congr ?_ (fun _ _=>rfl)
        ext y;simp
      rw[hy_sum,Finset.sum_erase_eq_sub (mem_compl.2 x.2)]
      simp only[SimpleGraph.irrefl,↓reduceIte,sub_zero,mul_sum,Equiv.subtypeEquivRight_apply_coe]
      refine sum_congr rfl fun y _=>?_
      split_ifs <;> ring
    have hp2:(∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
        ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
          ∑ i:Fin 6,if H.Adj (r i) x.1 then 38*qm (p (r i)) (p x.1) else 0) =
        342*((∑ u∈ Finset.univ.image r,∑ v∈(Finset.univ.image r)ᶜ,
            if H.Adj u v then qm (p u) (p v) else 0) +
          (∑ u∈(Finset.univ.image r)ᶜ,∑ v∈ Finset.univ.image r,
            if H.Adj u v then qm (p u) (p v) else 0)):=by
      have h1:(∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
          ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
            ∑ i:Fin 6,if H.Adj (r i) x.1 then 38*qm (p (r i)) (p x.1) else 0) =
          684*∑ x∈(Finset.univ.image r)ᶜ,∑ i:Fin 6,
            if H.Adj (r i) x then qm (p (r i)) (p x) else 0:=by
        have hconst:∀ x:{x:Fin 25 // x ∉ Finset.univ.image r},
            (∑ _:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
              ∑ i:Fin 6,if H.Adj (r i) x.1 then 38*qm (p (r i)) (p x.1) else 0) =
            18*∑ i:Fin 6,if H.Adj (r i) x.1 then 38*qm (p (r i)) (p x.1) else 0:=by
          intro x
          rw[sum_const,nsmul_eq_mul]
          have hc:(Finset.univ:Finset {y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1}).card=18:=by
            rw[Finset.card_univ];convert hcard_y x
          rw[hc];push_cast;rfl
        simp_rw[hconst]
        rw[← Finset.sum_coe_sort (s:=(Finset.univ.image r)ᶜ),mul_sum]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x=>by simp) _ _ fun x=>?_
        rw[mul_sum,mul_sum]
        refine sum_congr rfl fun i _=>?_
        simp only[Equiv.subtypeEquivRight_apply_coe]
        split_ifs <;> ring
      rw[h1]
      have hsym1:(∑ u∈ Finset.univ.image r,∑ v∈(Finset.univ.image r)ᶜ,
          if H.Adj u v then qm (p u) (p v) else 0) =
          ∑ x∈(Finset.univ.image r)ᶜ,∑ i:Fin 6,
            if H.Adj (r i) x then qm (p (r i)) (p x) else 0:=by
        rw[Finset.sum_comm]
        refine sum_congr rfl fun x _=>?_
        rw[Finset.sum_image (fun a _ b _ hab=>r.injective hab)]
      have hsym2:(∑ u∈(Finset.univ.image r)ᶜ,∑ v∈ Finset.univ.image r,
          if H.Adj u v then qm (p u) (p v) else 0) =
          ∑ x∈(Finset.univ.image r)ᶜ,∑ i:Fin 6,
            if H.Adj (r i) x then qm (p (r i)) (p x) else 0:=by
        refine sum_congr rfl fun x _=>?_
        rw[Finset.sum_image (fun a _ b _ hab=>r.injective hab)]
        refine sum_congr rfl fun i _=>?_
        by_cases hadj:H.Adj (r i) x
        · simp[hadj,(H.adj_comm _ _).1 hadj,jB]
        · have h2:¬ H.Adj x (r i):=fun h=>hadj ((H.adj_comm _ _).1 h)
          simp[hadj,h2]
      rw[hsym1,hsym2];ring
    have hp3:(∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
        ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
          ((∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then qm (p (r i)) (p (r j)) else 0)-64*(B:ℤ))) =
        342*((∑ u∈ Finset.univ.image r,∑ v∈ Finset.univ.image r,
          if H.Adj u v then qm (p u) (p v) else 0)-64*(B:ℤ)):=by
      have hconst1:∀ x:{x:Fin 25 // x ∉ Finset.univ.image r},
          (∑ _:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
            ((∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then qm (p (r i)) (p (r j)) else 0)-64*(B:ℤ))) =
          18*((∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then qm (p (r i)) (p (r j)) else 0)-64*(B:ℤ)):=by
        intro x
        rw[sum_const,nsmul_eq_mul]
        have hc:(Finset.univ:Finset {y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1}).card=18:=by
          rw[Finset.card_univ];convert hcard_y x
        rw[hc];norm_num
      simp_rw[hconst1]
      rw[sum_const,nsmul_eq_mul]
      have hcx:(Finset.univ:Finset {x:Fin 25 // x ∉ Finset.univ.image r}).card=19:=by
        rw[Finset.card_univ];convert hcard_x
      rw[hcx]
      have hrr:(∑ u∈ Finset.univ.image r,∑ v∈ Finset.univ.image r,
          if H.Adj u v then qm (p u) (p v) else 0) =
          ∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then qm (p (r i)) (p (r j)) else 0:=by
        rw[Finset.sum_image (fun a _ b _ hab=>r.injective hab)]
        refine sum_congr rfl fun i _=>?_
        rw[Finset.sum_image (fun a _ b _ hab=>r.injective hab)]
      rw[hrr];push_cast;ring
    have hsplitQ:zJ H p =
        (∑ u∈ Finset.univ.image r,∑ v∈ Finset.univ.image r,
          if H.Adj u v then qm (p u) (p v) else 0) +
        (∑ u∈ Finset.univ.image r,∑ v∈(Finset.univ.image r)ᶜ,
          if H.Adj u v then qm (p u) (p v) else 0) +
        (∑ u∈(Finset.univ.image r)ᶜ,∑ v∈ Finset.univ.image r,
          if H.Adj u v then qm (p u) (p v) else 0) +
        (∑ u∈(Finset.univ.image r)ᶜ,∑ v∈(Finset.univ.image r)ᶜ,
          if H.Adj u v then qm (p u) (p v) else 0):=by
      unfold zJ
      have hu:=(Finset.sum_add_sum_compl (Finset.univ.image r)
        (fun u=>∑ v:Fin 25,if H.Adj u v then qm (p u) (p v) else 0)).symm
      rw[hu]
      have hv1:∀ u:Fin 25,(∑ v:Fin 25,if H.Adj u v then qm (p u) (p v) else 0) =
          (∑ v∈ Finset.univ.image r,if H.Adj u v then qm (p u) (p v) else 0) +
          (∑ v∈(Finset.univ.image r)ᶜ,if H.Adj u v then qm (p u) (p v) else 0) :=
        fun u=>(Finset.sum_add_sum_compl (Finset.univ.image r) _).symm
      simp_rw[hv1,sum_add_distrib];ring
    rw[hp1,hp2,hp3]
    linarith
  · refine le_of_eq (Eq.symm (sum_eq_zero fun x _=>sum_eq_zero fun y _=>?_))
    have hnot:¬ zT (H.comap (qo.symm ⟨r,x,y⟩)) R:=by
      intro hm;apply hR;intro i j;simpa only[comap_adj,qV] using hm i j
    simp[ze,hnot]
noncomputable def qT (R:SimpleGraph (Fin 6)) (a b:ℤ) (G:SimpleGraph (Fin 8)):ℤ :=
  if zT G R then
    a*((if G.Adj 6 7 then (342:ℤ) else 0) +
         (∑ i:Fin 6,if G.Adj ⟨i.val,by omega⟩ 6 then (38:ℤ) else 0) +
         (∑ i:Fin 6,∑ j:Fin 6,if R.Adj i j then (1:ℤ) else 0))+b
  else 0
lemma xy (H:SimpleGraph (Fin 25)) (R:SimpleGraph (Fin 6)) (a b:ℤ)
    (hab:0≤ a*(vol25 H:ℤ)+b) :
    0≤ ∑ g:Fin 8↪Fin 25,qT R a b (H.comap g):=by
  have hsp:=Fintype.sum_equiv (qo (N:=25))
    (fun g:Fin 8↪Fin 25=>qT R a b (H.comap g))
    (fun q=>qT R a b (H.comap (qo.symm q)))
    (fun g=>by simp)
  rw[hsp,Fintype.sum_sigma]
  refine sum_nonneg fun r _=>?_
  rw[Fintype.sum_sigma]
  by_cases hR:∀ i j:Fin 6,H.Adj (r i) (r j)↔R.Adj i j
  · have hinner:∀ (x:{x:Fin 25 // x ∉ Finset.univ.image r})
        (y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1}),
        qT R a b (H.comap (qo.symm ⟨r,x,y⟩)) =
          a*(if H.Adj x.1 y.1 then (342:ℤ) else 0) +
          a*(∑ i:Fin 6,if H.Adj (r i) x.1 then (38:ℤ) else 0) +
          (a*(∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then (1:ℤ) else 0)+b):=by
      intro x y
      have hmR:zT (H.comap (qo.symm ⟨r,x,y⟩)) R:=by
        intro i j;simp only[comap_adj,qV];exact hR i j
      unfold qT
      simp only[hmR,↓reduceIte,comap_adj,jk,jl,qV]
      have hrr:(∑ i:Fin 6,∑ j:Fin 6,if R.Adj i j then (1:ℤ) else 0) =
          ∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then (1:ℤ) else 0 :=
        sum_congr rfl fun i _=>sum_congr rfl fun j _=>by rw[← hR i j]
      rw[hrr];ring
    have hcard_r:(Finset.univ.image r).card=6:=by
      rw[card_image_of_injective _ r.injective,card_univ,Fintype.card_fin]
    have hcard_rc:((Finset.univ.image r)ᶜ).card=19:=by
      rw[card_compl,Fintype.card_fin,hcard_r]
    have hcard_x:Fintype.card {x:Fin 25 // x ∉ Finset.univ.image r}=19:=by
      rw[Fintype.card_subtype_compl,Fintype.card_coe,hcard_r,Fintype.card_fin]
    have hcard_y:∀ x:{x:Fin 25 // x ∉ Finset.univ.image r},
        Fintype.card {y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1}=18:=by
      intro x
      rw[Fintype.card_coe,card_erase_of_mem (mem_compl.2 x.2),hcard_rc]
    have hrew:(∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
        ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
          qT R a b (H.comap (qo.symm ⟨r,x,y⟩))) =
        (∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
          ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
            a*(if H.Adj x.1 y.1 then (342:ℤ) else 0)) +
        (∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
          ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
            a*(∑ i:Fin 6,if H.Adj (r i) x.1 then (38:ℤ) else 0)) +
        (∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
          ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
            (a*(∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then (1:ℤ) else 0)+b)):=by
      simp_rw[hinner]
      rw[← sum_add_distrib,←sum_add_distrib]
      refine sum_congr rfl fun x _=>?_
      rw[← sum_add_distrib,←sum_add_distrib]
    rw[hrew]
    have hp1:(∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
        ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
          a*(if H.Adj x.1 y.1 then (342:ℤ) else 0)) =
        342*a*∑ x∈(Finset.univ.image r)ᶜ,∑ y∈(Finset.univ.image r)ᶜ,
          if H.Adj x y then (1:ℤ) else 0:=by
      rw[mul_sum,←Finset.sum_coe_sort (s:=(Finset.univ.image r)ᶜ)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x=>by simp) _ _ fun x=>?_
      have hy_sum:(∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
          a*(if H.Adj x.1 y.1 then (342:ℤ) else 0)) =
          ∑ y∈((Finset.univ.image r)ᶜ).erase x.1,
            a*(if H.Adj x.1 y then (342:ℤ) else 0):=by
        rw[← Finset.sum_attach (((Finset.univ.image r)ᶜ).erase x.1)
          (fun y:Fin 25=>a*(if H.Adj x.1 y then (342:ℤ) else 0))]
        refine Finset.sum_congr ?_ (fun _ _=>rfl)
        ext y;simp
      rw[hy_sum,Finset.sum_erase_eq_sub (mem_compl.2 x.2)]
      simp only[SimpleGraph.irrefl,↓reduceIte,mul_zero,sub_zero,mul_sum,Equiv.subtypeEquivRight_apply_coe]
      refine sum_congr rfl fun y _=>by split_ifs <;> ring
    have hp2:(∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
        ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
          a*(∑ i:Fin 6,if H.Adj (r i) x.1 then (38:ℤ) else 0)) =
        342*a*((∑ u∈ Finset.univ.image r,∑ v∈(Finset.univ.image r)ᶜ,
            if H.Adj u v then (1:ℤ) else 0) +
          (∑ u∈(Finset.univ.image r)ᶜ,∑ v∈ Finset.univ.image r,
            if H.Adj u v then (1:ℤ) else 0)):=by
      have h1:(∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
          ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
            a*(∑ i:Fin 6,if H.Adj (r i) x.1 then (38:ℤ) else 0)) =
          684*a*∑ x∈(Finset.univ.image r)ᶜ,∑ i:Fin 6,
            if H.Adj (r i) x then (1:ℤ) else 0:=by
        have hconst:∀ x:{x:Fin 25 // x ∉ Finset.univ.image r},
            (∑ _:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
              a*(∑ i:Fin 6,if H.Adj (r i) x.1 then (38:ℤ) else 0)) =
            18*(a*(∑ i:Fin 6,if H.Adj (r i) x.1 then (38:ℤ) else 0)):=by
          intro x
          rw[sum_const,nsmul_eq_mul]
          have hc:(Finset.univ:Finset {y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1}).card=18:=by
            rw[Finset.card_univ];convert hcard_y x
          rw[hc];push_cast;rfl
        simp_rw[hconst]
        rw[← Finset.sum_coe_sort (s:=(Finset.univ.image r)ᶜ),mul_sum]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x=>by simp) _ _ fun x=>?_
        rw[mul_sum,mul_sum,mul_sum]
        refine sum_congr rfl fun i _=>?_
        simp only[Equiv.subtypeEquivRight_apply_coe]
        split_ifs <;> ring
      rw[h1]
      have hsym1:(∑ u∈ Finset.univ.image r,∑ v∈(Finset.univ.image r)ᶜ,
          if H.Adj u v then (1:ℤ) else 0) =
          ∑ x∈(Finset.univ.image r)ᶜ,∑ i:Fin 6,
            if H.Adj (r i) x then (1:ℤ) else 0:=by
        rw[Finset.sum_comm]
        refine sum_congr rfl fun x _=>?_
        rw[Finset.sum_image (fun a _ b _ hab=>r.injective hab)]
      have hsym2:(∑ u∈(Finset.univ.image r)ᶜ,∑ v∈ Finset.univ.image r,
          if H.Adj u v then (1:ℤ) else 0) =
          ∑ x∈(Finset.univ.image r)ᶜ,∑ i:Fin 6,
            if H.Adj (r i) x then (1:ℤ) else 0:=by
        refine sum_congr rfl fun x _=>?_
        rw[Finset.sum_image (fun a _ b _ hab=>r.injective hab)]
        refine sum_congr rfl fun i _=>?_
        by_cases hadj:H.Adj (r i) x
        · simp[hadj,(H.adj_comm _ _).1 hadj]
        · have h2:¬ H.Adj x (r i):=fun h=>hadj ((H.adj_comm _ _).1 h)
          simp[hadj,h2]
      rw[hsym1,hsym2];ring
    have hp3:(∑ x:{x:Fin 25 // x ∉ Finset.univ.image r},
        ∑ y:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
          (a*(∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then (1:ℤ) else 0)+b)) =
        342*(a*(∑ u∈ Finset.univ.image r,∑ v∈ Finset.univ.image r,
          if H.Adj u v then (1:ℤ) else 0)+b):=by
      have hconst1:∀ x:{x:Fin 25 // x ∉ Finset.univ.image r},
          (∑ _:{y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1},
            (a*(∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then (1:ℤ) else 0)+b)) =
          18*(a*(∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then (1:ℤ) else 0)+b):=by
        intro x
        rw[sum_const,nsmul_eq_mul]
        have hc:(Finset.univ:Finset {y:Fin 25 // y∈((Finset.univ.image r)ᶜ).erase x.1}).card=18:=by
          rw[Finset.card_univ];convert hcard_y x
        rw[hc];norm_num
      simp_rw[hconst1]
      rw[sum_const,nsmul_eq_mul]
      have hcx:(Finset.univ:Finset {x:Fin 25 // x ∉ Finset.univ.image r}).card=19:=by
        rw[Finset.card_univ];convert hcard_x
      rw[hcx]
      have hrr:(∑ u∈ Finset.univ.image r,∑ v∈ Finset.univ.image r,
          if H.Adj u v then (1:ℤ) else 0) =
          ∑ i:Fin 6,∑ j:Fin 6,if H.Adj (r i) (r j) then (1:ℤ) else 0:=by
        rw[Finset.sum_image (fun a _ b _ hab=>r.injective hab)]
        refine sum_congr rfl fun i _=>?_
        rw[Finset.sum_image (fun a _ b _ hab=>r.injective hab)]
      rw[hrr];push_cast;ring
    have hsplitV:(vol25 H:ℤ) =
        (∑ u∈ Finset.univ.image r,∑ v∈ Finset.univ.image r,
          if H.Adj u v then (1:ℤ) else 0) +
        (∑ u∈ Finset.univ.image r,∑ v∈(Finset.univ.image r)ᶜ,
          if H.Adj u v then (1:ℤ) else 0) +
        (∑ u∈(Finset.univ.image r)ᶜ,∑ v∈ Finset.univ.image r,
          if H.Adj u v then (1:ℤ) else 0) +
        (∑ u∈(Finset.univ.image r)ᶜ,∑ v∈(Finset.univ.image r)ᶜ,
          if H.Adj u v then (1:ℤ) else 0):=by
      have hvc:(vol25 H:ℤ)=∑ u:Fin 25,∑ v:Fin 25,if H.Adj u v then (1:ℤ) else 0:=by
        unfold vol25;push_cast;rfl
      rw[hvc]
      have hu:=(Finset.sum_add_sum_compl (Finset.univ.image r)
        (fun u=>∑ v:Fin 25,if H.Adj u v then (1:ℤ) else 0)).symm
      rw[hu]
      have hv1:∀ u:Fin 25,(∑ v:Fin 25,if H.Adj u v then (1:ℤ) else 0) =
          (∑ v∈ Finset.univ.image r,if H.Adj u v then (1:ℤ) else 0) +
          (∑ v∈(Finset.univ.image r)ᶜ,if H.Adj u v then (1:ℤ) else 0) :=
        fun u=>(Finset.sum_add_sum_compl (Finset.univ.image r) _).symm
      simp_rw[hv1,sum_add_distrib];ring
    rw[hp1,hp2,hp3]
    have heq:342*a*(∑ x∈(Finset.univ.image r)ᶜ,∑ y∈(Finset.univ.image r)ᶜ,if H.Adj x y then (1:ℤ) else 0) +
        342*a*((∑ u∈ Finset.univ.image r,∑ v∈(Finset.univ.image r)ᶜ,if H.Adj u v then (1:ℤ) else 0) +
          (∑ u∈(Finset.univ.image r)ᶜ,∑ v∈ Finset.univ.image r,if H.Adj u v then (1:ℤ) else 0)) +
        342*(a*(∑ u∈ Finset.univ.image r,∑ v∈ Finset.univ.image r,if H.Adj u v then (1:ℤ) else 0)+b) =
        342*(a*(vol25 H:ℤ)+b):=by rw[hsplitV];ring
    rw[heq]
    linarith
  · refine le_of_eq (Eq.symm (sum_eq_zero fun x _=>sum_eq_zero fun y _=>?_))
    have hnot:¬ zT (H.comap (qo.symm ⟨r,x,y⟩)) R:=by
      intro hm;apply hR;intro i j;simpa only[comap_adj,qV] using hm i j
    simp[qT,hnot]
def qJ (s d:ℕ):Finset (Fin 8) :=
  univ.filter (fun i:Fin 8=>s≤ i.val∧i.val< s+d)
def qK (s d t:ℕ):Finset (Fin 8) :=
  univ.filter (fun i:Fin 8 =>
    (s≤ i.val∧i.val< s+t)∨(s+d≤ i.val∧i.val< s+2*d- t))
def vm (s:ℕ):Finset (Fin 8) :=
  univ.filter (fun i:Fin 8=>s≤ i.val)
def j9 (d t:ℕ):ℤ :=
  ((Nat.choose d t*Nat.descFactorial d t*Nat.descFactorial (17+d) (d- t):ℕ):ℤ)
def ql (d t:ℕ):ℤ :=
  ((Nat.factorial d*Nat.factorial d*Nat.factorial t*Nat.descFactorial (17+d) (d- t):ℕ):ℤ)
def vZ :
    ∀ d:Fin 5,∀ t:Fin 5,t.val≤ d.val →
      let s:=8-2*d.val
      (qJ s d.val).card=d.val ∧
      (qK s d.val t.val).card=d.val ∧
      (qJ s d.val∩qK s d.val t.val).card=t.val ∧
      (qJ s d.val \ qK s d.val t.val).card=d.val- t.val ∧
      (qK s d.val t.val \ qJ s d.val).card=d.val- t.val ∧
      (vm s \ (qJ s d.val∪qK s d.val t.val)).card=t.val:=by
  decide +kernel
def xO :
    ∀ d:Fin 5,∀ t:Fin 5,t.val≤ d.val →
      j9 d.val t.val *
        ((Nat.factorial t.val*Nat.factorial (d.val- t.val)*Nat.factorial (d.val- t.val) *
          Nat.descFactorial (17+t.val) t.val:ℕ):ℤ) =
      ((Nat.factorial d.val*Nat.factorial d.val*Nat.descFactorial (17+d.val) d.val:ℕ):ℤ):=by
  decide +kernel
def xX :
    ∀ d:Fin 5,∀ t:Fin 5,t.val≤ d.val →
      j9 d.val t.val *
        ((Nat.factorial t.val*Nat.factorial (d.val- t.val)*Nat.factorial (d.val- t.val) *
          Nat.descFactorial t.val t.val:ℕ):ℤ) =
      ql d.val t.val:=by
  decide +kernel
lemma xj {N s d t:ℕ} (hsd:s+2*d=8) (h8N:8≤ N) (htd:t≤ d)
    (r:Fin s↪Fin N) (A B:Finset (Fin N))
    (hA:A∈((Finset.univ.image r)ᶜ).powersetCard d)
    (hB:B∈((Finset.univ.image r)ᶜ).powersetCard d)
    (hAB:(A∩B).card=t) :
    ((univ:Finset (Fin 8↪Fin N)).filter (fun g:Fin 8↪Fin N =>
        (∀ i:Fin s,g ⟨i.val,by omega⟩=r i) ∧
        (qJ s d).image g=A∧(qK s d t).image g=B)).card =
      Nat.factorial t*Nat.factorial (d- t)*Nat.factorial (d- t) *
        Nat.descFactorial (N-8+t) t:=by
  have hd5:d<5:=by omega
  have ht5:t<5:=by omega
  have hs_eq:s=8-2*d:=by omega
  have hcards:=vZ ⟨d,hd5⟩ ⟨t,ht5⟩ htd
  simp only[← hs_eq] at hcards
  obtain ⟨hIc,hJc,hD1c,hD2c,hD3c,hD4c⟩:=hcards
  let S_r:Finset (Fin N):=(Finset.univ.image r)ᶜ
  have hAs:A⊆ S_r:=(mem_powersetCard.1 hA).1
  have hAc:A.card=d:=(mem_powersetCard.1 hA).2
  have hBs:B⊆ S_r:=(mem_powersetCard.1 hB).1
  have hBc:B.card=d:=(mem_powersetCard.1 hB).2
  let D1:=qJ s d∩qK s d t
  let D2:=qJ s d \ qK s d t
  let D3:=qK s d t \ qJ s d
  let D4:=vm s \ (qJ s d∪qK s d t)
  let C1:=A∩B
  let C2:=A \ B
  let C3:=B \ A
  let C4:=S_r \ (A∪B)
  have hC1c:C1.card=t:=hAB
  have hC2c:C2.card=d- t:=by
    change (A \ B).card=d- t
    have:=card_sdiff_add_card_inter A B;omega
  have hC3c:C3.card=d- t:=by
    change (B \ A).card=d- t
    have:=card_sdiff_add_card_inter B A;rw[inter_comm] at this;omega
  have hABu:(A∪B).card=2*d- t:=by
    have:=card_union_add_card_inter A B;omega
  have hSr_c:S_r.card=N- s:=by
    simp only[S_r,card_compl,Fintype.card_fin,card_image_of_injective _ r.injective,card_univ]
  have hC4c:C4.card=N-8+t:=by
    change (S_r \ (A∪B)).card=N-8+t
    have hsub:A∪B⊆ S_r:=union_subset hAs hBs
    have:=card_sdiff_add_card_eq_card hsub
    omega
  let Fib:Finset (Fin 8↪Fin N) :=
    (univ:Finset (Fin 8↪Fin N)).filter (fun g:Fin 8↪Fin N =>
      (∀ i:Fin s,g ⟨i.val,by omega⟩=r i) ∧
      (qJ s d).image g=A∧(qK s d t).image g=B)
  let e:{g:Fin 8↪Fin N // g∈ Fib} ≃
      (↥D1↪↥C1)×(↥D2↪↥C2)×(↥D3↪↥C3)×(↥D4↪↥C4) :=
    { toFun:=fun ⟨g,hg⟩ =>
        have hg':=(mem_filter.1 hg).2
        have hgr:=hg'.1
        have hgI:=hg'.2.1
        have hgJ:=hg'.2.2
        have hmem1:∀ x:↥D1,g x.1∈ C1:=fun ⟨x,hx⟩=>by
          rcases mem_inter.1 hx with ⟨hxI,hxJ⟩
          exact mem_inter.2 ⟨hgI ▸ mem_image_of_mem g hxI,hgJ ▸ mem_image_of_mem g hxJ⟩
        have hmem2:∀ x:↥D2,g x.1∈ C2:=fun ⟨x,hx⟩=>by
          rcases mem_sdiff.1 hx with ⟨hxI,hxJ⟩
          refine mem_sdiff.2 ⟨hgI ▸ mem_image_of_mem g hxI,fun hB'=>hxJ ?_⟩
          rw[← hgJ] at hB';rcases mem_image.1 hB' with ⟨y,hyJ,hyx⟩
          have hxy:y=x:=g.injective hyx;exact hxy ▸ hyJ
        have hmem3:∀ x:↥D3,g x.1∈ C3:=fun ⟨x,hx⟩=>by
          rcases mem_sdiff.1 hx with ⟨hxJ,hxI⟩
          refine mem_sdiff.2 ⟨hgJ ▸ mem_image_of_mem g hxJ,fun hA'=>hxI ?_⟩
          rw[← hgI] at hA';rcases mem_image.1 hA' with ⟨y,hyI,hyx⟩
          have hxy:y=x:=g.injective hyx;exact hxy ▸ hyI
        have hmem4:∀ x:↥D4,g x.1∈ C4:=fun ⟨x,hx⟩=>by
          rcases mem_sdiff.1 hx with ⟨hxR,hxIJ⟩
          have hxs:s≤ x.val:=(mem_filter.1 hxR).2
          refine mem_sdiff.2 ⟨mem_compl.2 fun hmr=>?_,fun hu=>hxIJ ?_⟩
          · rcases mem_image.1 hmr with ⟨i,_,hi⟩
            rw[← hgr i] at hi
            have hval:=congrArg Fin.val (g.injective hi)
            simp only at hval
            have hi':=i.isLt;omega
          · rcases mem_union.1 hu with hA' | hB'
            · rw[← hgI] at hA';rcases mem_image.1 hA' with ⟨y,hyI,hyx⟩
              have hxy:y=x:=g.injective hyx;exact mem_union_left _ (hxy ▸ hyI)
            · rw[← hgJ] at hB';rcases mem_image.1 hB' with ⟨y,hyJ,hyx⟩
              have hxy:y=x:=g.injective hyx;exact mem_union_right _ (hxy ▸ hyJ)
        (⟨fun x=>⟨g x.1,hmem1 x⟩,fun a b h=>Subtype.ext (g.injective (congrArg Subtype.val h))⟩,
         ⟨fun x=>⟨g x.1,hmem2 x⟩,fun a b h=>Subtype.ext (g.injective (congrArg Subtype.val h))⟩,
         ⟨fun x=>⟨g x.1,hmem3 x⟩,fun a b h=>Subtype.ext (g.injective (congrArg Subtype.val h))⟩,
         ⟨fun x=>⟨g x.1,hmem4 x⟩,fun a b h=>Subtype.ext (g.injective (congrArg Subtype.val h))⟩)
      invFun:=fun ⟨f1,f2,f3,f4⟩ =>
        let fn:Fin 8→ Fin N:=fun x =>
          if h0:x.val< s then r ⟨x.val,h0⟩
          else if h1:x∈ D1 then (f1 ⟨x,h1⟩).1
          else if h2:x∈ D2 then (f2 ⟨x,h2⟩).1
          else if h3:x∈ D3 then (f3 ⟨x,h3⟩).1
          else (f4 ⟨x,mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _,by omega⟩,fun hu=>by
            rcases mem_union.1 hu with hI | hJ
            · by_cases hJ':x∈ qK s d t
              · exact h1 (mem_inter.2 ⟨hI,hJ'⟩)
              · exact h2 (mem_sdiff.2 ⟨hI,hJ'⟩)
            · by_cases hI':x∈ qJ s d
              · exact h1 (mem_inter.2 ⟨hI',hJ⟩)
              · exact h3 (mem_sdiff.2 ⟨hJ,hI'⟩)⟩⟩).1
        have hfn_r:∀ x:Fin 8,(h0:x.val< s)→ fn x∈ Finset.univ.image r:=fun x h0=>by
          simp only[fn,h0,↓reduceDIte];exact mem_image_of_mem r (mem_univ _)
        have hfn_1:∀ x:Fin 8,¬ x.val< s→ (h1:x∈ D1)→ fn x∈ C1:=fun x h0 h1=>by
          simp only[fn,h0,h1,↓reduceDIte];exact (f1 ⟨x,h1⟩).2
        have hfn_2:∀ x:Fin 8,¬ x.val< s→ x ∉ D1→ (h2:x∈ D2)→ fn x∈ C2:=fun x h0 h1 h2=>by
          simp only[fn,h0,h1,h2,↓reduceDIte];exact (f2 ⟨x,h2⟩).2
        have hfn_3:∀ x:Fin 8,¬ x.val< s→ x ∉ D1→ x ∉ D2→ (h3:x∈ D3)→ fn x∈ C3:=fun x h0 h1 h2 h3=>by
          simp only[fn,h0,h1,h2,h3,↓reduceDIte];exact (f3 ⟨x,h3⟩).2
        have hfn_4:∀ x:Fin 8,¬ x.val< s→ x ∉ D1→ x ∉ D2→ x ∉ D3→ fn x∈ C4:=fun x h0 h1 h2 h3=>by
          simp only[fn,h0,h1,h2,h3,↓reduceDIte];exact (f4 _).2
        have hdisj:∀ y:Fin N,
            (y∈ C1→ y ∉ Finset.univ.image r) ∧
            (y∈ C2→ y ∉ Finset.univ.image r∧y ∉ C1) ∧
            (y∈ C3→ y ∉ Finset.univ.image r∧y ∉ C1∧y ∉ C2) ∧
            (y∈ C4→ y ∉ Finset.univ.image r∧y ∉ C1∧y ∉ C2∧y ∉ C3):=fun y =>
          ⟨fun h=>mem_compl.1 (hAs (mem_inter.1 h).1),
           fun h=>⟨mem_compl.1 (hAs (mem_sdiff.1 h).1),fun h1=>(mem_sdiff.1 h).2 (mem_inter.1 h1).2⟩,
           fun h=>⟨mem_compl.1 (hBs (mem_sdiff.1 h).1),fun h1=>(mem_sdiff.1 h).2 (mem_inter.1 h1).1,
             fun h2=>(mem_sdiff.1 h).2 (mem_sdiff.1 h2).1⟩,
           fun h=>⟨mem_compl.1 (mem_sdiff.1 h).1,
             fun h1=>(mem_sdiff.1 h).2 (mem_union_left _ (mem_inter.1 h1).1),
             fun h2=>(mem_sdiff.1 h).2 (mem_union_left _ (mem_sdiff.1 h2).1),
             fun h3=>(mem_sdiff.1 h).2 (mem_union_right _ (mem_sdiff.1 h3).1)⟩⟩
        have hinj:Function.Injective fn:=by
          intro a b hab
          by_cases ha0:a.val< s <;> by_cases hb0:b.val< s
          · simp only[fn,ha0,hb0,↓reduceDIte] at hab
            exact Fin.ext (Fin.mk.inj (r.injective hab))
          · exfalso
            have har:=hfn_r a ha0
            by_cases hb1:b∈ D1
            · exact (hdisj (fn b)).1 (hfn_1 b hb0 hb1) (hab ▸ har)
            · by_cases hb2:b∈ D2
              · exact ((hdisj (fn b)).2.1 (hfn_2 b hb0 hb1 hb2)).1 (hab ▸ har)
              · by_cases hb3:b∈ D3
                · exact ((hdisj (fn b)).2.2.1 (hfn_3 b hb0 hb1 hb2 hb3)).1 (hab ▸ har)
                · exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).1 (hab ▸ har)
          · exfalso
            have hbr:=hfn_r b hb0
            by_cases ha1:a∈ D1
            · exact (hdisj (fn a)).1 (hfn_1 a ha0 ha1) (hab.symm ▸ hbr)
            · by_cases ha2:a∈ D2
              · exact ((hdisj (fn a)).2.1 (hfn_2 a ha0 ha1 ha2)).1 (hab.symm ▸ hbr)
              · by_cases ha3:a∈ D3
                · exact ((hdisj (fn a)).2.2.1 (hfn_3 a ha0 ha1 ha2 ha3)).1 (hab.symm ▸ hbr)
                · exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).1 (hab.symm ▸ hbr)
          · by_cases ha1:a∈ D1 <;> by_cases hb1:b∈ D1
            · simp only[fn,ha0,hb0,ha1,hb1,↓reduceDIte] at hab
              exact congrArg Subtype.val (f1.injective (Subtype.ext hab))
            · exfalso
              have ha':=hfn_1 a ha0 ha1
              by_cases hb2:b∈ D2
              · exact ((hdisj (fn b)).2.1 (hfn_2 b hb0 hb1 hb2)).2 (hab ▸ ha')
              · by_cases hb3:b∈ D3
                · exact ((hdisj (fn b)).2.2.1 (hfn_3 b hb0 hb1 hb2 hb3)).2.1 (hab ▸ ha')
                · exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).2.1 (hab ▸ ha')
            · exfalso
              have hb':=hfn_1 b hb0 hb1
              by_cases ha2:a∈ D2
              · exact ((hdisj (fn a)).2.1 (hfn_2 a ha0 ha1 ha2)).2 (hab.symm ▸ hb')
              · by_cases ha3:a∈ D3
                · exact ((hdisj (fn a)).2.2.1 (hfn_3 a ha0 ha1 ha2 ha3)).2.1 (hab.symm ▸ hb')
                · exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).2.1 (hab.symm ▸ hb')
            · by_cases ha2:a∈ D2 <;> by_cases hb2:b∈ D2
              · simp only[fn,ha0,hb0,ha1,hb1,ha2,hb2,↓reduceDIte] at hab
                exact congrArg Subtype.val (f2.injective (Subtype.ext hab))
              · exfalso
                have ha':=hfn_2 a ha0 ha1 ha2
                by_cases hb3:b∈ D3
                · exact ((hdisj (fn b)).2.2.1 (hfn_3 b hb0 hb1 hb2 hb3)).2.2 (hab ▸ ha')
                · exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).2.2.1 (hab ▸ ha')
              · exfalso
                have hb':=hfn_2 b hb0 hb1 hb2
                by_cases ha3:a∈ D3
                · exact ((hdisj (fn a)).2.2.1 (hfn_3 a ha0 ha1 ha2 ha3)).2.2 (hab.symm ▸ hb')
                · exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).2.2.1 (hab.symm ▸ hb')
              · by_cases ha3:a∈ D3 <;> by_cases hb3:b∈ D3
                · simp only[fn,ha0,hb0,ha1,hb1,ha2,hb2,ha3,hb3,↓reduceDIte] at hab
                  exact congrArg Subtype.val (f3.injective (Subtype.ext hab))
                · exfalso
                  exact ((hdisj (fn b)).2.2.2 (hfn_4 b hb0 hb1 hb2 hb3)).2.2.2 (hab ▸ hfn_3 a ha0 ha1 ha2 ha3)
                · exfalso
                  exact ((hdisj (fn a)).2.2.2 (hfn_4 a ha0 ha1 ha2 ha3)).2.2.2 (hab.symm ▸ hfn_3 b hb0 hb1 hb2 hb3)
                · simp only[fn,ha0,hb0,ha1,hb1,ha2,hb2,ha3,hb3,↓reduceDIte] at hab
                  exact congrArg Subtype.val (f4.injective (Subtype.ext hab))
        let g:Fin 8↪Fin N:=⟨fn,hinj⟩
        have hIsub:(qJ s d).image g⊆ A:=by
          intro y hy;rcases mem_image.1 hy with ⟨x,hxI,rfl⟩
          have hx0:¬ x.val< s:=by have:=(mem_filter.1 hxI).2.1;omega
          by_cases hxJ:x∈ qK s d t
          · exact (mem_inter.1 (hfn_1 x hx0 (mem_inter.2 ⟨hxI,hxJ⟩))).1
          · exact (mem_sdiff.1 (hfn_2 x hx0 (fun h=>hxJ (mem_inter.1 h).2) (mem_sdiff.2 ⟨hxI,hxJ⟩))).1
        have hJsub:(qK s d t).image g⊆ B:=by
          intro y hy;rcases mem_image.1 hy with ⟨x,hxJ,rfl⟩
          have hx0:¬ x.val< s:=by
            have:=(mem_filter.1 hxJ).2;rcases this with h | h <;> omega
          by_cases hxI:x∈ qJ s d
          · exact (mem_inter.1 (hfn_1 x hx0 (mem_inter.2 ⟨hxI,hxJ⟩))).2
          · exact (mem_sdiff.1 (hfn_3 x hx0 (fun h=>hxI (mem_inter.1 h).1)
              (fun h=>hxI (mem_sdiff.1 h).1) (mem_sdiff.2 ⟨hxJ,hxI⟩))).1
        ⟨g,mem_filter.2 ⟨mem_univ _,
          fun i=>by simp[g,fn,i.isLt],
          eq_of_subset_of_card_le hIsub (by rw[card_image_of_injective _ g.injective,hIc,hAc]),
          eq_of_subset_of_card_le hJsub (by rw[card_image_of_injective _ g.injective,hJc,hBc])⟩⟩
      left_inv:=fun ⟨g,hg⟩=>by
        apply Subtype.ext;apply Function.Embedding.ext;intro x
        have hgr:=(mem_filter.1 hg).2.1
        change (if h0:x.val< s then r ⟨x.val,h0⟩
          else if h1:x∈ D1 then g x
          else if h2:x∈ D2 then g x
          else if h3:x∈ D3 then g x
          else g x)=g x
        by_cases h0:x.val< s
        · simp only[h0,↓reduceDIte]
          exact (hgr ⟨x.val,h0⟩).symm.trans (congrArg g (Fin.ext rfl))
        · simp only[h0,↓reduceDIte];split_ifs <;> rfl
      right_inv:=fun ⟨f1,f2,f3,f4⟩=>by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · apply Function.Embedding.ext;intro ⟨x,hx⟩;apply Subtype.ext
          have h0:¬ x.val< s:=by have:=(mem_filter.1 (mem_inter.1 hx).1).2.1;omega
          change (if h0':x.val< s then r ⟨x.val,h0'⟩
            else if h1:x∈ D1 then (f1 ⟨x,h1⟩).1
            else if h2:x∈ D2 then (f2 ⟨x,h2⟩).1
            else if h3:x∈ D3 then (f3 ⟨x,h3⟩).1
            else (f4 _).1)=(f1 ⟨x,hx⟩).1
          simp only[h0,hx,↓reduceDIte]
        · apply Function.Embedding.ext;intro ⟨x,hx⟩;apply Subtype.ext
          have h0:¬ x.val< s:=by have:=(mem_filter.1 (mem_sdiff.1 hx).1).2.1;omega
          have h1:x ∉ D1:=fun h=>(mem_sdiff.1 hx).2 (mem_inter.1 h).2
          change (if h0':x.val< s then r ⟨x.val,h0'⟩
            else if h1':x∈ D1 then (f1 ⟨x,h1'⟩).1
            else if h2:x∈ D2 then (f2 ⟨x,h2⟩).1
            else if h3:x∈ D3 then (f3 ⟨x,h3⟩).1
            else (f4 _).1)=(f2 ⟨x,hx⟩).1
          simp only[h0,h1,hx,↓reduceDIte]
        · apply Function.Embedding.ext;intro ⟨x,hx⟩;apply Subtype.ext
          have h0:¬ x.val< s:=by
            have:=(mem_filter.1 (mem_sdiff.1 hx).1).2;rcases this with h | h <;> omega
          have h1:x ∉ D1:=fun h=>(mem_sdiff.1 hx).2 (mem_inter.1 h).1
          have h2:x ∉ D2:=fun h=>(mem_sdiff.1 hx).2 (mem_sdiff.1 h).1
          change (if h0':x.val< s then r ⟨x.val,h0'⟩
            else if h1':x∈ D1 then (f1 ⟨x,h1'⟩).1
            else if h2':x∈ D2 then (f2 ⟨x,h2'⟩).1
            else if h3:x∈ D3 then (f3 ⟨x,h3⟩).1
            else (f4 _).1)=(f3 ⟨x,hx⟩).1
          simp only[h0,h1,h2,hx,↓reduceDIte]
        · apply Function.Embedding.ext;intro ⟨x,hx⟩;apply Subtype.ext
          have h0:¬ x.val< s:=by have:=(mem_filter.1 (mem_sdiff.1 hx).1).2;omega
          have h1:x ∉ D1:=fun h=>(mem_sdiff.1 hx).2 (mem_union_left _ (mem_inter.1 h).1)
          have h2:x ∉ D2:=fun h=>(mem_sdiff.1 hx).2 (mem_union_left _ (mem_sdiff.1 h).1)
          have h3:x ∉ D3:=fun h=>(mem_sdiff.1 hx).2 (mem_union_right _ (mem_sdiff.1 h).1)
          change (if h0':x.val< s then r ⟨x.val,h0'⟩
            else if h1':x∈ D1 then (f1 ⟨x,h1'⟩).1
            else if h2':x∈ D2 then (f2 ⟨x,h2'⟩).1
            else if h3':x∈ D3 then (f3 ⟨x,h3'⟩).1
            else (f4 _).1)=(f4 ⟨x,hx⟩).1
          simp only[h0,h1,h2,h3,↓reduceDIte] }
  have hcard:=Fintype.card_congr e
  rw[Fintype.card_coe] at hcard
  have hFib_eq:(univ:Finset (Fin 8↪Fin N)).filter (fun g:Fin 8↪Fin N =>
        (∀ i:Fin s,g ⟨i.val,by omega⟩=r i) ∧
        (qJ s d).image g=A∧(qK s d t).image g=B)=Fib:=by
    ext g;simp[Fib]
  rw[hFib_eq,hcard,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_embedding_eq,Fintype.card_embedding_eq,
    Fintype.card_embedding_eq,Fintype.card_embedding_eq,
    Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    hD1c,hD2c,hD3c,hD4c,hC1c,hC2c,hC3c,hC4c,
    Nat.descFactorial_self,Nat.descFactorial_self]
  ring
lemma vE {N s d t:ℕ} (hsd:s+2*d=8) (h8N:8≤ N) (htd:t≤ d)
    (r:Fin s↪Fin N) (u:Finset (Fin N)→ ℤ) :
    (∑ g∈(univ:Finset (Fin 8↪Fin N)).filter (fun g:Fin 8↪Fin N=>∀ i:Fin s,g ⟨i.val,by omega⟩=r i),
        u ((qJ s d).image g)*u ((qK s d t).image g)) =
      ((Nat.factorial t*Nat.factorial (d- t)*Nat.factorial (d- t) *
        Nat.descFactorial (N-8+t) t:ℕ):ℤ) *
      ∑ p∈(((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
          (fun p=>(p.1∩p.2).card=t),u p.1*u p.2:=by
  have hd5:d<5:=by omega
  have ht5:t<5:=by omega
  have hs_eq:s=8-2*d:=by omega
  have hcards:=vZ ⟨d,hd5⟩ ⟨t,ht5⟩ htd
  simp only[← hs_eq] at hcards
  obtain ⟨hIc,hJc,hD1c,_,_,_⟩:=hcards
  let Ext:Finset (Fin 8↪Fin N) :=
    (univ:Finset (Fin 8↪Fin N)).filter (fun g:Fin 8↪Fin N=>∀ i:Fin s,g ⟨i.val,by omega⟩=r i)
  let Pairs:=(((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
    (fun p=>(p.1∩p.2).card=t)
  have hmaps:∀ g∈ Ext,((qJ s d).image g,(qK s d t).image g)∈ Pairs:=by
    intro g hg
    have hgr:=(mem_filter.1 hg).2
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨?_,?_⟩,mem_powersetCard.2 ⟨?_,?_⟩⟩,?_⟩
    · intro y hy;rcases mem_image.1 hy with ⟨x,hxI,rfl⟩
      refine mem_compl.2 fun hmr=>?_
      rcases mem_image.1 hmr with ⟨i,_,hi⟩
      rw[← hgr i] at hi
      have hval:=congrArg Fin.val (g.injective hi)
      simp only at hval
      have hx:=(mem_filter.1 hxI).2.1;have hi':=i.isLt;omega
    · rw[card_image_of_injective _ g.injective,hIc]
    · intro y hy;rcases mem_image.1 hy with ⟨x,hxJ,rfl⟩
      refine mem_compl.2 fun hmr=>?_
      rcases mem_image.1 hmr with ⟨i,_,hi⟩
      rw[← hgr i] at hi
      have hval:=congrArg Fin.val (g.injective hi)
      simp only at hval
      have hx:=(mem_filter.1 hxJ).2;have hi':=i.isLt;rcases hx with h | h <;> omega
    · rw[card_image_of_injective _ g.injective,hJc]
    · rw[← image_inter _ _ g.injective,card_image_of_injective _ g.injective,hD1c]
  rw[← Finset.sum_fiberwise_of_maps_to (g:=fun g:Fin 8↪Fin N=>((qJ s d).image g,(qK s d t).image g)) hmaps,mul_sum]
  refine sum_congr rfl fun p hp=>?_
  have hconst:∀ g∈ Ext.filter (fun g:Fin 8↪Fin N=>((qJ s d).image g,(qK s d t).image g)=p),
      u ((qJ s d).image g)*u ((qK s d t).image g)=u p.1*u p.2:=by
    intro g hg
    have heq:=(mem_filter.1 hg).2
    have h1:(qJ s d).image g=p.1:=congrArg Prod.fst heq
    have h2:(qK s d t).image g=p.2:=congrArg Prod.snd heq
    rw[h1,h2]
  rw[sum_congr rfl hconst,sum_const,nsmul_eq_mul]
  congr 1
  have hfilt:Ext.filter (fun g:Fin 8↪Fin N=>((qJ s d).image g,(qK s d t).image g)=p) =
      (univ:Finset (Fin 8↪Fin N)).filter (fun g:Fin 8↪Fin N =>
        (∀ i:Fin s,g ⟨i.val,by omega⟩=r i) ∧
        (qJ s d).image g=p.1∧(qK s d t).image g=p.2):=by
    ext g;simp[Ext,Prod.ext_iff]
  rw[show (Ext.filter (fun g:Fin 8↪Fin N=>((qJ s d).image g,(qK s d t).image g)=p)).card =
      ((univ:Finset (Fin 8↪Fin N)).filter (fun g:Fin 8↪Fin N =>
        (∀ i:Fin s,g ⟨i.val,by omega⟩=r i) ∧
        (qJ s d).image g=p.1∧(qK s d t).image g=p.2)).card from congrArg Finset.card hfilt]
  rcases mem_filter.1 hp with ⟨hprod,hAB⟩
  rcases mem_product.1 hprod with ⟨hA,hB⟩
  exact_mod_cast xj hsd h8N htd r p.1 p.2 hA hB hAB
def va {s:ℕ} (hs8:s≤8) (G:SimpleGraph (Fin 8)) (σ:SimpleGraph (Fin s)):Prop :=
  ∀ i j:Fin s,G.Adj ⟨i.val,by omega⟩ ⟨j.val,by omega⟩↔σ.Adj i j
noncomputable def qv {s d:ℕ} (hsd:s+2*d=8) (σ:SimpleGraph (Fin s))
    (u:SimpleGraph (Fin 8)→ Finset (Fin 8)→ ℤ) (G:SimpleGraph (Fin 8)):ℤ :=
  if va (by omega) G σ then
    ∑ t:Fin (d+1),j9 d t.val*u G (qJ s d)*u G (qK s d t.val)
  else 0
lemma ja {s d:ℕ} (hsd:s+2*d=8) (H:SimpleGraph (Fin 25))
    (σ:SimpleGraph (Fin s))
    (u_graph:SimpleGraph (Fin 8)→ Finset (Fin 8)→ ℤ)
    (u_H:(Fin s↪Fin 25)→ Finset (Fin 25)→ ℤ)
    (hu:∀ (g:Fin 8↪Fin 25) (S:Finset (Fin 8)),
      S⊆ vm s →
      u_graph (H.comap g) S=u_H ((Fin.castLEEmb (by omega:s≤8)).trans g) (S.image g)) :
    0≤ ∑ g:Fin 8↪Fin 25,qv hsd σ u_graph (H.comap g):=by
  have hd5:d<5:=by omega
  have hmaps:∀ g∈(univ:Finset (Fin 8↪Fin 25)),
      (Fin.castLEEmb (by omega:s≤8)).trans g∈(univ:Finset (Fin s↪Fin 25)) :=
    fun _ _=>mem_univ _
  rw[← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_nonneg fun r _=>?_
  have hfilt_eq:(univ:Finset (Fin 8↪Fin 25)).filter
      (fun g=>(Fin.castLEEmb (by omega:s≤8)).trans g=r) =
      (univ:Finset (Fin 8↪Fin 25)).filter (fun g=>∀ i:Fin s,g ⟨i.val,by omega⟩=r i):=by
    ext g;simp only[mem_filter,mem_univ,true_and,Function.Embedding.ext_iff,
      Function.Embedding.trans_apply,Fin.castLEEmb_apply];rfl
  rw[hfilt_eq]
  by_cases hR:∀ i j:Fin s,H.Adj (r i) (r j)↔σ.Adj i j
  · have hterm:∀ g∈(univ:Finset (Fin 8↪Fin 25)).filter
        (fun g=>∀ i:Fin s,g ⟨i.val,by omega⟩=r i),
        qv hsd σ u_graph (H.comap g) =
          ∑ t:Fin (d+1),j9 d t.val *
            (u_H r ((qJ s d).image g)*u_H r ((qK s d t.val).image g)):=by
      intro g hg
      have hgr:=(mem_filter.1 hg).2
      have hm:va (by omega) (H.comap g) σ:=by
        intro i j;simp only[comap_adj,hgr];exact hR i j
      have hrg:(Fin.castLEEmb (by omega:s≤8)).trans g=r:=by
        ext i;exact congrArg Fin.val (hgr i)
      unfold qv
      simp only[hm,↓reduceIte]
      refine sum_congr rfl fun t _=>?_
      have hIsub:qJ s d⊆ vm s:=fun x hx =>
        mem_filter.2 ⟨mem_univ _,(mem_filter.1 hx).2.1⟩
      have hJsub:qK s d t.val⊆ vm s:=fun x hx=>by
        refine mem_filter.2 ⟨mem_univ _,?_⟩
        rcases (mem_filter.1 hx).2 with h | h <;> omega
      rw[hu g (qJ s d) hIsub,hu g (qK s d t.val) hJsub,hrg];ring
    rw[sum_congr rfl hterm,Finset.sum_comm]
    have hstep:∀ t:Fin (d+1),
        (∑ g∈(univ:Finset (Fin 8↪Fin 25)).filter (fun g=>∀ i:Fin s,g ⟨i.val,by omega⟩=r i),
          j9 d t.val*(u_H r ((qJ s d).image g)*u_H r ((qK s d t.val).image g))) =
        ((Nat.factorial d*Nat.factorial d*Nat.descFactorial (17+d) d:ℕ):ℤ) *
        ∑ p∈(((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
          (fun p=>(p.1∩p.2).card=t.val),u_H r p.1*u_H r p.2:=by
      intro t
      rw[← mul_sum,vE hsd (by decide:8≤25) (by omega) r (u_H r),←mul_assoc]
      congr 1
      exact xO ⟨d,hd5⟩ ⟨t.val,by omega⟩ (show t.val≤ d by omega)
    simp_rw[hstep,←mul_sum]
    have hpart:(∑ t:Fin (d+1),
        ∑ p∈(((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
          (fun p=>(p.1∩p.2).card=t.val),u_H r p.1*u_H r p.2) =
        ∑ p∈((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d,
          u_H r p.1*u_H r p.2:=by
      let P:=((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d
      let f_idx:Finset (Fin 25)×Finset (Fin 25)→ Fin (d+1):=fun p =>
        if h:(p.1∩p.2).card< d+1 then ⟨(p.1∩p.2).card,h⟩ else ⟨0,by omega⟩
      rw[← Finset.sum_fiberwise_of_maps_to (s:=P) (g:=f_idx) (t:=univ) (fun _ _=>mem_univ _)]
      refine sum_congr rfl fun t _=>?_
      refine sum_congr ?_ (fun _ _=>rfl)
      ext p
      simp only[mem_filter,P]
      refine and_congr_right fun hp=>?_
      have hle:(p.1∩p.2).card≤ d:=by
        have h1:(p.1∩p.2).card≤ p.1.card:=card_le_card inter_subset_left
        have h2:p.1.card=d:=(mem_powersetCard.1 (mem_product.1 hp).1).2
        omega
      have hlt:(p.1∩p.2).card< d+1:=by omega
      simp only[f_idx,hlt,↓reduceDIte,Fin.ext_iff]
    rw[hpart,Finset.sum_product]
    have hsq:(∑ x∈((Finset.univ.image r)ᶜ).powersetCard d,
        ∑ y∈((Finset.univ.image r)ᶜ).powersetCard d,u_H r x*u_H r y) =
        (∑ x∈((Finset.univ.image r)ᶜ).powersetCard d,u_H r x) *
        (∑ y∈((Finset.univ.image r)ᶜ).powersetCard d,u_H r y):=by
      rw[Finset.sum_mul];refine sum_congr rfl fun x _=>(Finset.mul_sum _ _ _).symm
    rw[hsq]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  · refine le_of_eq (Eq.symm (sum_eq_zero fun g hg=>?_))
    have hgr:=(mem_filter.1 hg).2
    have hnot:¬ va (by omega) (H.comap g) σ:=by
      intro hm;apply hR;intro i j;simpa only[comap_adj,hgr] using hm i j
    simp[qv,hnot]
noncomputable def jZ:Equiv.Perm (Fin 8) ≃ (Fin 8↪Fin 8) where
  toFun σ:=σ.toEmbedding
  invFun g:=Equiv.ofBijective g (Finite.injective_iff_bijective.1 g.injective)
  left_inv σ:=by ext i;rfl
  right_inv g:=by ext i;rfl
lemma jC {s d:ℕ} (hsd:s+2*d=8) (G:SimpleGraph (Fin 8))
    (σ:SimpleGraph (Fin s))
    (u_graph:SimpleGraph (Fin 8)→ Finset (Fin 8)→ ℤ)
    (u_G:(Fin s↪Fin 8)→ Finset (Fin 8)→ ℤ)
    (hu:∀ (g:Fin 8↪Fin 8) (S:Finset (Fin 8)),
      S⊆ vm s →
      u_graph (G.comap g) S=u_G ((Fin.castLEEmb (by omega:s≤8)).trans g) (S.image g)) :
    (∑ π:Equiv.Perm (Fin 8),qv hsd σ u_graph (G.comap π)) =
      ∑ r∈(univ:Finset (Fin s↪Fin 8)).filter
          (fun r=>∀ i j:Fin s,G.Adj (r i) (r j)↔σ.Adj i j),
        ∑ p∈((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d,
          ql d (p.1∩p.2).card*(u_G r p.1*u_G r p.2):=by
  have hd5:d<5:=by omega
  have hperm:(∑ π:Equiv.Perm (Fin 8),qv hsd σ u_graph (G.comap π)) =
      ∑ g:Fin 8↪Fin 8,qv hsd σ u_graph (G.comap g) :=
    Fintype.sum_equiv jZ _ _ (fun _=>rfl)
  rw[hperm]
  rw[← Finset.sum_fiberwise_of_maps_to (g:=fun g:Fin 8↪Fin 8 =>
      (Fin.castLEEmb (by omega:s≤8)).trans g) (t:=univ) (fun _ _=>mem_univ _)]
  rw[Finset.sum_filter]
  refine sum_congr rfl fun r _=>?_
  have hfilt_eq:(univ:Finset (Fin 8↪Fin 8)).filter
      (fun g=>(Fin.castLEEmb (by omega:s≤8)).trans g=r) =
      (univ:Finset (Fin 8↪Fin 8)).filter (fun g=>∀ i:Fin s,g ⟨i.val,by omega⟩=r i):=by
    ext g;simp only[mem_filter,mem_univ,true_and,Function.Embedding.ext_iff,
      Function.Embedding.trans_apply,Fin.castLEEmb_apply];rfl
  rw[hfilt_eq]
  by_cases hR:∀ i j:Fin s,G.Adj (r i) (r j)↔σ.Adj i j
  · rw[if_pos hR]
    have hterm:∀ g∈(univ:Finset (Fin 8↪Fin 8)).filter
        (fun g=>∀ i:Fin s,g ⟨i.val,by omega⟩=r i),
        qv hsd σ u_graph (G.comap g) =
          ∑ t:Fin (d+1),j9 d t.val *
            (u_G r ((qJ s d).image g)*u_G r ((qK s d t.val).image g)):=by
      intro g hg
      have hgr:=(mem_filter.1 hg).2
      have hm:va (by omega) (G.comap g) σ:=by
        intro i j;simp only[comap_adj,hgr];exact hR i j
      have hrg:(Fin.castLEEmb (by omega:s≤8)).trans g=r:=by
        ext i;exact congrArg Fin.val (hgr i)
      unfold qv
      simp only[hm,↓reduceIte]
      refine sum_congr rfl fun t _=>?_
      have hIsub:qJ s d⊆ vm s:=fun x hx =>
        mem_filter.2 ⟨mem_univ _,(mem_filter.1 hx).2.1⟩
      have hJsub:qK s d t.val⊆ vm s:=fun x hx=>by
        refine mem_filter.2 ⟨mem_univ _,?_⟩
        rcases (mem_filter.1 hx).2 with h | h <;> omega
      rw[hu g (qJ s d) hIsub,hu g (qK s d t.val) hJsub,hrg];ring
    rw[sum_congr rfl hterm,Finset.sum_comm]
    have hstep:∀ t:Fin (d+1),
        (∑ g∈(univ:Finset (Fin 8↪Fin 8)).filter (fun g=>∀ i:Fin s,g ⟨i.val,by omega⟩=r i),
          j9 d t.val*(u_G r ((qJ s d).image g)*u_G r ((qK s d t.val).image g))) =
        ∑ p∈(((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d).filter
          (fun p=>(p.1∩p.2).card=t.val),ql d (p.1∩p.2).card*(u_G r p.1*u_G r p.2):=by
      intro t
      rw[← mul_sum,vE hsd (le_refl 8) (by omega) r (u_G r),←mul_assoc]
      have h8:8-8+t.val=t.val:=by omega
      rw[h8,xX ⟨d,hd5⟩ ⟨t.val,by omega⟩ (show t.val≤ d by omega),mul_sum]
      refine sum_congr rfl fun p hp=>?_
      rw[(mem_filter.1 hp).2]
    simp_rw[hstep]
    let P:=((Finset.univ.image r)ᶜ).powersetCard d ×ˢ ((Finset.univ.image r)ᶜ).powersetCard d
    let f_idx:Finset (Fin 8)×Finset (Fin 8)→ Fin (d+1):=fun p =>
      if h:(p.1∩p.2).card< d+1 then ⟨(p.1∩p.2).card,h⟩ else ⟨0,by omega⟩
    rw[← Finset.sum_fiberwise_of_maps_to (s:=P) (g:=f_idx) (t:=univ) (fun _ _=>mem_univ _)]
    refine sum_congr rfl fun t _=>?_
    refine sum_congr ?_ (fun _ _=>rfl)
    ext p
    simp only[mem_filter,P]
    refine and_congr_right fun hp=>?_
    have hle:(p.1∩p.2).card≤ d:=by
      have h1:(p.1∩p.2).card≤ p.1.card:=card_le_card inter_subset_left
      have h2:p.1.card=d:=(mem_powersetCard.1 (mem_product.1 hp).1).2
      omega
    have hlt:(p.1∩p.2).card< d+1:=by omega
    simp only[f_idx,hlt,↓reduceDIte,Fin.ext_iff]
  · simp only[hR,↓reduceIte]
    refine sum_eq_zero fun g hg=>?_
    have hgr:=(mem_filter.1 hg).2
    have hnot:¬ va (by omega) (G.comap g) σ:=by
      intro hm;apply hR;intro i j;simpa only[comap_adj,hgr] using hm i j
    simp[qv,hnot]
noncomputable def jr {n:ℕ} (G:SimpleGraph (Fin n)) (v:Fin n):ℕ :=
  32*(∑ u:Fin n,if G.Adj v u then 1 else 0) +
    ∑ u:Fin n,if G.Adj v u then (∑ w:Fin n,if G.Adj u w then 1 else 0) else 0
lemma kC {n:ℕ} (G:SimpleGraph (Fin n)) (π:Equiv.Perm (Fin n)) (v:Fin n) :
    jr (G.comap π) v=jr G (π v):=by
  unfold jr
  simp only[comap_adj]
  have hdeg:∀ a:Fin n,
      (∑ u:Fin n,if G.Adj (π a) (π u) then (1:ℕ) else 0) =
      ∑ u:Fin n,if G.Adj (π a) u then (1:ℕ) else 0:=fun a =>
    Fintype.sum_equiv π _ _ (fun _=>rfl)
  rw[hdeg v]
  congr 1
  refine Fintype.sum_equiv π _ _ fun u=>?_
  rw[hdeg u]
def jN:List ℕ→ ℕ
  | []=>0
  | x :: xs=>jN xs*256+x
noncomputable def zU {n:ℕ} (G:SimpleGraph (Fin n)):ℕ :=
  jN (((Finset.univ:Finset (Fin n)).val.map (jr G)).sort (·≤ ·)).reverse
lemma yo {n:ℕ} (G:SimpleGraph (Fin n)) (π:Equiv.Perm (Fin n)) :
    zU (G.comap π)=zU G:=by
  unfold zU
  congr 2
  have hmap:(Finset.univ:Finset (Fin n)).val.map (jr (G.comap π)) =
      (Finset.univ:Finset (Fin n)).val.map (jr G):=by
    have hcomp:jr (G.comap π)=jr G∘π:=funext (kC G π)
    rw[hcomp,←Multiset.map_map]
    congr 1
    have hbij:(Finset.univ:Finset (Fin n)).map π.toEmbedding=Finset.univ:=by
      ext x;simp only[mem_map,mem_univ,true_and,iff_true,Equiv.coe_toEmbedding]
      exact ⟨π.symm x,by simp⟩
    exact (Finset.map_val _ _).symm.trans (congrArg Finset.val hbij)
  rw[hmap]
lemma xk {s:ℕ} (G:SimpleGraph (Fin 8)) (σ:SimpleGraph (Fin s))
    (S:Finset (Fin 8)) (enumS:Fin s↪Fin 8) (himg:Finset.univ.image enumS=S)
    (hfp:zU (G.comap enumS)≠zU σ) :
    ¬ ∃ r:Fin s↪Fin 8,Finset.univ.image r=S ∧
      ∀ i j:Fin s,G.Adj (r i) (r j)↔σ.Adj i j:=by
  rintro ⟨r,hrS,hrAdj⟩
  have hmem:∀ i:Fin s,∃ j:Fin s,enumS j=r i:=by
    intro i
    have hi:r i∈ Finset.univ.image enumS:=himg.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i)
    rcases mem_image.1 hi with ⟨j,_,hj⟩
    exact ⟨j,hj⟩
  let f:Fin s→ Fin s:=fun i=>(hmem i).choose
  have hf_spec:∀ i:Fin s,enumS (f i)=r i:=fun i=>(hmem i).choose_spec
  have hfinj:Function.Injective f:=by
    intro a b hab
    exact r.injective ((hf_spec a).symm.trans ((congrArg enumS hab).trans (hf_spec b)))
  let π:Equiv.Perm (Fin s):=Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  have hGeq:(G.comap enumS).comap π=σ:=by
    ext i j
    simp only[comap_adj,π,Equiv.ofBijective_apply,hf_spec]
    exact hrAdj i j
  apply hfp
  rw[← hGeq,yo]
def qz {s:ℕ} (σ:SimpleGraph (Fin s)) (τ:Equiv.Perm (Fin s)):Prop :=
  ∀ i j:Fin s,σ.Adj (τ i) (τ j)↔σ.Adj i j
lemma zh {s:ℕ} (G:SimpleGraph (Fin 8)) (σ:SimpleGraph (Fin s))
    (f:(Fin s↪Fin 8)→ ℤ)
    (embOfSub:Finset (Fin 8)→ Option (Fin s↪Fin 8))
    (h_some:∀ S∈(Finset.univ:Finset (Fin 8)).powersetCard s,∀ r0:Fin s↪Fin 8,
      embOfSub S=some r0 →
        Finset.univ.image r0=S∧∀ i j:Fin s,G.Adj (r0 i) (r0 j)↔σ.Adj i j)
    (h_none:∀ S∈(Finset.univ:Finset (Fin 8)).powersetCard s,
      embOfSub S=none →
        ¬ ∃ r:Fin s↪Fin 8,Finset.univ.image r=S ∧
          ∀ i j:Fin s,G.Adj (r i) (r j)↔σ.Adj i j) :
    (∑ r∈(Finset.univ:Finset (Fin s↪Fin 8)).filter
        (fun r:Fin s↪Fin 8=>∀ i j:Fin s,G.Adj (r i) (r j)↔σ.Adj i j),f r) =
      ∑ S∈(Finset.univ:Finset (Fin 8)).powersetCard s,
        match embOfSub S with
        | none=>0
        | some r0 =>
          ∑ τ∈(Finset.univ:Finset (Equiv.Perm (Fin s))).filter (qz σ),
            f (τ.toEmbedding.trans r0):=by
  let Embs:=(Finset.univ:Finset (Fin s↪Fin 8)).filter
    (fun r:Fin s↪Fin 8=>∀ i j:Fin s,G.Adj (r i) (r j)↔σ.Adj i j)
  have hmaps:∀ r∈ Embs,Finset.univ.image r∈(Finset.univ:Finset (Fin 8)).powersetCard s:=by
    intro r _
    exact mem_powersetCard.2 ⟨subset_univ _,by rw[card_image_of_injective _ r.injective,card_univ,Fintype.card_fin]⟩
  rw[← Finset.sum_fiberwise_of_maps_to (g:=fun r:Fin s↪Fin 8=>Finset.univ.image r) hmaps]
  refine sum_congr rfl fun S hS=>?_
  cases hopt:embOfSub S with
  | none =>
    refine sum_eq_zero fun r hr=>?_
    rcases mem_filter.1 hr with ⟨hrE,hrS⟩
    exact absurd ⟨r,hrS,(mem_filter.1 hrE).2⟩ (h_none S hS hopt)
  | some r0 =>
    obtain ⟨hr0S,hr0Adj⟩:=h_some S hS r0 hopt
    refine Finset.sum_nbij'
      (fun r =>
        if h:Finset.univ.image r=S then
          Equiv.ofBijective (fun i =>
            (mem_image.1 (hr0S.symm ▸ h ▸ mem_image_of_mem r (mem_univ i))).choose)
            (Finite.injective_iff_bijective.1 fun a b hab=>by
              have ha:=(mem_image.1 (hr0S.symm ▸ h ▸ mem_image_of_mem r (mem_univ a))).choose_spec.2
              have hb:=(mem_image.1 (hr0S.symm ▸ h ▸ mem_image_of_mem r (mem_univ b))).choose_spec.2
              exact r.injective (ha.symm.trans ((congrArg r0 hab).trans hb)))
        else Equiv.refl _)
      (fun τ=>τ.toEmbedding.trans r0)
      ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rcases mem_filter.1 hr with ⟨hrE,hrS⟩
      have hrAdj:=(mem_filter.1 hrE).2
      refine mem_filter.2 ⟨mem_univ _,fun i j=>?_⟩
      simp only[hrS,↓reduceDIte,Equiv.ofBijective_apply]
      have hi:=(mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i))).choose_spec.2
      have hj:=(mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ j))).choose_spec.2
      rw[← hr0Adj,hi,hj,hrAdj]
    · intro τ hτ
      have hτA:=(mem_filter.1 hτ).2
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,fun i j=>?_⟩,?_⟩
      · simp only[Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
        rw[hr0Adj,hτA]
      · rw[← hr0S]
        ext x;simp only[mem_image,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
        exact ⟨fun ⟨i,hi⟩=>⟨τ i,hi⟩,fun ⟨j,hj⟩=>⟨τ.symm j,by simpa using hj⟩⟩
    · intro r hr
      rcases mem_filter.1 hr with ⟨_,hrS⟩
      apply Function.Embedding.ext;intro i
      simp only[hrS,↓reduceDIte,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.ofBijective_apply]
      exact (mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i))).choose_spec.2
    · intro τ hτ
      have himg:Finset.univ.image (τ.toEmbedding.trans r0)=S:=by
        rw[← hr0S]
        ext x;simp only[mem_image,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
        exact ⟨fun ⟨i,hi⟩=>⟨τ i,hi⟩,fun ⟨j,hj⟩=>⟨τ.symm j,by simpa using hj⟩⟩
      ext i
      simp only[himg,↓reduceDIte,Equiv.ofBijective_apply]
      have hi:=(mem_image.1 (hr0S.symm ▸ himg ▸ mem_image_of_mem (τ.toEmbedding.trans r0) (mem_univ i))).choose_spec.2
      exact congrArg Fin.val (r0.injective hi)
    · intro r hr
      rcases mem_filter.1 hr with ⟨_,hrS⟩
      congr 1
      apply Function.Embedding.ext;intro i
      simp only[hrS,↓reduceDIte,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.ofBijective_apply]
      exact ((mem_image.1 (hr0S.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i))).choose_spec.2).symm
lemma zL {s:ℕ} {σ:SimpleGraph (Fin s)} {τ ρ:Equiv.Perm (Fin s)}
    (hτ:qz σ τ) (hρ:qz σ ρ):qz σ (τ*ρ):=by
  intro i j;simp only[Equiv.Perm.mul_apply];rw[hτ,hρ]
lemma vn {s:ℕ} {σ:SimpleGraph (Fin s)} {τ:Equiv.Perm (Fin s)}
    (hτ:qz σ τ):qz σ τ⁻¹:=by
  intro i j
  have:=hτ (τ⁻¹ i) (τ⁻¹ j)
  simpa using this.symm
def qb {α:Type} (n:Nat) (k:Nat→ α):α :=
  match n with
  | 0=>k 0
  | n'+1=>k (n'+1)
lemma qk {α:Type} (n:Nat) (k:Nat→ α):qb n k=k n:=by
  cases n <;> rfl
lemma zD (a b:Nat):Nat.pow a b=a^ b:=by
  induction b with
  | zero=>rfl
  | succ k ih=>change Nat.pow a k*a=a^ k*a;rw[ih]
def qc (g i j:Nat):Bool:=(g/ Nat.pow 2 (8*i+j))%2==1
def qa (n:Nat) (g:Nat):SimpleGraph (Fin n) where
  Adj i j:=i≠j∧(qc g i.val j.val=true∨qc g j.val i.val=true)
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩
def qd (n g:Nat):Bool :=
  qb g fun g =>
  (List.range n).all fun i=>!qc g i i &&
    (List.range n).all fun j=>qc g i j==qc g j i
lemma qi {n g:Nat} (hsym:qd n g=true)
    (i j:Fin n):(qa n g).Adj i j↔qc g i.val j.val=true:=by
  unfold qd at hsym
  simp only[qk,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hsym
  have hii:=(hsym i.val i.isLt).1
  have hij:=(hsym i.val i.isLt).2 j.val j.isLt
  constructor
  · rintro ⟨_,h | h⟩
    · exact h
    · rw[hij];exact h
  · intro h
    refine ⟨fun heq=>?_,Or.inl h⟩
    subst heq;rw[hii] at h;exact Bool.false_ne_true h
lemma jc {k:ℕ} (f:Fin k→ Bool) (u:Fin k) :
    ((∑ i:Fin k,if f i then 2^ i.val else 0)/2^ u.val)%2=if f u then 1 else 0:=by
  have hsplit:(∑ i:Fin k,if f i then 2^ i.val else 0) =
      (∑ i∈ univ.filter (fun i:Fin k=>i.val< u.val),if f i then 2^ i.val else 0) +
      (if f u then 2^ u.val else 0) +
      (∑ i∈ univ.filter (fun i:Fin k=>u.val< i.val),if f i then 2^ i.val else 0):=by
    have h1:=(Finset.sum_filter_add_sum_filter_not (univ:Finset (Fin k)) (fun i:Fin k=>i.val< u.val)
      (fun i=>if f i then 2^ i.val else 0)).symm
    rw[h1]
    have h2:univ.filter (fun i:Fin k=>¬ i.val< u.val) =
        insert u (univ.filter (fun i:Fin k=>u.val< i.val)):=by
      ext i;simp only[mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff];omega
    rw[h2,sum_insert (by simp),←add_assoc]
  have hlo:(∑ i∈ univ.filter (fun i:Fin k=>i.val< u.val),if f i then 2^ i.val else 0)<2^ u.val:=by
    calc _≤ ∑ i∈ univ.filter (fun i:Fin k=>i.val< u.val),2^ i.val:=by
            refine sum_le_sum fun i _=>?_;split_ifs <;> simp
      _=∑ m∈ Finset.range u.val,2^ m:=by
            refine Finset.sum_nbij' (fun i=>i.val) (fun m=>if h:m< k then ⟨m,h⟩ else u) ?_ ?_ ?_ ?_ ?_
            · intro i hi;exact mem_range.2 (mem_filter.1 hi).2
            · intro m hm;have hu:=u.isLt;have hmk:m< k:=by have:=mem_range.1 hm;omega
              simp[hmk];exact mem_range.1 hm
            · intro i _;simp[i.isLt]
            · intro m hm;have hu:=u.isLt;have hmk:m< k:=by have:=mem_range.1 hm;omega
              simp[hmk]
            · intro _ _;rfl
      _<2^ u.val:=by
            have h1:=Nat.geomSum_eq (by decide:2≤2) u.val;simp at h1
            have h2:1≤2^ u.val:=Nat.one_le_two_pow;omega
  have hhi:∃ q,(∑ i∈ univ.filter (fun i:Fin k=>u.val< i.val),if f i then 2^ i.val else 0) =
      2*2^ u.val*q:=by
    have hdvd:∀ i∈ univ.filter (fun i:Fin k=>u.val< i.val),
        2*2^ u.val ∣ (if f i then 2^ i.val else 0):=by
      intro i hi;split_ifs
      · have hlt:u.val+1≤ i.val:=(mem_filter.1 hi).2
        refine ⟨2^(i.val-(u.val+1)),?_⟩
        rw[mul_comm 2,←pow_succ,←pow_add,Nat.add_sub_of_le hlt]
      · exact dvd_zero _
    exact Finset.dvd_sum hdvd
  rcases hhi with ⟨q,hq⟩
  rw[hsplit,hq]
  set lo:=∑ i∈ univ.filter (fun i:Fin k=>i.val< u.val),if f i then 2^ i.val else 0
  have hpos:0<2^ u.val:=by positivity
  cases hfu:f u
  · simp only[Bool.false_eq_true,↓reduceIte,add_zero]
    have heq:lo+2*2^ u.val*q=lo+2^ u.val*(2*q):=by ring
    rw[heq,Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt hlo,zero_add];omega
  · simp only[↓reduceIte]
    have heq:lo+2^ u.val+2*2^ u.val*q=lo+2^ u.val*(2*q+1):=by ring
    rw[heq,Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt hlo,zero_add];omega
lemma yL (B:ℕ) (G:SimpleGraph (Fin 8)) (R:SimpleGraph (Fin 6))
    (P:Fin 6→ ℤ) (P_out:(Fin 6→ Bool)→ ℤ) :
    (∑ π:Equiv.Perm (Fin 8),ze B R P P_out (G.comap π)) =
      ∑ r∈(univ:Finset (Fin 6↪Fin 8)).filter
          (fun r=>∀ i j:Fin 6,G.Adj (r i) (r j)↔R.Adj i j),
        ∑ x∈(univ.image r)ᶜ,∑ y∈((univ.image r)ᶜ).erase x,
          ((if G.Adj x y then 342*qm (P_out (fun i=>decide (G.Adj x (r i))))
              (P_out (fun i=>decide (G.Adj y (r i)))) else 0) +
           (∑ i:Fin 6,if G.Adj (r i) x then
              38*qm (P i) (P_out (fun j=>decide (G.Adj x (r j)))) else 0) +
           (∑ i:Fin 6,∑ j:Fin 6,if R.Adj i j then qm (P i) (P j) else 0)-64*(B:ℤ)):=by
  have hperm:(∑ π:Equiv.Perm (Fin 8),ze B R P P_out (G.comap π)) =
      ∑ g:Fin 8↪Fin 8,ze B R P P_out (G.comap g) :=
    Fintype.sum_equiv jZ _ _ (fun _=>rfl)
  rw[hperm]
  have hsp:=Fintype.sum_equiv (qo (N:=8))
    (fun g:Fin 8↪Fin 8=>ze B R P P_out (G.comap g))
    (fun q=>ze B R P P_out (G.comap (qo.symm q)))
    (fun g=>by simp)
  rw[hsp,Fintype.sum_sigma,Finset.sum_filter]
  refine sum_congr rfl fun r _=>?_
  rw[Fintype.sum_sigma]
  by_cases hR:∀ i j:Fin 6,G.Adj (r i) (r j)↔R.Adj i j
  · rw[if_pos hR]
    rw[← Finset.sum_coe_sort (s:=(univ.image r)ᶜ)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x=>by simp) _ _ fun x=>?_
    simp only[Equiv.subtypeEquivRight_apply_coe]
    rw[← Finset.sum_coe_sort (s:=((univ.image r)ᶜ).erase x.1)]
    refine sum_congr rfl fun y _=>?_
    have hmR:zT (G.comap (qo.symm ⟨r,x,y⟩)) R:=by
      intro i j
      simp only[comap_adj,qo,Equiv.coe_fn_symm_mk,Function.Embedding.coeFn_mk,
        i.isLt,j.isLt,↓reduceDIte]
      exact hR i j
    unfold ze
    rw[if_pos hmR]
    unfold vl
    have h6:(6:Fin 8).val<6↔False:=by decide
    have h66:(6:Fin 8).val=6↔True:=by decide
    have h7:(7:Fin 8).val<6↔False:=by decide
    have h76:(7:Fin 8).val=6↔False:=by decide
    simp only[comap_adj,qo,Equiv.coe_fn_symm_mk,Function.Embedding.coeFn_mk,
      Fin.isLt,↓reduceDIte,Fin.eta,h6,h66,h7,h76,↓reduceIte]
  · rw[if_neg hR]
    refine sum_eq_zero fun x _=>sum_eq_zero fun y _=>?_
    have hnot:¬ zT (G.comap (qo.symm ⟨r,x,y⟩)) R:=by
      intro hm;apply hR;intro i j
      simpa only[comap_adj,qo,Equiv.coe_fn_symm_mk,Function.Embedding.coeFn_mk,
        i.isLt,j.isLt,↓reduceDIte] using hm i j
    simp[ze,hnot]
lemma yp (G:SimpleGraph (Fin 8)) (R:SimpleGraph (Fin 6)) (a b:ℤ) :
    (∑ π:Equiv.Perm (Fin 8),qT R a b (G.comap π)) =
      ∑ r∈(univ:Finset (Fin 6↪Fin 8)).filter
          (fun r=>∀ i j:Fin 6,G.Adj (r i) (r j)↔R.Adj i j),
        ∑ x∈(univ.image r)ᶜ,∑ y∈((univ.image r)ᶜ).erase x,
          (a*((if G.Adj x y then (342:ℤ) else 0) +
                (∑ i:Fin 6,if G.Adj (r i) x then (38:ℤ) else 0) +
                (∑ i:Fin 6,∑ j:Fin 6,if R.Adj i j then (1:ℤ) else 0))+b):=by
  have hperm:(∑ π:Equiv.Perm (Fin 8),qT R a b (G.comap π)) =
      ∑ g:Fin 8↪Fin 8,qT R a b (G.comap g) :=
    Fintype.sum_equiv jZ _ _ (fun _=>rfl)
  rw[hperm]
  have hsp:=Fintype.sum_equiv (qo (N:=8))
    (fun g:Fin 8↪Fin 8=>qT R a b (G.comap g))
    (fun q=>qT R a b (G.comap (qo.symm q)))
    (fun g=>by simp)
  rw[hsp,Fintype.sum_sigma,Finset.sum_filter]
  refine sum_congr rfl fun r _=>?_
  rw[Fintype.sum_sigma]
  by_cases hR:∀ i j:Fin 6,G.Adj (r i) (r j)↔R.Adj i j
  · rw[if_pos hR]
    rw[← Finset.sum_coe_sort (s:=(univ.image r)ᶜ)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x=>by simp) _ _ fun x=>?_
    simp only[Equiv.subtypeEquivRight_apply_coe]
    rw[← Finset.sum_coe_sort (s:=((univ.image r)ᶜ).erase x.1)]
    refine sum_congr rfl fun y _=>?_
    have hmR:zT (G.comap (qo.symm ⟨r,x,y⟩)) R:=by
      intro i j
      simp only[comap_adj,qo,Equiv.coe_fn_symm_mk,Function.Embedding.coeFn_mk,
        i.isLt,j.isLt,↓reduceDIte]
      exact hR i j
    unfold qT
    rw[if_pos hmR]
    have h6:(6:Fin 8).val<6↔False:=by decide
    have h66:(6:Fin 8).val=6↔True:=by decide
    have h7:(7:Fin 8).val<6↔False:=by decide
    have h76:(7:Fin 8).val=6↔False:=by decide
    simp only[comap_adj,qo,Equiv.coe_fn_symm_mk,Function.Embedding.coeFn_mk,
      Fin.isLt,↓reduceDIte,Fin.eta,h6,h66,h7,h76,↓reduceIte]
  · rw[if_neg hR]
    refine sum_eq_zero fun x _=>sum_eq_zero fun y _=>?_
    have hnot:¬ zT (G.comap (qo.symm ⟨r,x,y⟩)) R:=by
      intro hm;apply hR;intro i j
      simpa only[comap_adj,qo,Equiv.coe_fn_symm_mk,Function.Embedding.coeFn_mk,
        i.isLt,j.isLt,↓reduceDIte] using hm i j
    simp[qT,hnot]
lemma vb {α:Type*} [DecidableEq α] {u v:α} (huv:u≠v) (f:α→ α→ ℤ) :
    (∑ x∈({u,v}:Finset α),∑ y∈({u,v}:Finset α).erase x,f x y)=f u v+f v u:=by
  rw[Finset.sum_pair huv]
  have h1:({u,v}:Finset α).erase u={v}:=by
    ext x;simp only[mem_erase,mem_insert,mem_singleton];constructor
    · rintro ⟨hxu,rfl | rfl⟩;exact absurd rfl hxu;rfl
    · rintro rfl;exact ⟨huv.symm,Or.inr rfl⟩
  have h2:({u,v}:Finset α).erase v={u}:=by
    ext x;simp only[mem_erase,mem_insert,mem_singleton];constructor
    · rintro ⟨hxv,rfl | rfl⟩;rfl;exact absurd rfl hxv
    · rintro rfl;exact ⟨huv,Or.inl rfl⟩
  rw[h1,h2,sum_singleton,sum_singleton]
def qg (code i:Nat):Nat:=(code/ Nat.pow 2 (3*i))%8
def qq:List Nat→ Nat
  | []=>0
  | x :: xs=>x+8*qq xs
lemma q9 (l:List Nat) (hlt:∀ x∈ l,x<8) :
    ∀ i< l.length,qg (qq l) i=l[i]!:=by
  induction l with
  | nil=>intro i hi;simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      have hx:x<8:=hlt x (List.mem_cons_self ..)
      unfold qg qq
      simp only[zD,mul_zero,pow_zero,Nat.div_one,List.getElem!_cons_zero]
      omega
    | succ i' =>
      have hx:x<8:=hlt x (List.mem_cons_self ..)
      have hxs:∀ y∈ xs,y<8:=fun y hy=>hlt y (List.mem_cons_of_mem _ hy)
      have hi':i'< xs.length:=by simpa using hi
      have hdiv:(x+8*qq xs)/(2^(3*(i'+1))) =
          qq xs/(2^(3*i')):=by
        have hpow:2^(3*(i'+1))=8*2^(3*i'):=by ring
        rw[hpow,←Nat.div_div_eq_div_mul]
        congr 1
        rw[Nat.add_mul_div_left _ _ (by decide:0<8),Nat.div_eq_of_lt hx,zero_add]
      unfold qg qq
      simp only[zD]
      rw[hdiv]
      simpa [qg] using ih hxs i' hi'
lemma jj (s code:Nat) (hbd:code<2^(3*s)) :
    qq ((List.range s).map (qg code))=code:=by
  induction s generalizing code with
  | zero=>simp at hbd;simp[qq,hbd]
  | succ s' ih =>
    have hpow:2^(3*(s'+1))=8*2^(3*s'):=by ring
    have hq:code/8<2^(3*s'):=by omega
    have hmap:(List.range (s'+1)).map (qg code) =
        (code%8) :: (List.range s').map (qg (code/8)):=by
      rw[List.range_succ_eq_map,List.map_cons,List.map_map]
      congr 1
      · unfold qg;simp
      · refine List.map_congr_left fun i _=>?_
        simp only[Function.comp_apply,qg,zD]
        have hp:2^(3*(i+1))=8*2^(3*i):=by ring
        rw[hp,←Nat.div_div_eq_div_mul]
    rw[hmap,qq,ih (code/8) hq]
    omega
def qt (s code:Nat):Bool :=
  (code<2^(3*s)) &&
  (List.range s).all fun i =>
    qb (qg code i) fun pi=>(pi< s) &&
      (List.range i).all fun j=>pi != qg code j
def yg (s g code:Nat):Bool :=
  (List.range s).all fun i =>
    qb (qg code i) fun pi =>
      (List.range i).all fun j=>qc g pi (qg code j)==qc g i j
lemma z3 (x:Nat) (l:List Nat):l.elem x=true↔x∈ l:=by
  induction l with
  | nil=>simp[List.elem]
  | cons a as ih =>
    simp only[List.elem,List.mem_cons]
    by_cases h:x=a
    · subst h;simp
    · have hne:(x==a)=false:=beq_false_of_ne h
      simp[hne,h]
def vo:List Nat→ Bool
  | []=>true
  | x :: xs=>!xs.elem x&&vo xs
lemma vp:∀ L:List Nat,vo L=true→ L.Nodup
  | [],_=>List.nodup_nil
  | x :: xs,h=>by
    unfold vo at h
    simp only[Bool.and_eq_true,Bool.not_eq_true'] at h
    have hnot:x ∉ xs:=fun hm=>by rw[(z3 x xs).2 hm] at h;exact Bool.false_ne_true h.1.symm
    exact List.nodup_cons.2 ⟨hnot,vp xs h.2⟩
def z9 (x:Nat):List Nat→ List Nat
  | []=>[]
  | y :: ys=>if x==y then ys else y :: z9 x ys
lemma jy {x z:Nat} (hne:z≠x) :
    ∀ {L:List Nat},z∈ L→ z∈ z9 x L
  | [],h=>nomatch h
  | y :: ys,h=>by
    unfold z9
    rcases List.mem_cons.1 h with rfl | hz
    · have:(x==z)=false:=beq_false_of_ne hne.symm
      rw[this];simp
    · split_ifs
      · exact hz
      · exact List.mem_cons_of_mem y (jy hne hz)
def jU (g k v:Nat):List Nat→ Bool
  | []=>true
  | u :: us=>(qc g k us.length==qc g v u)&&jU g k v us
lemma j2 {g k v:Nat} (f:Nat→ Nat) :
    ∀ m,(∀ i< m,qc g k i=qc g v (f i)) →
      jU g k v ((List.range m).map f).reverse=true
  | 0,_=>rfl
  | m+1,h=>by
    rw[List.range_succ,List.map_append,List.map_singleton,List.reverse_append,
        List.reverse_singleton,List.singleton_append]
    unfold jU
    simp only[List.length_reverse,List.length_map,List.length_range,Bool.and_eq_true,beq_iff_eq]
    exact ⟨h m (Nat.lt_succ_self m),j2 f m fun i hi=>h i (Nat.lt_succ_of_lt hi)⟩
def jg (g:Nat) (L:List Nat):Nat→ List Nat→ List Nat→ Bool
  | 0,acc,_=>L.elem (qq acc.reverse)
  | fuel+1,acc,rem =>
    rem.all fun v=>!jU g acc.length v acc ||
      jg g L fuel (v :: acc) (z9 v rem)
lemma xz {s g:Nat} (hsym:qd s g=true) (L:List Nat)
    (τ:Equiv.Perm (Fin s)) (hτ:qz (qa s g) τ) :
    let f:Nat→ Nat:=fun i=>if h:i< s then (τ ⟨i,h⟩).val else 0
    ∀ (fuel k:Nat) (rem:List Nat),
      k+fuel=s →
      (∀ i,k≤ i→ i< s→ f i∈ rem) →
      jg g L fuel ((List.range k).map f).reverse rem=true →
      L.elem (qq ((List.range s).map f))=true:=by
  intro f fuel
  induction fuel with
  | zero =>
    intro k rem hk _ hbt
    have hks:k=s:=by omega
    subst hks
    simpa [jg] using hbt
  | succ fuel ih =>
    intro k rem hk hrem hbt
    have hks:k< s:=by omega
    have hmem:f k∈ rem:=hrem k le_rfl hks
    unfold jg at hbt
    simp only[List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at hbt
    have hstep:=hbt (f k) hmem
    have hlen:(((List.range k).map f).reverse).length=k:=by simp
    rw[hlen] at hstep
    have hcompat:jU g k (f k) ((List.range k).map f).reverse=true:=by
      refine j2 f k fun i hi=>?_
      have his:i< s:=by omega
      simp only[f,hks,his,↓reduceDIte]
      have hiff:=hτ ⟨k,hks⟩ ⟨i,his⟩
      rw[qi hsym,qi hsym] at hiff
      cases h1:qc g (τ ⟨k,hks⟩).val (τ ⟨i,his⟩).val <;>
        cases h2:qc g k i <;> simp_all
    rw[hcompat] at hstep
    have hnext:jg g L fuel (f k :: ((List.range k).map f).reverse) (z9 (f k) rem)=true:=by
      rcases hstep with h1 | h2
      · exact absurd h1.symm Bool.false_ne_true
      · exact h2
    have hacc:f k :: ((List.range k).map f).reverse=((List.range (k+1)).map f).reverse:=by
      rw[List.range_succ,List.map_append,List.map_singleton,List.reverse_append,
          List.reverse_singleton,List.singleton_append]
    rw[hacc] at hnext
    refine ih (k+1) (z9 (f k) rem) (by omega) (fun i hi1 hi2=>?_) hnext
    have hne:f i≠f k:=by
      simp only[f,hi2,hks,↓reduceDIte]
      intro heq
      have:=congrArg Fin.val (τ.injective (Fin.ext heq))
      simp at this;omega
    exact jy hne (hrem i (by omega) hi2)
def z2 (s g:Nat) (L:List Nat):Bool :=
  qb g fun g =>
  vo L &&
  (L.all fun c=>qt s c&&yg s g c) &&
  jg g L s [] (List.range s)
noncomputable def qn {s:ℕ} (c:ℕ):Equiv.Perm (Fin s) :=
  if h:qt s c=true then
    have hlt:∀ i:Fin s,qg c i.val< s:=fun i=>by
      unfold qt at h
      simp only[qk,Bool.and_eq_true,List.all_eq_true,List.mem_range,
        decide_eq_true_eq] at h
      exact (h.2 i.val i.isLt).1
    Equiv.ofBijective (fun i:Fin s=>⟨qg c i.val,hlt i⟩)
      (Finite.injective_iff_bijective.1 fun a b hab=>by
        unfold qt at h
        simp only[qk,Bool.and_eq_true,List.all_eq_true,List.mem_range,bne_iff_ne,
          decide_eq_true_eq] at h
        have hv:qg c a.val=qg c b.val:=congrArg Fin.val hab
        rcases lt_trichotomy a.val b.val with hlt' | heq | hlt'
        · exact absurd hv.symm ((h.2 b.val b.isLt).2 a.val hlt')
        · exact Fin.ext heq
        · exact absurd hv ((h.2 a.val a.isLt).2 b.val hlt'))
  else Equiv.refl _
lemma qF {s c:ℕ} (h:qt s c=true) (i:Fin s) :
    (qn (s:=s) c i).val=qg c i.val:=by
  unfold qn;simp only[h,↓reduceDIte,Equiv.ofBijective_apply]
lemma vq {s g:ℕ} (hs:s≤8) (hsym:qd s g=true)
    (L:List ℕ) (hok:z2 s g L=true) (f:Equiv.Perm (Fin s)→ ℤ) :
    (∑ τ∈(univ:Finset (Equiv.Perm (Fin s))).filter (qz (qa s g)),f τ) =
      (L.map fun c=>f (qn c)).sum:=by
  unfold z2 at hok
  simp only[qk,Bool.and_eq_true,List.all_eq_true] at hok
  obtain ⟨⟨hnodup_b,hL_ok⟩,hcov⟩:=hok
  have hnodup:L.Nodup:=vp L hnodup_b
  rw[← List.sum_toFinset _ hnodup]
  have hsymG:∀ a b:Nat,a< s→ b< s→ qc g a b=qc g b a:=by
    unfold qd at hsym
    simp only[qk,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at hsym
    intro a b ha hb;exact (hsym a ha).2 b hb
  have hlooG:∀ a:Nat,a< s→ qc g a a=false:=by
    unfold qd at hsym
    simp only[qk,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.not_eq_true'] at hsym
    intro a ha;exact (hsym a ha).1
  let enc:Equiv.Perm (Fin s)→ ℕ:=fun τ =>
    qq ((List.finRange s).map fun i=>(τ i).val)
  have hinv_enc:∀ τ:Equiv.Perm (Fin s),qn (enc τ)=τ:=by
    intro τ;ext i
    have hlt:∀ x∈(List.finRange s).map (fun j:Fin s=>(τ j).val),x<8:=by
      intro x hx;rcases List.mem_map.1 hx with ⟨j,_,rfl⟩;have:=(τ j).isLt;omega
    have hlen:((List.finRange s).map (fun j:Fin s=>(τ j).val)).length=s:=by simp
    have hdec:∀ (k:ℕ) (hk:k< s),qg (enc τ) k=(τ ⟨k,hk⟩).val:=by
      intro k hk
      have:=q9 _ hlt k (by rw[hlen];exact hk)
      simpa [enc,hk] using this
    have hpk:qt s (enc τ)=true:=by
      unfold qt
      simp only[qk,Bool.and_eq_true,List.all_eq_true,List.mem_range,bne_iff_ne,
        decide_eq_true_eq]
      refine ⟨?_,fun a ha=>⟨by rw[hdec a ha];exact (τ ⟨a,ha⟩).isLt,fun b hb=>?_⟩⟩
      · have hbd:∀ l:List Nat,(∀ x∈ l,x<8)→ qq l<2^(3*l.length):=by
          intro l;induction l with
          | nil=>intro _;simp[qq]
          | cons x xs ihl =>
            intro hxl
            have hx:x<8:=hxl x (List.mem_cons_self ..)
            have hxs:=ihl (fun y hy=>hxl y (List.mem_cons_of_mem _ hy))
            have hp:2^(3*(xs.length+1))=8*2^(3*xs.length):=by ring
            simp only[qq,List.length_cons,hp];omega
        simpa [enc,hlen] using hbd _ hlt
      · rw[hdec a ha,hdec b (by omega)]
        intro heq;have:=congrArg Fin.val (τ.injective (Fin.ext heq));simp at this;omega
    rw[qF hpk,hdec i.val i.isLt]
  refine Finset.sum_nbij' enc qn ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    have hτAut:=(mem_filter.1 hτ).2
    let f:Nat→ Nat:=fun i=>if h:i< s then (τ ⟨i,h⟩).val else 0
    have hbt:=xz hsym L τ hτAut s 0 (List.range s) (Nat.zero_add s)
      (fun i _ hi=>List.mem_range.2 (by simp only[hi,↓reduceDIte];exact (τ ⟨i,hi⟩).isLt)) hcov
    have hlist:((List.finRange s).map fun i=>(τ i).val)=(List.range s).map f:=by
      refine List.ext_getElem (by simp) fun i h1 _=>?_
      have hi:i< s:=by simpa using h1
      simp only[List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.cast_mk,f,hi,↓reduceDIte]
    rw[List.mem_toFinset,←z3]
    simpa [enc,hlist] using hbt
  · intro c hc
    obtain ⟨hpc,hac⟩:=hL_ok c (List.mem_toFinset.1 hc)
    refine mem_filter.2 ⟨mem_univ _,fun i j=>?_⟩
    rw[qi hsym,qi hsym,qF hpc,qF hpc]
    unfold yg at hac
    simp only[qk,List.all_eq_true,List.mem_range,beq_iff_eq] at hac
    have hlt_i:qg c i.val< s:=by
      rw[← qF hpc];exact (qn (s:=s) c i).isLt
    have hlt_j:qg c j.val< s:=by
      rw[← qF hpc];exact (qn (s:=s) c j).isLt
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · rw[hsymG _ _ hlt_i hlt_j,hac j.val j.isLt i.val hij,hsymG j.val i.val j.isLt i.isLt]
    · have:i=j:=Fin.ext hij;subst this
      simp[hlooG _ hlt_i,hlooG _ i.isLt]
    · rw[hac i.val i.isLt j.val hij]
  · intro τ _;exact hinv_enc τ
  · intro c hc
    obtain ⟨hpc,_⟩:=hL_ok c (List.mem_toFinset.1 hc)
    have hbd:c<2^(3*s):=by
      unfold qt at hpc;simp only[Bool.and_eq_true,decide_eq_true_eq] at hpc;exact hpc.1
    have hlist:((List.finRange s).map fun i:Fin s=>(qn (s:=s) c i).val) =
        (List.range s).map (qg c):=by
      refine List.ext_getElem (by simp) fun i h1 h2=>?_
      simp only[List.getElem_map,List.getElem_finRange,List.getElem_range]
      exact qF hpc ⟨i,by simpa using h1⟩
    simp only[enc,hlist]
    exact jj s c hbd
  · intro τ _;rw[hinv_enc τ]
noncomputable def jv {N:ℕ} (G:SimpleGraph (Fin N)) (A:Finset (Fin N)):ℕ :=
  ((∑ u∈ A,∑ v∈ A,if G.Adj u v then 1 else 0)/2)*4 +
    A.sup (fun u=>∑ v∈ A,if G.Adj u v then 1 else 0)
lemma xP {N M:ℕ} (G:SimpleGraph (Fin N)) (g:Fin M↪Fin N)
    (A:Finset (Fin M)):jv (G.comap g) A=jv G (A.image g):=by
  unfold jv
  have hdeg:∀ u:Fin M,(∑ v∈ A.image g,if G.Adj (g u) v then 1 else 0) =
      ∑ v∈ A,if (G.comap g).Adj u v then 1 else 0:=fun u=>by
    rw[Finset.sum_image (fun a _ b _ h=>g.injective h)];rfl
  have he:(∑ u∈ A.image g,∑ v∈ A.image g,if G.Adj u v then 1 else 0) =
      ∑ u∈ A,∑ v∈ A,if (G.comap g).Adj u v then 1 else 0:=by
    rw[Finset.sum_image (fun a _ b _ h=>g.injective h)]
    exact sum_congr rfl fun u _=>hdeg u
  rw[he,Finset.sup_image]
  congr 1
  exact Finset.sup_congr rfl fun u _=>(hdeg u).symm
def yM:List ℕ→ ℕ
  | []=>0
  | x :: xs=>yM xs*12+x
noncomputable def qD {N:ℕ} (G:SimpleGraph (Fin N)) (r:Fin 2↪Fin N)
    (A:Finset (Fin N)):ℕ :=
  yM ((A.val.map fun u =>
    ((if G.Adj u (r 0) then 1 else 0)+2*(if G.Adj u (r 1) then 1 else 0))*3 +
      (∑ v∈ A,if G.Adj u v then 1 else 0)).sort (·≤ ·)).reverse
lemma xQ {N M:ℕ} (G:SimpleGraph (Fin N)) (g:Fin M↪Fin N)
    (r:Fin 2↪Fin M) (A:Finset (Fin M)) :
    qD (G.comap g) r A=qD G (r.trans g) (A.image g):=by
  unfold qD
  congr 2
  have himg:(A.image g).val=A.val.map g :=
    Finset.image_val_of_injOn (fun a _ b _ h=>g.injective h)
  rw[himg,Multiset.map_map]
  refine congrArg (fun m=>Multiset.sort m (·≤ ·)) ?_
  refine Multiset.map_congr rfl fun u _=>?_
  simp only[Function.comp_apply,Function.Embedding.trans_apply,comap_adj]
  rw[Finset.sum_image (fun a _ b _ h=>g.injective h)]
def yN:List ℕ→ ℕ
  | []=>0
  | x :: xs=>yN xs*16+x
noncomputable def qS {N:ℕ} (G:SimpleGraph (Fin N)) (r:Fin 4↪Fin N)
    (A:Finset (Fin N)):ℕ :=
  ((∑ u∈ A,∑ v∈ A,if G.Adj u v then 1 else 0)/2)*256 +
    yN ((A.val.map fun u =>
      ∑ i:Fin 4,if G.Adj u (r i) then 2^ i.val else 0).sort (·≤ ·)).reverse
lemma xR {N M:ℕ} (G:SimpleGraph (Fin N)) (g:Fin M↪Fin N)
    (r:Fin 4↪Fin M) (A:Finset (Fin M)) :
    qS (G.comap g) r A=qS G (r.trans g) (A.image g):=by
  unfold qS
  have he:(∑ u∈ A.image g,∑ v∈ A.image g,if G.Adj u v then 1 else 0) =
      ∑ u∈ A,∑ v∈ A,if (G.comap g).Adj u v then 1 else 0:=by
    rw[Finset.sum_image (fun a _ b _ h=>g.injective h)]
    exact sum_congr rfl fun u _=>Finset.sum_image (fun a _ b _ h=>g.injective h)
  rw[he]
  congr 3
  have himg:(A.image g).val=A.val.map g :=
    Finset.image_val_of_injOn (fun a _ b _ h=>g.injective h)
  rw[himg,Multiset.map_map]
  rfl
noncomputable def zf {N:ℕ} (G:SimpleGraph (Fin N)) (r:Fin 6↪Fin N)
    (A:Finset (Fin N)):ℕ :=
  ∑ u∈ A,∑ i:Fin 6,if G.Adj u (r i) then 2^ i.val else 0
lemma xS {N M:ℕ} (G:SimpleGraph (Fin N)) (g:Fin M↪Fin N)
    (r:Fin 6↪Fin M) (A:Finset (Fin M)) :
    zf (G.comap g) r A=zf G (r.trans g) (A.image g):=by
  unfold zf
  rw[Finset.sum_image (fun a _ b _ h=>g.injective h)]
  rfl
def q7 (t:ℕ):ℕ:=((t/3)/2+2*((t/3)%2))*3+(t%3)
def zj (a b c:ℕ):ℕ×ℕ×ℕ :=
  if a≤ b then
    if b≤ c then (a,b,c)
    else if a≤ c then (a,c,b)
    else (c,a,b)
  else
    if a≤ c then (b,a,c)
    else if b≤ c then (b,c,a)
    else (c,b,a)
lemma zk (x y z:ℕ) :
    (({x,y,z}:Multiset ℕ).sort (·≤ ·)) =
      let p:=zj x y z;[p.1,p.2.1,p.2.2]:=by
  have hps:({x,y,z}:Multiset ℕ)=↑(let p:=zj x y z;[p.1,p.2.1,p.2.2]) ∧
      (let p:=zj x y z;[p.1,p.2.1,p.2.2]).Pairwise (·≤ ·):=by
    dsimp only
    unfold zj
    by_cases h1:x≤ y <;> by_cases h2:y≤ z <;> by_cases h3:x≤ z
    · simp only[h1,h2,↓reduceIte]
      refine ⟨by ext k;simp only[Multiset.insert_eq_cons,Multiset.coe_count,Multiset.count_cons,Multiset.count_singleton,List.count_cons,List.count_nil,beq_iff_eq];by_cases hx:x=k <;> by_cases hy:y=k <;> by_cases hz:z=k <;> simp_all [eq_comm],?_⟩
      simp;exact ⟨⟨by omega,by omega⟩,by omega⟩
    · omega
    · simp only[h1,h2,h3,↓reduceIte]
      refine ⟨by ext k;simp only[Multiset.insert_eq_cons,Multiset.coe_count,Multiset.count_cons,Multiset.count_singleton,List.count_cons,List.count_nil,beq_iff_eq];by_cases hx:x=k <;> by_cases hy:y=k <;> by_cases hz:z=k <;> simp_all [eq_comm],?_⟩
      simp;exact ⟨⟨by omega,by omega⟩,by omega⟩
    · simp only[h1,h2,h3,↓reduceIte]
      refine ⟨by ext k;simp only[Multiset.insert_eq_cons,Multiset.coe_count,Multiset.count_cons,Multiset.count_singleton,List.count_cons,List.count_nil,beq_iff_eq];by_cases hx:x=k <;> by_cases hy:y=k <;> by_cases hz:z=k <;> simp_all [eq_comm],?_⟩
      simp;exact ⟨⟨by omega,by omega⟩,by omega⟩
    · simp only[h1,h3,↓reduceIte]
      refine ⟨by ext k;simp only[Multiset.insert_eq_cons,Multiset.coe_count,Multiset.count_cons,Multiset.count_singleton,List.count_cons,List.count_nil,beq_iff_eq];by_cases hx:x=k <;> by_cases hy:y=k <;> by_cases hz:z=k <;> simp_all [eq_comm],?_⟩
      simp;exact ⟨⟨by omega,by omega⟩,by omega⟩
    · simp only[h1,h2,h3,↓reduceIte]
      refine ⟨by ext k;simp only[Multiset.insert_eq_cons,Multiset.coe_count,Multiset.count_cons,Multiset.count_singleton,List.count_cons,List.count_nil,beq_iff_eq];by_cases hx:x=k <;> by_cases hy:y=k <;> by_cases hz:z=k <;> simp_all [eq_comm],?_⟩
      simp;exact ⟨⟨by omega,by omega⟩,by omega⟩
    · omega
    · simp only[h1,h2,h3,↓reduceIte]
      refine ⟨by ext k;simp only[Multiset.insert_eq_cons,Multiset.coe_count,Multiset.count_cons,Multiset.count_singleton,List.count_cons,List.count_nil,beq_iff_eq];by_cases hx:x=k <;> by_cases hy:y=k <;> by_cases hz:z=k <;> simp_all [eq_comm],?_⟩
      simp;exact ⟨⟨by omega,by omega⟩,by omega⟩
  rw[hps.1,Multiset.coe_sort]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2=>le_antisymm h1 h2)
    (List.pairwise_mergeSort' _ _) hps.2 (List.mergeSort_perm _ _)
def zV (τ:Equiv.Perm (Fin 2)) (fk:ℕ):ℕ :=
  if τ 0=0 then fk
  else
    let t0:=(fk/144)%12
    let t1:=(fk/12)%12
    let t2:=fk%12
    let p:=zj (q7 t0) (q7 t1) (q7 t2)
    (p.1*12+p.2.1)*12+p.2.2
lemma zW {N:ℕ} (G:SimpleGraph (Fin N)) (r:Fin 2↪Fin N)
    {u v w:Fin N} (huv:u≠v) (huw:u≠w) (hvw:v≠w) :
    let A:Finset (Fin N):={u,v,w}
    let c (x:Fin N) :=
      ((if G.Adj x (r 0) then 1 else 0)+2*(if G.Adj x (r 1) then 1 else 0))*3 +
        (∑ y∈ A,if G.Adj x y then 1 else 0)
    let p:=zj (c u) (c v) (c w)
    qD G r A=(p.1*12+p.2.1)*12+p.2.2:=by
  unfold qD
  have hval:({u,v,w}:Finset (Fin N)).val=u ::ₘ v ::ₘ {w}:=by
    rw[Finset.insert_val_of_notMem (by simp[huv,huw]),
      Finset.insert_val_of_notMem (by simp[hvw]),Finset.singleton_val]
  simp only[hval,Multiset.map_cons,Multiset.map_singleton]
  have hst:=zk
    (((if G.Adj u (r 0) then 1 else 0)+2*(if G.Adj u (r 1) then 1 else 0))*3 +
      ∑ y∈({u,v,w}:Finset (Fin N)),if G.Adj u y then 1 else 0)
    (((if G.Adj v (r 0) then 1 else 0)+2*(if G.Adj v (r 1) then 1 else 0))*3 +
      ∑ y∈({u,v,w}:Finset (Fin N)),if G.Adj v y then 1 else 0)
    (((if G.Adj w (r 0) then 1 else 0)+2*(if G.Adj w (r 1) then 1 else 0))*3 +
      ∑ y∈({u,v,w}:Finset (Fin N)),if G.Adj w y then 1 else 0)
  rw[Multiset.insert_eq_cons,Multiset.insert_eq_cons] at hst
  rw[hst]
  simp only[List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,yM]
  ring
lemma wE {N:ℕ} (G:SimpleGraph (Fin N)) (r:Fin 2↪Fin N)
    (τ:Equiv.Perm (Fin 2)) {A:Finset (Fin N)} (hA:A.card=3) :
    qD G (τ.toEmbedding.trans r) A=zV τ (qD G r A):=by
  by_cases h0:τ 0=0
  · have h1:τ 1=1:=by
      have hne:τ 1≠0:=by rw[← h0];exact fun h=>absurd (τ.injective h) (by decide)
      have hv:(τ 1).val<2:=(τ 1).isLt
      have hv0:(τ 1).val≠0:=fun h=>hne (Fin.ext h)
      exact Fin.ext (by omega)
    have htr:τ.toEmbedding.trans r=r:=by
      ext i;fin_cases i <;> simp[h0,h1]
    simp[zV,h0,htr]
  · have h01:τ 0=1:=by
      have hv:(τ 0).val<2:=(τ 0).isLt
      have hv0:(τ 0).val≠0:=fun h=>h0 (Fin.ext h)
      exact Fin.ext (by omega)
    have h10:τ 1=0:=by
      have hne:τ 1≠τ 0:=fun h=>absurd (τ.injective h) (by decide)
      rw[h01] at hne
      have hv:(τ 1).val<2:=(τ 1).isLt
      have hv1:(τ 1).val≠1:=fun h=>hne (Fin.ext h)
      exact Fin.ext (by omega)
    rcases Finset.card_eq_three.1 hA with ⟨u,v,w,huv,huw,hvw,rfl⟩
    rw[zW G (τ.toEmbedding.trans r) huv huw hvw,
      zW G r huv huw hvw]
    let S:Finset (Fin N):={u,v,w}
    let c:Fin N→ ℕ:=fun x =>
      ((if G.Adj x (r 0) then 1 else 0)+2*(if G.Adj x (r 1) then 1 else 0))*3 +
        (∑ y∈ S,if G.Adj x y then 1 else 0)
    have hdeg_le:∀ x∈ S,(∑ y∈ S,if G.Adj x y then 1 else 0)≤2:=by
      intro x hx
      have hcardS:S.card=3:=by
        rw[card_insert_of_notMem (by simp[huv,huw]),card_insert_of_notMem (by simp[hvw]),card_singleton]
      have hsum:(∑ y∈ S.erase x,if G.Adj x y then 1 else 0) =
          ∑ y∈ S,if G.Adj x y then 1 else 0:=by
        have hadd:=Finset.add_sum_erase S (fun y=>if G.Adj x y then 1 else 0) hx
        simpa [SimpleGraph.irrefl] using hadd
      rw[← hsum]
      calc (∑ y∈ S.erase x,if G.Adj x y then 1 else 0)
          ≤ ∑ _∈ S.erase x,1:=sum_le_sum fun _ _=>by split_ifs <;> omega
        _=(S.erase x).card:=by simp
        _=2:=by rw[card_erase_of_mem hx,hcardS]
    have hclt:∀ x∈ S,c x<12:=by
      intro x hx;have hd:=hdeg_le x hx
      simp only[c];split_ifs <;> omega
    have hswap:∀ x∈ S,
        ((if G.Adj x (r (τ 0)) then 1 else 0)+2*(if G.Adj x (r (τ 1)) then 1 else 0))*3 +
          (∑ y∈({u,v,w}:Finset (Fin N)),if G.Adj x y then 1 else 0)=q7 (c x):=by
      intro x hx;have hd:=hdeg_le x hx
      simp only[S] at hd
      rw[h01,h10];unfold q7;simp only[c,S]
      split_ifs <;> omega
    have hcu:c u<12:=hclt u (by simp[S])
    have hcv:c v<12:=hclt v (by simp[S])
    have hcw:c w<12:=hclt w (by simp[S])
    simp only[Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      hswap u (by simp[S]),hswap v (by simp[S]),hswap w (by simp[S]),zV,h0,↓reduceIte]
    set p:=zj (c u) (c v) (c w)
    have hp_mem:({p.1,p.2.1,p.2.2}:Multiset ℕ)={c u,c v,c w}:=by
      have hsort:=zk (c u) (c v) (c w)
      have hperm:=Multiset.sort_eq (r:=(·≤ ·)) ({c u,c v,c w}:Multiset ℕ)
      rw[hsort] at hperm
      exact hperm
    have hp_lt:p.1<12∧p.2.1<12∧p.2.2<12:=by
      have hmem:∀ a,a∈({p.1,p.2.1,p.2.2}:Multiset ℕ)→ a<12:=by
        intro a ha;rw[hp_mem] at ha
        simp only[Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      exact ⟨hmem p.1 (by simp),hmem p.2.1 (by simp),hmem p.2.2 (by simp)⟩
    have ht0:(((p.1*12+p.2.1)*12+p.2.2)/144)%12=p.1:=by omega
    have ht1:(((p.1*12+p.2.1)*12+p.2.2)/12)%12=p.2.1:=by omega
    have ht2:((p.1*12+p.2.1)*12+p.2.2)%12=p.2.2:=by omega
    rw[ht0,ht1,ht2]
    have hmap:({q7 (c u),q7 (c v),q7 (c w)}:Multiset ℕ) =
        {q7 p.1,q7 p.2.1,q7 p.2.2}:=by
      simpa [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton] using
        (congrArg (Multiset.map q7) hp_mem).symm
    have hseq:=congrArg (fun m=>Multiset.sort m (·≤ ·)) hmap
    rw[zk,zk] at hseq
    simp only[List.cons.injEq,and_true] at hseq
    rw[hseq.1,hseq.2.1,hseq.2.2]
def zc (τ:Equiv.Perm (Fin 4)) (m:ℕ):ℕ :=
  ∑ i:Fin 4,if (m/2^(τ i).val)%2=1 then 2^ i.val else 0
def xg (τ:Equiv.Perm (Fin 4)) (fk:ℕ):ℕ :=
  let ed:=fk/256
  let a:=zc τ ((fk/16)%16)
  let b:=zc τ (fk%16)
  ed*256+min a b*16+max a b
lemma xa (x y:ℕ) :
    (({x,y}:Multiset ℕ).sort (·≤ ·))=[min x y,max x y]:=by
  have hsorted:([min x y,max x y]:List ℕ).Pairwise (·≤ ·):=by simp
  have hperm:({x,y}:Multiset ℕ)=↑([min x y,max x y]:List ℕ):=by
    by_cases h:x≤ y
    · simp only[min_eq_left h,max_eq_right h];rfl
    · have h':y≤ x:=le_of_not_ge h
      simp only[min_eq_right h',max_eq_left h']
      ext k;simp only[Multiset.insert_eq_cons,Multiset.coe_count,Multiset.count_cons,Multiset.count_singleton,List.count_cons,List.count_nil,beq_iff_eq]
      by_cases hx:x=k <;> by_cases hy:y=k <;> simp_all [eq_comm]
  rw[hperm,Multiset.coe_sort]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2=>le_antisymm h1 h2)
    (List.pairwise_mergeSort' _ _) hsorted (List.mergeSort_perm _ _)
lemma vc {N:ℕ} (G:SimpleGraph (Fin N)) (r:Fin 4↪Fin N)
    {u v:Fin N} (huv:u≠v) :
    qS G r {u,v} =
      (if G.Adj u v then 256 else 0) +
        min (∑ i:Fin 4,if G.Adj u (r i) then 2^ i.val else 0)
            (∑ i:Fin 4,if G.Adj v (r i) then 2^ i.val else 0)*16 +
        max (∑ i:Fin 4,if G.Adj u (r i) then 2^ i.val else 0)
            (∑ i:Fin 4,if G.Adj v (r i) then 2^ i.val else 0):=by
  unfold qS
  have hedge:(∑ a∈({u,v}:Finset (Fin N)),∑ b∈({u,v}:Finset (Fin N)),
      if G.Adj a b then 1 else 0)/2=if G.Adj u v then 1 else 0:=by
    rw[sum_pair huv,sum_pair huv,sum_pair huv]
    by_cases hadj:G.Adj u v
    · simp[hadj,(G.adj_comm _ _).1 hadj,SimpleGraph.irrefl]
    · have hvu:¬ G.Adj v u:=fun h=>hadj ((G.adj_comm _ _).1 h)
      simp[hadj,hvu,SimpleGraph.irrefl]
  have hval:({u,v}:Finset (Fin N)).val=u ::ₘ {v}:=by
    rw[Finset.insert_val_of_notMem (by simp[huv]),Finset.singleton_val]
  rw[hedge,hval,Multiset.map_cons,Multiset.map_singleton]
  have hsp:=xa
    (∑ i:Fin 4,if G.Adj u (r i) then 2^ i.val else 0)
    (∑ i:Fin 4,if G.Adj v (r i) then 2^ i.val else 0)
  rw[Multiset.insert_eq_cons] at hsp
  rw[hsp]
  simp only[List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,yN]
  split_ifs <;> ring
lemma wF {N:ℕ} (G:SimpleGraph (Fin N)) (r:Fin 4↪Fin N)
    (τ:Equiv.Perm (Fin 4)) {A:Finset (Fin N)} (hA:A.card=2) :
    qS G (τ.toEmbedding.trans r) A=xg τ (qS G r A):=by
  rcases Finset.card_eq_two.1 hA with ⟨u,v,huv,rfl⟩
  rw[vc G (τ.toEmbedding.trans r) huv,vc G r huv]
  let m0:=∑ i:Fin 4,if G.Adj u (r i) then 2^ i.val else 0
  let m1:=∑ i:Fin 4,if G.Adj v (r i) then 2^ i.val else 0
  have hm0:m0<16:=by
    have:m0≤ ∑ i:Fin 4,2^ i.val:=sum_le_sum fun i _=>by split_ifs <;> simp
    have h15:(∑ i:Fin 4,2^ i.val)=15:=by decide
    omega
  have hm1:m1<16:=by
    have:m1≤ ∑ i:Fin 4,2^ i.val:=sum_le_sum fun i _=>by split_ifs <;> simp
    have h15:(∑ i:Fin 4,2^ i.val)=15:=by decide
    omega
  have hpm:∀ w:Fin N,
      (∑ i:Fin 4,if G.Adj w (r (τ i)) then 2^ i.val else 0) =
        zc τ (∑ i:Fin 4,if G.Adj w (r i) then 2^ i.val else 0):=by
    intro w;unfold zc
    refine sum_congr rfl fun i _=>?_
    have hbit:=jc (fun j:Fin 4=>decide (G.Adj w (r j))) (τ i)
    have hsum_eq:(∑ j:Fin 4,if G.Adj w (r j) then 2^ j.val else 0) =
        ∑ j:Fin 4,if decide (G.Adj w (r j))=true then 2^ j.val else 0 :=
      sum_congr rfl fun j _=>by simp
    rw[hsum_eq,hbit]
    by_cases h:G.Adj w (r (τ i)) <;> simp[h]
  simp only[Function.Embedding.trans_apply,Equiv.coe_toEmbedding,hpm]
  unfold xg
  change (if G.Adj u v then 256 else 0)+min (zc τ m0) (zc τ m1)*16 +
      max (zc τ m0) (zc τ m1) =
    ((if G.Adj u v then 256 else 0)+min m0 m1*16+max m0 m1)/256*256 +
      min (zc τ (((if G.Adj u v then 256 else 0)+min m0 m1*16+max m0 m1)/16%16))
          (zc τ (((if G.Adj u v then 256 else 0)+min m0 m1*16+max m0 m1)%16))*16 +
      max (zc τ (((if G.Adj u v then 256 else 0)+min m0 m1*16+max m0 m1)/16%16))
          (zc τ (((if G.Adj u v then 256 else 0)+min m0 m1*16+max m0 m1)%16))
  have hlo:min m0 m1<16:=by omega
  have hhi:max m0 m1<16:=by omega
  have hdiv256:((if G.Adj u v then 256 else 0)+min m0 m1*16+max m0 m1)/256*256 =
      if G.Adj u v then 256 else 0:=by split_ifs <;> omega
  have hdiv16:((if G.Adj u v then 256 else 0)+min m0 m1*16+max m0 m1)/16%16=min m0 m1:=by
    split_ifs <;> omega
  have hmod16:((if G.Adj u v then 256 else 0)+min m0 m1*16+max m0 m1)%16=max m0 m1:=by
    split_ifs <;> omega
  rw[hdiv256,hdiv16,hmod16]
  by_cases hle:m0≤ m1
  · simp[min_eq_left hle,max_eq_right hle]
  · have hle':m1≤ m0:=le_of_not_ge hle
    simp[min_eq_right hle',max_eq_left hle',min_comm,max_comm]
def qj (g:Nat) (S:List Nat) (v:Nat):Nat :=
  (S.map fun u=>if qc g v u then 1 else 0).sum
def qx (g:Nat) (S:List Nat) (v:Nat):Nat :=
  32*qj g S v+(S.map fun u=>if qc g v u then qj g S u else 0).sum
def vF (x:Nat):List Nat→ List Nat
  | []=>[x]
  | y :: ys=>if x≤ y then x :: y :: ys else y :: vF x ys
def zK:List Nat→ List Nat
  | []=>[]
  | x :: xs=>qb x fun x=>vF x (zK xs)
lemma vw (x:Nat):∀ L:List Nat,(vF x L).Perm (x :: L)
  | []=>List.Perm.refl _
  | y :: ys=>by
    unfold vF;split_ifs
    · exact List.Perm.refl _
    · exact ((vw x ys).cons y).trans (List.Perm.swap x y ys)
lemma vs (x:Nat):∀ L:List Nat,L.Pairwise (·≤ ·)→ (vF x L).Pairwise (·≤ ·)
  | [],_=>List.pairwise_singleton _ _
  | y :: ys,h=>by
    unfold vF;split_ifs with hxy
    · rw[List.pairwise_cons] at h ⊢
      refine ⟨fun z hz=>?_,List.pairwise_cons.2 h⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact hxy
      · exact le_trans hxy (h.1 z hz')
    · rw[List.pairwise_cons] at h ⊢
      refine ⟨fun z hz=>?_,vs x ys h.2⟩
      have hz':z∈ x :: ys:=(vw x ys).subset hz
      rcases List.mem_cons.1 hz' with rfl | hz''
      · omega
      · exact h.1 z hz''
lemma zA (L:List Nat):zK L=L.mergeSort (·≤ ·):=by
  have hpw:(zK L).Pairwise (·≤ ·):=by
    induction L with
    | nil=>exact List.Pairwise.nil
    | cons x xs ih=>unfold zK;rw[qk];exact vs x (zK xs) ih
  have hp:(zK L).Perm L:=by
    clear hpw
    induction L with
    | nil=>exact List.Perm.refl _
    | cons x xs ih=>unfold zK;rw[qk];exact (vw x (zK xs)).trans (ih.cons x)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2=>le_antisymm h1 h2)
    hpw (List.pairwise_mergeSort' _ _) (hp.trans (List.mergeSort_perm _ _).symm)
def zG (g:Nat) (S:List Nat):Nat :=
  jN (zK (S.map (qx g S))).reverse
lemma zI {s:ℕ} (f:Fin s→ ℕ) :
    (∑ i:Fin s,f i)=((List.finRange s).map f).sum:=by
  have h1:(Finset.univ:Finset (Fin s)).val=↑(List.finRange s):=by
    ext x;simp[List.count_finRange]
  simp only[Finset.sum,h1,Multiset.map_coe,Multiset.sum_coe]
lemma xl {s g:ℕ} (hsym:qd 8 g=true)
    (enumS:Fin s↪Fin 8) :
    zG g ((List.finRange s).map fun i=>(enumS i).val) =
      zU ((qa 8 g).comap enumS):=by
  let S:List Nat:=(List.finRange s).map fun i=>(enumS i).val
  have hdeg:∀ i:Fin s,qj g S (enumS i).val =
      ∑ j:Fin s,if ((qa 8 g).comap enumS).Adj i j then 1 else 0:=by
    intro i;unfold qj
    rw[zI]
    simp only[S,List.map_map]
    congr 1;refine List.map_congr_left fun j _=>?_
    simp only[Function.comp_apply,comap_adj,qi hsym]
  have hvc:∀ i:Fin s,qx g S (enumS i).val =
      jr ((qa 8 g).comap enumS) i:=by
    intro i;unfold qx jr
    rw[hdeg i];congr 1
    rw[zI]
    have hmapS:(S.map fun u=>if qc g (enumS i).val u then qj g S u else 0) =
        (List.finRange s).map fun j=>if qc g (enumS i).val (enumS j).val then qj g S (enumS j).val else 0:=by
      simp only[S,List.map_map];rfl
    rw[hmapS]
    congr 1;refine List.map_congr_left fun j _=>?_
    simp only[hdeg j,comap_adj,qi hsym]
  unfold zG zU
  rw[zA]
  have huniv:(Finset.univ:Finset (Fin s)).val=↑(List.finRange s):=by
    ext x;simp[List.count_finRange]
  rw[huniv,Multiset.map_coe,Multiset.coe_sort]
  congr 3
  have hmapS2:S.map (qx g S)=(List.finRange s).map fun i=>qx g S (enumS i).val:=by
    simp only[S,List.map_map];rfl
  rw[hmapS2]
  exact List.map_congr_left fun i _=>hvc i
def jL {α:Type} (z:Int) (k:Int→ α):α :=
  match z with
  | .ofNat n=>qb n fun n=>k (.ofNat n)
  | .negSucc n=>qb n fun n=>k (.negSucc n)
lemma j6 {α:Type} (z:Int) (k:Int→ α):jL z k=k z:=by
  cases z <;> simp[jL,qk]
lemma jm (L:List Nat):L.sum=L.foldl (·+·) 0:=by
  have h:∀ acc,L.foldl (·+·) acc=acc+L.sum:=by
    induction L with
    | nil=>intro acc;simp
    | cons a as ih=>intro acc;simp only[List.foldl_cons,List.sum_cons,ih];omega
  rw[h 0,Nat.zero_add]
def qI:List (Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8) :=
  [(0,1,2,3,4,5,6,7),(0,2,1,3,4,5,6,7),(0,3,1,2,4,5,6,7),(0,4,1,2,3,5,6,7),(0,5,1,2,3,4,6,7),(0,6,1,2,3,4,5,7),(0,7,1,2,3,4,5,6),(1,2,0,3,4,5,6,7),(1,3,0,2,4,5,6,7),(1,4,0,2,3,5,6,7),(1,5,0,2,3,4,6,7),(1,6,0,2,3,4,5,7),(1,7,0,2,3,4,5,6),(2,3,0,1,4,5,6,7),(2,4,0,1,3,5,6,7),(2,5,0,1,3,4,6,7),(2,6,0,1,3,4,5,7),(2,7,0,1,3,4,5,6),(3,4,0,1,2,5,6,7),(3,5,0,1,2,4,6,7),(3,6,0,1,2,4,5,7),(3,7,0,1,2,4,5,6),(4,5,0,1,2,3,6,7),(4,6,0,1,2,3,5,7),(4,7,0,1,2,3,5,6),(5,6,0,1,2,3,4,7),(5,7,0,1,2,3,4,6),(6,7,0,1,2,3,4,5)]
def qh:List (Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8) :=
  [(0,1,2,3,4,5,6,7),(0,1,2,4,3,5,6,7),(0,1,2,5,3,4,6,7),(0,1,2,6,3,4,5,7),(0,1,2,7,3,4,5,6),(0,1,3,4,2,5,6,7),(0,1,3,5,2,4,6,7),(0,1,3,6,2,4,5,7),(0,1,3,7,2,4,5,6),(0,1,4,5,2,3,6,7),(0,1,4,6,2,3,5,7),(0,1,4,7,2,3,5,6),(0,1,5,6,2,3,4,7),(0,1,5,7,2,3,4,6),(0,1,6,7,2,3,4,5),(0,2,3,4,1,5,6,7),(0,2,3,5,1,4,6,7),(0,2,3,6,1,4,5,7),(0,2,3,7,1,4,5,6),(0,2,4,5,1,3,6,7),(0,2,4,6,1,3,5,7),(0,2,4,7,1,3,5,6),(0,2,5,6,1,3,4,7),(0,2,5,7,1,3,4,6),(0,2,6,7,1,3,4,5),(0,3,4,5,1,2,6,7),(0,3,4,6,1,2,5,7),(0,3,4,7,1,2,5,6),(0,3,5,6,1,2,4,7),(0,3,5,7,1,2,4,6),(0,3,6,7,1,2,4,5),(0,4,5,6,1,2,3,7),(0,4,5,7,1,2,3,6),(0,4,6,7,1,2,3,5),(0,5,6,7,1,2,3,4),(1,2,3,4,0,5,6,7),(1,2,3,5,0,4,6,7),(1,2,3,6,0,4,5,7),(1,2,3,7,0,4,5,6),(1,2,4,5,0,3,6,7),(1,2,4,6,0,3,5,7),(1,2,4,7,0,3,5,6),(1,2,5,6,0,3,4,7),(1,2,5,7,0,3,4,6),(1,2,6,7,0,3,4,5),(1,3,4,5,0,2,6,7),(1,3,4,6,0,2,5,7),(1,3,4,7,0,2,5,6),(1,3,5,6,0,2,4,7),(1,3,5,7,0,2,4,6),(1,3,6,7,0,2,4,5),(1,4,5,6,0,2,3,7),(1,4,5,7,0,2,3,6),(1,4,6,7,0,2,3,5),(1,5,6,7,0,2,3,4),(2,3,4,5,0,1,6,7),(2,3,4,6,0,1,5,7),(2,3,4,7,0,1,5,6),(2,3,5,6,0,1,4,7),(2,3,5,7,0,1,4,6),(2,3,6,7,0,1,4,5),(2,4,5,6,0,1,3,7),(2,4,5,7,0,1,3,6),(2,4,6,7,0,1,3,5),(2,5,6,7,0,1,3,4),(3,4,5,6,0,1,2,7),(3,4,5,7,0,1,2,6),(3,4,6,7,0,1,2,5),(3,5,6,7,0,1,2,4),(4,5,6,7,0,1,2,3)]
def qX:List (Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8) :=
  [(0,1,2,3,4,5,6,7),(0,1,2,3,4,6,5,7),(0,1,2,3,4,7,5,6),(0,1,2,3,5,6,4,7),(0,1,2,3,5,7,4,6),(0,1,2,3,6,7,4,5),(0,1,2,4,5,6,3,7),(0,1,2,4,5,7,3,6),(0,1,2,4,6,7,3,5),(0,1,2,5,6,7,3,4),(0,1,3,4,5,6,2,7),(0,1,3,4,5,7,2,6),(0,1,3,4,6,7,2,5),(0,1,3,5,6,7,2,4),(0,1,4,5,6,7,2,3),(0,2,3,4,5,6,1,7),(0,2,3,4,5,7,1,6),(0,2,3,4,6,7,1,5),(0,2,3,5,6,7,1,4),(0,2,4,5,6,7,1,3),(0,3,4,5,6,7,1,2),(1,2,3,4,5,6,0,7),(1,2,3,4,5,7,0,6),(1,2,3,4,6,7,0,5),(1,2,3,5,6,7,0,4),(1,2,4,5,6,7,0,3),(1,3,4,5,6,7,0,2),(2,3,4,5,6,7,0,1)]
def jV:List (Fin 4×Fin 4) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def qe:List (Fin 6×Fin 6×Fin 6) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),(1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]
def xt :
    (qI.map fun t=>({t.1,t.2.1}:Finset (Fin 8))).Nodup ∧
    (qI.map fun t=>({t.1,t.2.1}:Finset (Fin 8))).toFinset=(univ:Finset (Fin 8)).powersetCard 2 ∧
    qI.all (fun t =>
      ({t.1,t.2.1}:Finset (Fin 8))ᶜ=={t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1,t.2.2.2.2.2.2.1,t.2.2.2.2.2.2.2} &&
      ([t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.1.val,t.2.2.2.2.1.val,t.2.2.2.2.2.1.val,t.2.2.2.2.2.2.1.val,t.2.2.2.2.2.2.2.val]:List Nat).Nodup)=true:=by
  decide +kernel
def vx :
    (qh.map fun t=>({t.1,t.2.1,t.2.2.1,t.2.2.2.1}:Finset (Fin 8))).Nodup ∧
    (qh.map fun t=>({t.1,t.2.1,t.2.2.1,t.2.2.2.1}:Finset (Fin 8))).toFinset=(univ:Finset (Fin 8)).powersetCard 4 ∧
    qh.all (fun t =>
      ({t.1,t.2.1,t.2.2.1,t.2.2.2.1}:Finset (Fin 8))ᶜ=={t.2.2.2.2.1,t.2.2.2.2.2.1,t.2.2.2.2.2.2.1,t.2.2.2.2.2.2.2} &&
      ([t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.1.val,t.2.2.2.2.1.val,t.2.2.2.2.2.1.val,t.2.2.2.2.2.2.1.val,t.2.2.2.2.2.2.2.val]:List Nat).Nodup)=true:=by
  decide +kernel
def kD :
    (qX.map fun t=>({t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1}:Finset (Fin 8))).Nodup ∧
    (qX.map fun t=>({t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1}:Finset (Fin 8))).toFinset=(univ:Finset (Fin 8)).powersetCard 6 ∧
    qX.all (fun t =>
      ({t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1}:Finset (Fin 8))ᶜ=={t.2.2.2.2.2.2.1,t.2.2.2.2.2.2.2} &&
      ([t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.1.val,t.2.2.2.2.1.val,t.2.2.2.2.2.1.val,t.2.2.2.2.2.2.1.val,t.2.2.2.2.2.2.2.val]:List Nat).Nodup)=true:=by
  decide +kernel
def yO :
    (jV.map fun p=>({p.1,p.2}:Finset (Fin 4))).Nodup ∧
    (jV.map fun p=>({p.1,p.2}:Finset (Fin 4))).toFinset=(univ:Finset (Fin 4)).powersetCard 2 ∧
    jV.all (fun p=>p.1 != p.2)=true:=by
  decide +kernel
def xY :
    (qe.map fun p=>({p.1,p.2.1,p.2.2}:Finset (Fin 6))).Nodup ∧
    (qe.map fun p=>({p.1,p.2.1,p.2.2}:Finset (Fin 6))).toFinset=(univ:Finset (Fin 6)).powersetCard 3 ∧
    qe.all (fun p=>p.1 != p.2.1&&p.1 != p.2.2&&p.2.1 != p.2.2)=true:=by
  decide +kernel
def qR (a b:ℕ):ℕ×ℕ:=if a≤ b then (a,b) else (b,a)
def zn (p:ℕ×ℕ):ℕ:=p.1*1024+p.2
lemma xZ {s nf:ℕ} (σ:SimpleGraph (Fin s))
    (qRaw:ℕ→ ℕ→ ℤ) (hq_sym:∀ a b,qRaw a b=qRaw b a)
    (act:Equiv.Perm (Fin s)→ ℕ→ ℕ)
    (h_act_mul:∀ τ ρ:Equiv.Perm (Fin s),qz σ τ→ qz σ ρ→ ∀ a< nf,
      act τ (act ρ a)=act (ρ*τ) a)
    (h_act_lt:∀ τ:Equiv.Perm (Fin s),qz σ τ→ ∀ a< nf,act τ a< nf)
    (om:ℕ→ ℕ→ ℕ) (h_om_sym:∀ a b,om a b=om b a)
    (h_om_aut:∀ τ:Equiv.Perm (Fin s),qz σ τ→ ∀ a< nf,∀ b< nf,
      om (act τ a) (act τ b)=om a b)
    (ov:ℕ→ ℤ)
    (h_ov_min:∀ a< nf,∀ b< nf,a≤ b →
      (∀ τ:Equiv.Perm (Fin s),qz σ τ →
        zn (a,b)≤ zn (qR (act τ a) (act τ b))) →
      ov (om a b)=∑ τ∈(univ:Finset (Equiv.Perm (Fin s))).filter (qz σ),
        qRaw (act τ a) (act τ b)) :
    ∀ a< nf,∀ b< nf,
      ov (om a b)=∑ τ∈(univ:Finset (Equiv.Perm (Fin s))).filter (qz σ),
        qRaw (act τ a) (act τ b):=by
  intro a ha b hb
  let Aut:Finset (Equiv.Perm (Fin s)):=(univ:Finset (Equiv.Perm (Fin s))).filter (qz σ)
  have h1:(1:Equiv.Perm (Fin s))∈ Aut:=mem_filter.2 ⟨mem_univ _,fun _ _=>Iff.rfl⟩
  let score:Equiv.Perm (Fin s)→ ℕ:=fun ρ=>zn (qR (act ρ a) (act ρ b))
  obtain ⟨ρ0,hρ0_mem,hρ0_min⟩:=Aut.exists_min_image score ⟨1,h1⟩
  have hρ0:qz σ ρ0:=(mem_filter.1 hρ0_mem).2
  set p:=qR (act ρ0 a) (act ρ0 b)
  have hp1:p.1< nf:=by
    dsimp only[p];unfold qR;split_ifs <;> exact h_act_lt ρ0 hρ0 _ (by assumption)
  have hp2:p.2< nf:=by
    dsimp only[p];unfold qR;split_ifs <;> exact h_act_lt ρ0 hρ0 _ (by assumption)
  have hp_le:p.1≤ p.2:=by
    dsimp only[p];unfold qR;split_ifs <;> omega
  have hp_om:om a b=om p.1 p.2:=by
    rw[← h_om_aut ρ0 hρ0 a ha b hb]
    dsimp only[p];unfold qR;split_ifs
    · rfl
    · exact h_om_sym _ _
  have hp_min:∀ τ:Equiv.Perm (Fin s),qz σ τ →
      zn (p.1,p.2)≤ zn (qR (act τ p.1) (act τ p.2)):=by
    intro τ hτ
    have hρτ:ρ0*τ∈ Aut:=mem_filter.2 ⟨mem_univ _,zL hρ0 hτ⟩
    have hmin:=hρ0_min (ρ0*τ) hρτ
    have hact_eq:qR (act τ p.1) (act τ p.2)=qR (act (ρ0*τ) a) (act (ρ0*τ) b):=by
      have ha':=h_act_mul τ ρ0 hτ hρ0 a ha
      have hb':=h_act_mul τ ρ0 hτ hρ0 b hb
      have hcomm:∀ x y:ℕ,qR x y=qR y x:=fun x y=>by
        unfold qR;split_ifs <;> first | rfl | exact Prod.ext (by omega) (by omega)
      dsimp only[p]
      by_cases hle:act ρ0 a≤ act ρ0 b
      · simp only[qR,hle,↓reduceIte,ha',hb']
      · simp only[qR,hle,↓reduceIte,ha',hb']
        exact hcomm _ _
    rw[hact_eq];exact hmin
  rw[hp_om,h_ov_min p.1 hp1 p.2 hp2 hp_le hp_min]
  have hsum_eq:(∑ τ∈ Aut,qRaw (act τ (act ρ0 a)) (act τ (act ρ0 b))) =
      ∑ τ∈ Aut,qRaw (act τ a) (act τ b):=by
    refine Finset.sum_nbij' (fun τ=>ρ0*τ) (fun τ=>ρ0⁻¹*τ) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ;exact mem_filter.2 ⟨mem_univ _,zL hρ0 (mem_filter.1 hτ).2⟩
    · intro τ hτ;exact mem_filter.2 ⟨mem_univ _,zL (vn hρ0) (mem_filter.1 hτ).2⟩
    · intro τ _;simp
    · intro τ _;simp
    · intro τ hτ;rw[h_act_mul τ ρ0 (mem_filter.1 hτ).2 hρ0 a ha,h_act_mul τ ρ0 (mem_filter.1 hτ).2 hρ0 b hb]
  have hcase:(p.1=act ρ0 a∧p.2=act ρ0 b)∨(p.1=act ρ0 b∧p.2=act ρ0 a):=by
    dsimp only[p];unfold qR;split_ifs <;> simp
  rcases hcase with ⟨h1',h2'⟩ | ⟨h1',h2'⟩
  · rw[h1',h2'];exact hsum_eq
  · rw[h1',h2']
    have hsw:(∑ τ∈ Aut,qRaw (act τ (act ρ0 b)) (act τ (act ρ0 a))) =
        ∑ τ∈ Aut,qRaw (act τ (act ρ0 a)) (act τ (act ρ0 b)) :=
      sum_congr rfl fun τ _=>hq_sym _ _
    rw[hsw];exact hsum_eq
lemma qs {α β:Type*} [DecidableEq β]
    (L:List α) (f:α→ Finset β) (T:Finset (Finset β)) (g:Finset β→ ℤ)
    (hnodup:(L.map f).Nodup) (hto:(L.map f).toFinset=T) :
    (∑ S∈ T,g S)=(L.map fun x=>g (f x)).sum:=by
  rw[← hto,List.sum_toFinset _ hnodup,List.map_map];rfl
lemma jn {m d:ℕ} (rem:Fin m↪Fin 8) (S:Finset (Fin 8))
    (himg:Finset.univ.image rem=Sᶜ) (F:Finset (Fin 8)→ Finset (Fin 8)→ ℤ) :
    (∑ p∈ Sᶜ.powersetCard d ×ˢ Sᶜ.powersetCard d,F p.1 p.2) =
      ∑ p∈(univ:Finset (Fin m)).powersetCard d ×ˢ (univ:Finset (Fin m)).powersetCard d,
        F (p.1.image rem) (p.2.image rem):=by
  have hbij1:∀ A∈ Sᶜ.powersetCard d,
      ∃ A0∈(univ:Finset (Fin m)).powersetCard d,A0.image rem=A:=by
    intro A hA
    rcases mem_powersetCard.1 hA with ⟨hsub,hcard⟩
    let A0:Finset (Fin m):=univ.filter fun i=>rem i∈ A
    have hA0:A0.image rem=A:=by
      ext y;simp only[mem_image,mem_filter,mem_univ,true_and,A0]
      constructor
      · rintro ⟨i,hi,rfl⟩;exact hi
      · intro hy;rcases mem_image.1 (himg.symm ▸ hsub hy) with ⟨i,_,rfl⟩;exact ⟨i,hy,rfl⟩
    refine ⟨A0,mem_powersetCard.2 ⟨subset_univ _,?_⟩,hA0⟩
    rw[← card_image_of_injective A0 rem.injective,hA0,hcard]
  refine Finset.sum_nbij'
    (fun p=>(univ.filter (fun i=>rem i∈ p.1),univ.filter (fun i=>rem i∈ p.2)))
    (fun p=>(p.1.image rem,p.2.image rem))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases mem_product.1 hp with ⟨h1,h2⟩
    rcases hbij1 p.1 h1 with ⟨A0,hA0,hA0eq⟩
    rcases hbij1 p.2 h2 with ⟨B0,hB0,hB0eq⟩
    have h1eq:univ.filter (fun i=>rem i∈ p.1)=A0:=by
      ext i;simp only[mem_filter,mem_univ,true_and,←hA0eq,mem_image]
      exact ⟨fun ⟨j,hj,hji⟩=>rem.injective hji ▸ hj,fun hi=>⟨i,hi,rfl⟩⟩
    have h2eq:univ.filter (fun i=>rem i∈ p.2)=B0:=by
      ext i;simp only[mem_filter,mem_univ,true_and,←hB0eq,mem_image]
      exact ⟨fun ⟨j,hj,hji⟩=>rem.injective hji ▸ hj,fun hi=>⟨i,hi,rfl⟩⟩
    exact mem_product.2 ⟨h1eq ▸ hA0,h2eq ▸ hB0⟩
  · intro p hp
    rcases mem_product.1 hp with ⟨h1,h2⟩
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨?_,?_⟩,mem_powersetCard.2 ⟨?_,?_⟩⟩
    · intro y hy;rw[← himg];rcases mem_image.1 hy with ⟨i,_,rfl⟩;exact mem_image_of_mem rem (mem_univ i)
    · rw[card_image_of_injective _ rem.injective,(mem_powersetCard.1 h1).2]
    · intro y hy;rw[← himg];rcases mem_image.1 hy with ⟨i,_,rfl⟩;exact mem_image_of_mem rem (mem_univ i)
    · rw[card_image_of_injective _ rem.injective,(mem_powersetCard.1 h2).2]
  · intro p hp
    rcases mem_product.1 hp with ⟨h1,h2⟩
    have hsub1:=(mem_powersetCard.1 h1).1;have hsub2:=(mem_powersetCard.1 h2).1
    refine Prod.ext ?_ ?_
    · ext y;simp only[mem_image,mem_filter,mem_univ,true_and]
      exact ⟨fun ⟨i,hi,h⟩=>h ▸ hi,fun hy=>by rcases mem_image.1 (himg.symm ▸ hsub1 hy) with ⟨i,_,rfl⟩;exact ⟨i,hy,rfl⟩⟩
    · ext y;simp only[mem_image,mem_filter,mem_univ,true_and]
      exact ⟨fun ⟨i,hi,h⟩=>h ▸ hi,fun hy=>by rcases mem_image.1 (himg.symm ▸ hsub2 hy) with ⟨i,_,rfl⟩;exact ⟨i,hy,rfl⟩⟩
  · intro p _
    refine Prod.ext ?_ ?_
    · ext i;simp only[mem_filter,mem_univ,true_and,mem_image]
      exact ⟨fun ⟨j,hj,hji⟩=>rem.injective hji ▸ hj,fun hi=>⟨i,hi,rfl⟩⟩
    · ext i;simp only[mem_filter,mem_univ,true_and,mem_image]
      exact ⟨fun ⟨j,hj,hji⟩=>rem.injective hji ▸ hj,fun hi=>⟨i,hi,rfl⟩⟩
  · intro p hp
    rcases mem_product.1 hp with ⟨h1,h2⟩
    have hsub1:=(mem_powersetCard.1 h1).1;have hsub2:=(mem_powersetCard.1 h2).1
    have e1:(univ.filter fun i=>rem i∈ p.1).image rem=p.1:=by
      ext y;simp only[mem_image,mem_filter,mem_univ,true_and]
      exact ⟨fun ⟨i,hi,h⟩=>h ▸ hi,fun hy=>by rcases mem_image.1 (himg.symm ▸ hsub1 hy) with ⟨i,_,rfl⟩;exact ⟨i,hy,rfl⟩⟩
    have e2:(univ.filter fun i=>rem i∈ p.2).image rem=p.2:=by
      ext y;simp only[mem_image,mem_filter,mem_univ,true_and]
      exact ⟨fun ⟨i,hi,h⟩=>h ▸ hi,fun hy=>by rcases mem_image.1 (himg.symm ▸ hsub2 hy) with ⟨i,_,rfl⟩;exact ⟨i,hy,rfl⟩⟩
    rw[e1,e2]
def qE (c m:Nat):Nat :=
  (if (m/ Nat.pow 2 (qg c 0))%2==1 then 1 else 0) +
  (if (m/ Nat.pow 2 (qg c 1))%2==1 then 2 else 0) +
  (if (m/ Nat.pow 2 (qg c 2))%2==1 then 4 else 0) +
  (if (m/ Nat.pow 2 (qg c 3))%2==1 then 8 else 0)
lemma z4 {c:Nat} (hc:qt 4 c=true) (m:Nat) :
    qE c m=zc (qn c) m:=by
  unfold qE zc
  rw[Fin.sum_univ_four]
  simp only[qF hc,beq_iff_eq];rfl
def qu (c m:Nat):Nat :=
  (if (m/ Nat.pow 2 (qg c 0))%2==1 then 1 else 0) +
  (if (m/ Nat.pow 2 (qg c 1))%2==1 then 2 else 0) +
  (if (m/ Nat.pow 2 (qg c 2))%2==1 then 4 else 0) +
  (if (m/ Nat.pow 2 (qg c 3))%2==1 then 8 else 0) +
  (if (m/ Nat.pow 2 (qg c 4))%2==1 then 16 else 0) +
  (if (m/ Nat.pow 2 (qg c 5))%2==1 then 32 else 0)
lemma j0 {g:ℕ} (r:Fin 6↪Fin 8)
    {c:ℕ} (hc:qt 6 c=true) (u:Fin 8) :
    zf (qa 8 g) ((qn (s:=6) c).toEmbedding.trans r) {u} =
      qu c (zf (qa 8 g) r {u}):=by
  unfold zf qu
  simp only[sum_singleton,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
  rw[Fin.sum_univ_six]
  have hbit:∀ j:Fin 6,
      (((∑ i:Fin 6,if (qa 8 g).Adj u (r i) then 2^ i.val else 0)/2^ j.val)%2==1) =
        decide ((qa 8 g).Adj u (r j)):=by
    intro j
    have hsum:(∑ i:Fin 6,if (qa 8 g).Adj u (r i) then 2^ i.val else 0) =
        ∑ i:Fin 6,if decide ((qa 8 g).Adj u (r i))=true then 2^ i.val else 0 :=
      sum_congr rfl fun i _=>by simp
    rw[hsum,jc]
    by_cases h:(qa 8 g).Adj u (r j) <;> simp[h]
  have hstep:∀ k:Fin 6,
      (if (qa 8 g).Adj u (r (qn (s:=6) c k)) then 2^ k.val else 0) =
      (if ((∑ i:Fin 6,if (qa 8 g).Adj u (r i) then 2^ i.val else 0) /
          2^ qg c k.val)%2==1 then 2^ k.val else 0):=by
    intro k
    rw[← qF hc k,hbit (qn (s:=6) c k)]
    by_cases h:(qa 8 g).Adj u (r (qn (s:=6) c k)) <;> simp[h]
  rw[hstep 0,hstep 1,hstep 2,hstep 3,hstep 4,hstep 5];rfl
def jo:List Nat:=[0x688,0x4c8,0x650,0x2d0,0x458,0x298,0x681,0x4c1,0x611,0xd1,0x419,0x99,0x642,0x2c2,0x60a,0xca,0x21a,0x5a,0x443,0x283,0x40b,0x8b,0x213,0x53]
def jw (bits:Nat):List Nat→ Nat
  | []=>0
  | x :: xs=>x+Nat.pow 2 bits*jw bits xs
lemma yP (bits:Nat) (l:List Nat) (hlt:∀ x∈ l,x<2^ bits) :
    ∀ i< l.length,(jw bits l/ Nat.pow 2 (bits*i))%2^ bits=l[i]!:=by
  induction l with
  | nil=>intro i hi;simp at hi
  | cons a as ih =>
    intro i hi
    have ha:a<2^ bits:=hlt a (List.mem_cons_self ..)
    have has:∀ x∈ as,x<2^ bits:=fun x hx=>hlt x (List.mem_cons_of_mem _ hx)
    cases i with
    | zero =>
      simp only[jw,zD,Nat.mul_zero,pow_zero,Nat.div_one,List.getElem!_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some]
      rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    | succ i' =>
      simp only[jw,zD,Nat.mul_succ,Nat.add_comm (bits*i') bits,pow_add,←Nat.div_div_eq_div_mul]
      rw[Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide:0<2)),Nat.div_eq_of_lt ha,zero_add]
      have h1:=ih has i' (by simp at hi;omega)
      simpa only[zD,List.getElem!_eq_getElem?_getD,List.getElem?_cons_succ] using h1
def xb (g a b c d:Nat):Nat :=
  qb (if qc g a b then 1 else 0) fun e01 =>
  qb (if qc g a c then 1 else 0) fun e02 =>
  qb (if qc g a d then 1 else 0) fun e03 =>
  qb (if qc g b c then 1 else 0) fun e12 =>
  qb (if qc g b d then 1 else 0) fun e13 =>
  qb (if qc g c d then 1 else 0) fun e23 =>
  let e:=e01+e02+e03+e12+e13+e23
  let d0:=e01+e02+e03
  let d1:=e01+e12+e13
  let d2:=e02+e12+e23
  let d3:=e03+e13+e23
  e*4+max d0 (max d1 (max d2 d3))
lemma yQ {g:Nat} (hsym:qd 8 g=true)
    {a b c d:Fin 8} (hnd:([a.val,b.val,c.val,d.val]:List Nat).Nodup) :
    jv (qa 8 g) {a,b,c,d}=xb g a.val b.val c.val d.val:=by
  simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at hnd
  have hab:a≠b:=fun h=>hnd.1.1 (congrArg Fin.val h)
  have hac:a≠c:=fun h=>hnd.1.2.1 (congrArg Fin.val h)
  have had:a≠d:=fun h=>hnd.1.2.2 (congrArg Fin.val h)
  have hbc:b≠c:=fun h=>hnd.2.1.1 (congrArg Fin.val h)
  have hbd:b≠d:=fun h=>hnd.2.1.2 (congrArg Fin.val h)
  have hcd:c≠d:=fun h=>hnd.2.2.1 (congrArg Fin.val h)
  have hG:=fun x y:Fin 8=>qi hsym x y
  have hsymA:∀ x y:Fin 8,qc g x.val y.val=qc g y.val x.val:=fun x y=>by
    have h1:=(qa 8 g).adj_comm x y
    rw[hG,hG] at h1;cases hx:qc g x.val y.val <;> cases hy:qc g y.val x.val <;> simp_all
  have hirr:∀ x:Fin 8,¬ (qa 8 g).Adj x x:=fun x=>(qa 8 g).loopless.irrefl x
  unfold jv xb
  simp only[qk]
  have hdeg:∀ u:Fin 8,(∑ v∈({a,b,c,d}:Finset (Fin 8)),if (qa 8 g).Adj u v then 1 else 0) =
      (if (qa 8 g).Adj u a then 1 else 0)+(if (qa 8 g).Adj u b then 1 else 0) +
      (if (qa 8 g).Adj u c then 1 else 0)+(if (qa 8 g).Adj u d then 1 else 0):=fun u=>by
    rw[sum_insert (by simp[hab,hac,had]),sum_insert (by simp[hbc,hbd]),sum_insert (by simp[hcd]),sum_singleton];ring
  simp_rw[hdeg]
  rw[sum_insert (by simp[hab,hac,had]),sum_insert (by simp[hbc,hbd]),sum_insert (by simp[hcd]),sum_singleton]
  rw[Finset.sup_insert,Finset.sup_insert,Finset.sup_insert,Finset.sup_singleton]
  simp only[hirr,↓reduceIte,hG,hsymA b a,hsymA c a,hsymA d a,hsymA c b,hsymA d b,hsymA d c]
  simp only[zero_add,add_zero]
  congr 1
  congr 1
  have h2:∀ x01 x02 x03 x12 x13 x23:Nat,
      ((x01+x02+x03)+((x01+x12+x13)+((x02+x12+x23)+(x03+x13+x23))))/2 =
        x01+x02+x03+x12+x13+x23:=by intro x01 x02 x03 x12 x13 x23;omega
  exact h2 _ _ _ _ _ _
def j7 (v:Nat→ Nat) (M fp:Nat):Int :=
  let v0:=v ((fp/ Nat.pow 2 0)%8)
  let v1:=v ((fp/ Nat.pow 2 3)%8)
  let v2:=v ((fp/ Nat.pow 2 6)%8)
  let v3:=v ((fp/ Nat.pow 2 9)%8)
  let v4:=v ((fp/ Nat.pow 2 12)%8)
  let v5:=v ((fp/ Nat.pow 2 15)%8)
  let v6:=v ((fp/ Nat.pow 2 18)%8)
  let v7:=v ((fp/ Nat.pow 2 21)%8)
  let v8:=v ((fp/ Nat.pow 2 24)%8)
  let v9:=v ((fp/ Nat.pow 2 27)%8)
  let v10:=v ((fp/ Nat.pow 2 30)%8)
  let v11:=v ((fp/ Nat.pow 2 33)%8)
  let v12:=v ((fp/ Nat.pow 2 36)%8)
  let v13:=v ((fp/ Nat.pow 2 39)%8)
  let v14:=v ((fp/ Nat.pow 2 42)%8)
  let v15:=v ((fp/ Nat.pow 2 45)%8)
  let v16:=v ((fp/ Nat.pow 2 48)%8)
  let v17:=v ((fp/ Nat.pow 2 51)%8)
  let v18:=v ((fp/ Nat.pow 2 54)%8)
  let v19:=v ((fp/ Nat.pow 2 57)%8)
  let v20:=v ((fp/ Nat.pow 2 60)%8)
  let v21:=v ((fp/ Nat.pow 2 63)%8)
  let v22:=v ((fp/ Nat.pow 2 66)%8)
  let v23:=v ((fp/ Nat.pow 2 69)%8)
  let v24:=v ((fp/ Nat.pow 2 72)%8)
  let v25:=v ((fp/ Nat.pow 2 75)%8)
  let v26:=v ((fp/ Nat.pow 2 78)%8)
  let v27:=v ((fp/ Nat.pow 2 81)%8)
  let v28:=v ((fp/ Nat.pow 2 84)%8)
  let v29:=v ((fp/ Nat.pow 2 87)%8)
  let v30:=v ((fp/ Nat.pow 2 90)%8)
  let v31:=v ((fp/ Nat.pow 2 93)%8)
  let v32:=v ((fp/ Nat.pow 2 96)%8)
  let v33:=v ((fp/ Nat.pow 2 99)%8)
  let v34:=v ((fp/ Nat.pow 2 102)%8)
  let v35:=v ((fp/ Nat.pow 2 105)%8)
  let v36:=v ((fp/ Nat.pow 2 108)%8)
  let v37:=v ((fp/ Nat.pow 2 111)%8)
  let v38:=v ((fp/ Nat.pow 2 114)%8)
  let v39:=v ((fp/ Nat.pow 2 117)%8)
  let v40:=v ((fp/ Nat.pow 2 120)%8)
  let v41:=v ((fp/ Nat.pow 2 123)%8)
  let v42:=v ((fp/ Nat.pow 2 126)%8)
  let v43:=v ((fp/ Nat.pow 2 129)%8)
  let v44:=v ((fp/ Nat.pow 2 132)%8)
  let v45:=v ((fp/ Nat.pow 2 135)%8)
  let v46:=v ((fp/ Nat.pow 2 138)%8)
  let v47:=v ((fp/ Nat.pow 2 141)%8)
  let v48:=v ((fp/ Nat.pow 2 144)%8)
  let v49:=v ((fp/ Nat.pow 2 147)%8)
  let v50:=v ((fp/ Nat.pow 2 150)%8)
  let v51:=v ((fp/ Nat.pow 2 153)%8)
  let v52:=v ((fp/ Nat.pow 2 156)%8)
  let v53:=v ((fp/ Nat.pow 2 159)%8)
  let v54:=v ((fp/ Nat.pow 2 162)%8)
  let v55:=v ((fp/ Nat.pow 2 165)%8)
  let v56:=v ((fp/ Nat.pow 2 168)%8)
  let v57:=v ((fp/ Nat.pow 2 171)%8)
  let v58:=v ((fp/ Nat.pow 2 174)%8)
  let v59:=v ((fp/ Nat.pow 2 177)%8)
  let v60:=v ((fp/ Nat.pow 2 180)%8)
  let v61:=v ((fp/ Nat.pow 2 183)%8)
  let v62:=v ((fp/ Nat.pow 2 186)%8)
  let v63:=v ((fp/ Nat.pow 2 189)%8)
  let v64:=v ((fp/ Nat.pow 2 192)%8)
  let v65:=v ((fp/ Nat.pow 2 195)%8)
  let v66:=v ((fp/ Nat.pow 2 198)%8)
  let v67:=v ((fp/ Nat.pow 2 201)%8)
  let v68:=v ((fp/ Nat.pow 2 204)%8)
  let v69:=v ((fp/ Nat.pow 2 207)%8)
  let q4:=v0*v0+v1*v1+v2*v2+v3*v3+v4*v4+v5*v5+v6*v6+v7*v7+v8*v8+v9*v9+v10*v10+v11*v11+v12*v12+v13*v13+v14*v14+v15*v15+v16*v16+v17*v17+v18*v18+v19*v19+v20*v20+v21*v21+v22*v22+v23*v23+v24*v24+v25*v25+v26*v26+v27*v27+v28*v28+v29*v29+v30*v30+v31*v31+v32*v32+v33*v33+v34*v34+v35*v35+v36*v36+v37*v37+v38*v38+v39*v39+v40*v40+v41*v41+v42*v42+v43*v43+v44*v44+v45*v45+v46*v46+v47*v47+v48*v48+v49*v49+v50*v50+v51*v51+v52*v52+v53*v53+v54*v54+v55*v55+v56*v56+v57*v57+v58*v58+v59*v59+v60*v60+v61*v61+v62*v62+v63*v63+v64*v64+v65*v65+v66*v66+v67*v67+v68*v68+v69*v69
  let t0:=v0+v1+v2+v3+v4
  let t1:=v0+v5+v6+v7+v8
  let t2:=v1+v5+v9+v10+v11
  let t3:=v2+v6+v9+v12+v13
  let t4:=v3+v7+v10+v12+v14
  let t5:=v4+v8+v11+v13+v14
  let t6:=v0+v15+v16+v17+v18
  let t7:=v1+v15+v19+v20+v21
  let t8:=v2+v16+v19+v22+v23
  let t9:=v3+v17+v20+v22+v24
  let yU:=v4+v18+v21+v23+v24
  let yV:=v5+v15+v25+v26+v27
  let yW:=v6+v16+v25+v28+v29
  let yX:=v7+v17+v26+v28+v30
  let yY:=v8+v18+v27+v29+v30
  let yZ:=v9+v19+v25+v31+v32
  let y0:=v10+v20+v26+v31+v33
  let y1:=v11+v21+v27+v32+v33
  let y2:=v12+v22+v28+v31+v34
  let y3:=v13+v23+v29+v32+v34
  let y4:=v14+v24+v30+v33+v34
  let y5:=v0+v35+v36+v37+v38
  let y6:=v1+v35+v39+v40+v41
  let y7:=v2+v36+v39+v42+v43
  let y8:=v3+v37+v40+v42+v44
  let y9:=v4+v38+v41+v43+v44
  let ka:=v5+v35+v45+v46+v47
  let kb:=v6+v36+v45+v48+v49
  let kc:=v7+v37+v46+v48+v50
  let kd:=v8+v38+v47+v49+v50
  let ke:=v9+v39+v45+v51+v52
  let kf:=v10+v40+v46+v51+v53
  let kg:=v11+v41+v47+v52+v53
  let kh:=v12+v42+v48+v51+v54
  let kj:=v13+v43+v49+v52+v54
  let kk:=v14+v44+v50+v53+v54
  let kl:=v15+v35+v55+v56+v57
  let km:=v16+v36+v55+v58+v59
  let kn:=v17+v37+v56+v58+v60
  let ko:=v18+v38+v57+v59+v60
  let kp:=v19+v39+v55+v61+v62
  let kq:=v20+v40+v56+v61+v63
  let kr:=v21+v41+v57+v62+v63
  let ks:=v22+v42+v58+v61+v64
  let kt:=v23+v43+v59+v62+v64
  let ku:=v24+v44+v60+v63+v64
  let kv:=v25+v45+v55+v65+v66
  let kw:=v26+v46+v56+v65+v67
  let kx:=v27+v47+v57+v66+v67
  let ky:=v28+v48+v58+v65+v68
  let kz:=v29+v49+v59+v66+v68
  let kA:=v30+v50+v60+v67+v68
  let t52:=v31+v51+v61+v65+v69
  let t53:=v32+v52+v62+v66+v69
  let t54:=v33+v53+v63+v67+v69
  let t55:=v34+v54+v64+v68+v69
  let q3:=t0*t0+t1*t1+t2*t2+t3*t3+t4*t4+t5*t5+t6*t6+t7*t7+t8*t8+t9*t9+yU*yU+yV*yV+yW*yW+yX*yX+yY*yY+yZ*yZ+y0*y0+y1*y1+y2*y2+y3*y3+y4*y4+y5*y5+y6*y6+y7*y7+y8*y8+y9*y9+ka*ka+kb*kb+kc*kc+kd*kd+ke*ke+kf*kf+kg*kg+kh*kh+kj*kj+kk*kk+kl*kl+km*km+kn*kn+ko*ko+kp*kp+kq*kq+kr*kr+ks*ks+kt*kt+ku*ku+kv*kv+kw*kw+kx*kx+ky*ky+kz*kz+kA*kA+t52*t52+t53*t53+t54*t54+t55*t55
  let r0:=t0+t1+t2+t3+t4+t5
  let r1:=t0+t6+t7+t8+t9+yU
  let r2:=t1+t6+yV+yW+yX+yY
  let r3:=t2+t7+yV+yZ+y0+y1
  let r4:=t3+t8+yW+yZ+y2+y3
  let r5:=t4+t9+yX+y0+y2+y4
  let r6:=t5+yU+yY+y1+y3+y4
  let r7:=t0+y5+y6+y7+y8+y9
  let r8:=t1+y5+ka+kb+kc+kd
  let r9:=t2+y6+ka+ke+kf+kg
  let r10:=t3+y7+kb+ke+kh+kj
  let r11:=t4+y8+kc+kf+kh+kk
  let r12:=t5+y9+kd+kg+kj+kk
  let r13:=t6+y5+kl+km+kn+ko
  let r14:=t7+y6+kl+kp+kq+kr
  let r15:=t8+y7+km+kp+ks+kt
  let r16:=t9+y8+kn+kq+ks+ku
  let r17:=yU+y9+ko+kr+kt+ku
  let r18:=yV+ka+kl+kv+kw+kx
  let r19:=yW+kb+km+kv+ky+kz
  let r20:=yX+kc+kn+kw+ky+kA
  let r21:=yY+kd+ko+kx+kz+kA
  let r22:=yZ+ke+kp+kv+t52+t53
  let r23:=y0+kf+kq+kw+t52+t54
  let r24:=y1+kg+kr+kx+t53+t54
  let r25:=y2+kh+ks+ky+t52+t55
  let r26:=y3+kj+kt+kz+t53+t55
  let r27:=y4+kk+ku+kA+t54+t55
  let q2:=r0*r0+r1*r1+r2*r2+r3*r3+r4*r4+r5*r5+r6*r6+r7*r7+r8*r8+r9*r9+r10*r10+r11*r11+r12*r12+r13*r13+r14*r14+r15*r15+r16*r16+r17*r17+r18*r18+r19*r19+r20*r20+r21*r21+r22*r22+r23*r23+r24*r24+r25*r25+r26*r26+r27*r27
  let w0:=r0+r1+r2+r3+r4+r5+r6
  let w1:=r0+r7+r8+r9+r10+r11+r12
  let w2:=r1+r7+r13+r14+r15+r16+r17
  let w3:=r2+r8+r13+r18+r19+r20+r21
  let w4:=r3+r9+r14+r18+r22+r23+r24
  let w5:=r4+r10+r15+r19+r22+r25+r26
  let w6:=r5+r11+r16+r20+r23+r25+r27
  let w7:=r6+r12+r17+r21+r24+r26+r27
  let q1:=w0*w0+w1*w1+w2*w2+w3*w3+w4*w4+w5*w5+w6*w6+w7*w7
  let s0:=w0+w1+w2+w3+w4+w5+w6+w7
  Int.ofNat (143640*(s0*s0)+18506880*q2+66977280*q4+12241152000*M*M)- Int.ofNat (2170560*q1+70326144*q3+14572800*M*s0)
def zE:List (Fin 8×Fin 8×Fin 8) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,1,7),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,2,7),(0,3,4),(0,3,5),(0,3,6),(0,3,7),(0,4,5),(0,4,6),(0,4,7),(0,5,6),(0,5,7),(0,6,7),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,2,7),(1,3,4),(1,3,5),(1,3,6),(1,3,7),(1,4,5),(1,4,6),(1,4,7),(1,5,6),(1,5,7),(1,6,7),(2,3,4),(2,3,5),(2,3,6),(2,3,7),(2,4,5),(2,4,6),(2,4,7),(2,5,6),(2,5,7),(2,6,7),(3,4,5),(3,4,6),(3,4,7),(3,5,6),(3,5,7),(3,6,7),(4,5,6),(4,5,7),(4,6,7),(5,6,7)]
def zo:List (Fin 70×Fin 70×Fin 70×Fin 70×Fin 70) :=
  [(0,1,2,3,4),(0,5,6,7,8),(1,5,9,10,11),(2,6,9,12,13),(3,7,10,12,14),(4,8,11,13,14),(0,15,16,17,18),(1,15,19,20,21),(2,16,19,22,23),(3,17,20,22,24),(4,18,21,23,24),(5,15,25,26,27),(6,16,25,28,29),(7,17,26,28,30),(8,18,27,29,30),(9,19,25,31,32),(10,20,26,31,33),(11,21,27,32,33),(12,22,28,31,34),(13,23,29,32,34),(14,24,30,33,34),(0,35,36,37,38),(1,35,39,40,41),(2,36,39,42,43),(3,37,40,42,44),(4,38,41,43,44),(5,35,45,46,47),(6,36,45,48,49),(7,37,46,48,50),(8,38,47,49,50),(9,39,45,51,52),(10,40,46,51,53),(11,41,47,52,53),(12,42,48,51,54),(13,43,49,52,54),(14,44,50,53,54),(15,35,55,56,57),(16,36,55,58,59),(17,37,56,58,60),(18,38,57,59,60),(19,39,55,61,62),(20,40,56,61,63),(21,41,57,62,63),(22,42,58,61,64),(23,43,59,62,64),(24,44,60,63,64),(25,45,55,65,66),(26,46,56,65,67),(27,47,57,66,67),(28,48,58,65,68),(29,49,59,66,68),(30,50,60,67,68),(31,51,61,65,69),(32,52,62,66,69),(33,53,63,67,69),(34,54,64,68,69)]
def zd:List (Fin 56×Fin 56×Fin 56×Fin 56×Fin 56×Fin 56) :=
  [(0,1,2,3,4,5),(0,6,7,8,9,10),(1,6,11,12,13,14),(2,7,11,15,16,17),(3,8,12,15,18,19),(4,9,13,16,18,20),(5,10,14,17,19,20),(0,21,22,23,24,25),(1,21,26,27,28,29),(2,22,26,30,31,32),(3,23,27,30,33,34),(4,24,28,31,33,35),(5,25,29,32,34,35),(6,21,36,37,38,39),(7,22,36,40,41,42),(8,23,37,40,43,44),(9,24,38,41,43,45),(10,25,39,42,44,45),(11,26,36,46,47,48),(12,27,37,46,49,50),(13,28,38,47,49,51),(14,29,39,48,50,51),(15,30,40,46,52,53),(16,31,41,47,52,54),(17,32,42,48,53,54),(18,33,43,49,52,55),(19,34,44,50,53,55),(20,35,45,51,54,55)]
def qW:List (Fin 28×Fin 28×Fin 28×Fin 28×Fin 28×Fin 28×Fin 28) :=
  [(0,1,2,3,4,5,6),(0,7,8,9,10,11,12),(1,7,13,14,15,16,17),(2,8,13,18,19,20,21),(3,9,14,18,22,23,24),(4,10,15,19,22,25,26),(5,11,16,20,23,25,27),(6,12,17,21,24,26,27)]
def x0 :
    (zE.map fun t=>({t.1,t.2.1,t.2.2}:Finset (Fin 8))).Nodup ∧
    (zE.map fun t=>({t.1,t.2.1,t.2.2}:Finset (Fin 8))).toFinset=(univ:Finset (Fin 8)).powersetCard 3:=by
  decide +kernel
def x1 :
    ((List.finRange 56).all fun i =>
      let T:Finset (Fin 8):=let p:=zE[i.val]!;{p.1,p.2.1,p.2.2}
      let s:=zo[i.val]!
      let L:List (Fin 70):=[s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2]
      decide L.Nodup&&(List.finRange 70).all fun j =>
        let q:=qh[j.val]!
        decide (T⊆({q.1,q.2.1,q.2.2.1,q.2.2.2.1}:Finset (Fin 8)))==L.elem j)=true ∧
    ((List.finRange 28).all fun i =>
      let P:Finset (Fin 8):=let p:=qI[i.val]!;{p.1,p.2.1}
      let s:=zd[i.val]!
      let L:List (Fin 56):=[s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2]
      decide L.Nodup&&(List.finRange 56).all fun j =>
        let q:=zE[j.val]!
        decide (P⊆({q.1,q.2.1,q.2.2}:Finset (Fin 8)))==L.elem j)=true ∧
    ((List.finRange 8).all fun i =>
      let s:=qW[i.val]!
      let L:List (Fin 28):=[s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2]
      decide L.Nodup&&(List.finRange 28).all fun j =>
        let q:=qI[j.val]!
        decide (({i}:Finset (Fin 8))⊆ {q.1,q.2.1})==L.elem j)=true:=by
  decide +kernel
lemma yq (t:Nat) (ht:t≤4) :
    ql 4 t=82736640-78140160*(Nat.choose t 1:Int)+74027520*(Nat.choose t 2:Int)
      - 70326144*(Nat.choose t 3:Int)+66977280*(Nat.choose t 4:Int):=by
  interval_cases t <;> decide
lemma zs (k:Nat) (f:Finset (Fin 8)→ Int) :
    (∑ A∈(univ:Finset (Fin 8)).powersetCard 4,∑ B∈(univ:Finset (Fin 8)).powersetCard 4,
      (Nat.choose (A∩B).card k:Int)*(f A*f B)) =
    ∑ U∈(univ:Finset (Fin 8)).powersetCard k,
      (∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then f A else 0)^2:=by
  have hch:∀ A B:Finset (Fin 8),(Nat.choose (A∩B).card k:Int) =
      ∑ U∈(univ:Finset (Fin 8)).powersetCard k,if U⊆ A∧U⊆ B then (1:Int) else 0:=by
    intro A B;rw[Finset.sum_boole,←Finset.card_powersetCard]
    apply congrArg (Nat.cast (R:=Int));congr 1;ext U
    simp only[mem_filter,mem_powersetCard,subset_univ,true_and,subset_inter_iff]
    tauto
  simp_rw[hch,Finset.sum_mul]
  conv_lhs=>arg 2;ext A;rw[Finset.sum_comm]
  rw[Finset.sum_comm]
  refine sum_congr rfl fun U _=>?_
  rw[sq,Finset.sum_mul_sum]
  refine sum_congr rfl fun A _=>sum_congr rfl fun B _=>?_
  by_cases hA:U⊆ A <;> by_cases hB:U⊆ B <;> simp[hA,hB]
lemma vd (k:Nat) (V:Finset (Fin 8)) (hV:V.card=k) (_hk:k<4)
    (f:Finset (Fin 8)→ Int) :
    (∑ U∈(univ:Finset (Fin 8)).powersetCard (k+1),if V⊆ U then
      ∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then f A else 0 else 0) =
    ((4- k:Nat):Int)*∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if V⊆ A then f A else 0:=by
  have h1:∀ U:Finset (Fin 8),(if V⊆ U then ∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then f A else 0 else 0) =
      ∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if V⊆ U∧U⊆ A then f A else 0:=fun U=>by
    split_ifs <;> simp[*]
  simp_rw[h1];rw[Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun A hA=>?_
  have hAc:A.card=4:=(mem_powersetCard.1 hA).2
  by_cases hVA:V⊆ A
  · simp only[hVA,↓reduceIte]
    have hcnt:((univ:Finset (Fin 8)).powersetCard (k+1)).filter (fun U=>V⊆ U∧U⊆ A) =
        (A \ V).image (fun x=>insert x V):=by
      ext U;simp only[mem_filter,mem_powersetCard,subset_univ,true_and,mem_image,mem_sdiff]
      constructor
      · rintro ⟨hUc,hVU,hUA⟩
        have hne:(U \ V).Nonempty:=by
          rw[← Finset.card_pos,Finset.card_sdiff_of_subset hVU];omega
        obtain ⟨x,hx⟩:=hne;rw[mem_sdiff] at hx
        refine ⟨x,⟨hUA hx.1,hx.2⟩,?_⟩
        refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hx.1 hVU) ?_
        rw[Finset.card_insert_of_notMem hx.2,hV,hUc]
      · rintro ⟨x,⟨hxA,hxV⟩,rfl⟩
        exact ⟨by rw[Finset.card_insert_of_notMem hxV,hV],Finset.subset_insert _ _,Finset.insert_subset hxA hVA⟩
    rw[← Finset.sum_filter,hcnt,Finset.sum_const,nsmul_eq_mul,Finset.card_image_of_injOn]
    · rw[Finset.card_sdiff_of_subset hVA,hAc,hV]
    · intro x hx y hy heq
      dsimp only at heq
      have hx':=(mem_sdiff.1 hx).2
      have hxm:x∈ insert y V:=by rw[← heq];exact mem_insert_self x V
      rcases mem_insert.1 hxm with rfl | hxv
      · rfl
      · exact absurd hxv hx'
  · simp only[hVA,↓reduceIte]
    refine sum_eq_zero fun U _=>?_
    have hno:¬ (V⊆ U∧U⊆ A):=fun ⟨h1,h2⟩=>hVA (h1.trans h2)
    simp[hno]
lemma j1 (k:Nat) (U:Finset (Fin 8)) (hU:U.card=k) (hk:k≤4) :
    (∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then (1:Int) else 0)=(Nat.choose (8- k) (4- k):Int):=by
  rw[Finset.sum_boole]
  have hbij:((univ:Finset (Fin 8)).powersetCard 4).filter (fun A=>U⊆ A) =
      (Uᶜ.powersetCard (4- k)).image (fun B=>U∪B):=by
    ext A;simp only[mem_filter,mem_powersetCard,subset_univ,true_and,mem_image,subset_compl_iff_disjoint_left]
    constructor
    · rintro ⟨hAc,hUA⟩
      refine ⟨A \ U,⟨Finset.disjoint_sdiff,by rw[Finset.card_sdiff_of_subset hUA,hAc,hU]⟩,Finset.union_sdiff_of_subset hUA⟩
    · rintro ⟨B,⟨hd,hBc⟩,rfl⟩
      exact ⟨by rw[Finset.card_union_of_disjoint hd,hU,hBc];omega,Finset.subset_union_left⟩
  rw[hbij,Finset.card_image_of_injOn,Finset.card_powersetCard,Finset.card_compl,Fintype.card_fin,hU]
  intro B1 hB1 B2 hB2 heq
  have hd1:Disjoint U B1:=Finset.subset_compl_iff_disjoint_left.1 (mem_powersetCard.1 hB1).1
  have hd2:Disjoint U B2:=Finset.subset_compl_iff_disjoint_left.1 (mem_powersetCard.1 hB2).1
  have:=congrArg (fun S=>S \ U) heq
  simpa only[Finset.union_sdiff_cancel_left hd1,Finset.union_sdiff_cancel_left hd2] using this
lemma wl (k:Nat) (f:Finset (Fin 8)→ Int) :
    (∑ U∈(univ:Finset (Fin 8)).powersetCard k,
      ∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then f A else 0) =
    (Nat.choose 4 k:Int)*∑ A∈(univ:Finset (Fin 8)).powersetCard 4,f A:=by
  rw[Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun A hA=>?_
  have hAc:A.card=4:=(mem_powersetCard.1 hA).2
  have h1:(∑ U∈(univ:Finset (Fin 8)).powersetCard k,if U⊆ A then f A else 0) =
      (((univ:Finset (Fin 8)).powersetCard k).filter (fun U=>U⊆ A)).card • f A:=by
    rw[← Finset.sum_filter,Finset.sum_const]
  rw[h1,nsmul_eq_mul];congr 1
  have hf:((univ:Finset (Fin 8)).powersetCard k).filter (fun U=>U⊆ A)=A.powersetCard k:=by
    ext U;simp[mem_powersetCard,and_comm]
  rw[hf,Finset.card_powersetCard,hAc]
def vG (v:Nat→ Nat) (fp:Nat) (A:Finset (Fin 8)):Nat :=
  match (List.finRange 70).find? (fun i=>let q:=qh[i.val]!;({q.1,q.2.1,q.2.2.1,q.2.2.2.1}:Finset (Fin 8))==A) with
  | some i=>v ((fp/ Nat.pow 2 (3*i.val))%8)
  | none=>0
lemma yr (v:Nat→ Nat) (M fp:Nat) :
    (∑ A∈(univ:Finset (Fin 8)).powersetCard 4,∑ B∈(univ:Finset (Fin 8)).powersetCard 4,
      ql 4 (A∩B).card*(((vG v fp A:Int)-(M:Int))*((vG v fp B:Int)-(M:Int)))) =
    j7 v M fp:=by
  set f4:=vG v fp
  set vf:Fin 70→ Nat:=fun i=>v ((fp/ Nat.pow 2 (3*i.val))%8)
  have hsub4:=vx
  have hsub3:=x0
  have hsub2:=xt
  have hlen4:qh.length=70:=by decide
  have hlen3:zE.length=56:=by decide
  have hlen2:qI.length=28:=by decide
  let set4:Fin 70→ Finset (Fin 8):=fun i=>let q:=qh[i.val]!;{q.1,q.2.1,q.2.2.1,q.2.2.2.1}
  let set3:Fin 56→ Finset (Fin 8):=fun i=>let q:=zE[i.val]!;{q.1,q.2.1,q.2.2}
  let set2:Fin 28→ Finset (Fin 8):=fun i=>let q:=qI[i.val]!;{q.1,q.2.1}
  have hset4_inj:Function.Injective set4:=by
    have hnd:((List.finRange 70).map set4).Nodup:=by
      have:(List.finRange 70).map set4=qh.map (fun q=>({q.1,q.2.1,q.2.2.1,q.2.2.2.1}:Finset (Fin 8))):=by
        refine List.ext_getElem (by simp[hlen4]) fun i h1 h2=>?_
        have hi:i<70:=by simp at h1;exact h1
        simp only[List.getElem_map,List.getElem_finRange]
        dsimp only[set4];simp only[Fin.val_cast];rw[getElem!_pos qh i (by omega)]
      rw[this];exact hsub4.1
    intro i j hij
    exact (List.nodup_map_iff_inj_on (List.nodup_finRange 70)).1 hnd i (List.mem_finRange i) j (List.mem_finRange j) hij
  have hf4_eq:∀ i:Fin 70,f4 (set4 i)=vf i:=by
    intro i;dsimp only[f4,vG]
    have hfind:(List.finRange 70).find? (fun j=>set4 j==set4 i)=some i:=by
      cases hf:(List.finRange 70).find? (fun j=>set4 j==set4 i) with
      | none =>
        have:=List.find?_eq_none.1 hf i (List.mem_finRange i)
        simp at this
      | some j =>
        have hs:=List.find?_some hf
        exact congrArg some (hset4_inj (beq_iff_eq.1 hs))
    change (match (List.finRange 70).find? (fun j=>set4 j==set4 i) with | some j=>vf j | none=>0)=vf i
    rw[hfind]
  have hsum4:∀ g:Finset (Fin 8)→ Int,(∑ A∈(univ:Finset (Fin 8)).powersetCard 4,g A)=∑ i:Fin 70,g (set4 i):=fun g=>by
    rw[qs qh (fun q=>({q.1,q.2.1,q.2.2.1,q.2.2.2.1}:Finset (Fin 8))) _ g hsub4.1 hsub4.2.1,Fin.sum_univ_def]
    apply congrArg List.sum;refine List.ext_getElem (by simp[hlen4]) fun i h1 h2=>?_
    have hi:i<70:=by simp[hlen4] at h1;exact h1
    simp only[List.getElem_map,List.getElem_finRange]
    dsimp only[set4];simp only[Fin.val_cast];rw[getElem!_pos qh i (by omega)]
  have hsum3:∀ g:Finset (Fin 8)→ Int,(∑ T∈(univ:Finset (Fin 8)).powersetCard 3,g T)=∑ i:Fin 56,g (set3 i):=fun g=>by
    rw[qs zE (fun q=>({q.1,q.2.1,q.2.2}:Finset (Fin 8))) _ g hsub3.1 hsub3.2,Fin.sum_univ_def]
    apply congrArg List.sum;refine List.ext_getElem (by simp[hlen3]) fun i h1 h2=>?_
    have hi:i<56:=by simp[hlen3] at h1;exact h1
    simp only[List.getElem_map,List.getElem_finRange]
    dsimp only[set3];simp only[Fin.val_cast];rw[getElem!_pos zE i (by omega)]
  have hsum2:∀ g:Finset (Fin 8)→ Int,(∑ P∈(univ:Finset (Fin 8)).powersetCard 2,g P)=∑ i:Fin 28,g (set2 i):=fun g=>by
    rw[qs qI (fun q=>({q.1,q.2.1}:Finset (Fin 8))) _ g hsub2.1 hsub2.2.1,Fin.sum_univ_def]
    apply congrArg List.sum;refine List.ext_getElem (by simp[hlen2]) fun i h1 h2=>?_
    have hi:i<28:=by simp[hlen2] at h1;exact h1
    simp only[List.getElem_map,List.getElem_finRange]
    dsimp only[set2];simp only[Fin.val_cast];rw[getElem!_pos qI i (by omega)]
  have hsum1:∀ g:Finset (Fin 8)→ Int,(∑ W∈(univ:Finset (Fin 8)).powersetCard 1,g W)=∑ i:Fin 8,g {i}:=fun g=>by
    have hbij:(univ:Finset (Fin 8)).powersetCard 1=univ.image (fun i:Fin 8=>({i}:Finset (Fin 8))):=by
      ext S;simp only[mem_powersetCard,subset_univ,true_and,Finset.card_eq_one,mem_image,mem_univ]
      exact ⟨fun ⟨x,hx⟩=>⟨x,hx.symm⟩,fun ⟨x,hx⟩=>⟨x,hx.symm⟩⟩
    rw[hbij,Finset.sum_image (fun a _ b _ h=>Finset.singleton_injective h)]
  have hbinom:(∑ A∈(univ:Finset (Fin 8)).powersetCard 4,∑ B∈(univ:Finset (Fin 8)).powersetCard 4,
      ql 4 (A∩B).card*(((f4 A:Int)-(M:Int))*((f4 B:Int)-(M:Int)))) =
    82736640*(∑ U∈(univ:Finset (Fin 8)).powersetCard 0,(∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then ((f4 A:Int)- M) else 0)^2) -
    78140160*(∑ U∈(univ:Finset (Fin 8)).powersetCard 1,(∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then ((f4 A:Int)- M) else 0)^2) +
    74027520*(∑ U∈(univ:Finset (Fin 8)).powersetCard 2,(∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then ((f4 A:Int)- M) else 0)^2) -
    70326144*(∑ U∈(univ:Finset (Fin 8)).powersetCard 3,(∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then ((f4 A:Int)- M) else 0)^2) +
    66977280*(∑ U∈(univ:Finset (Fin 8)).powersetCard 4,(∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then ((f4 A:Int)- M) else 0)^2):=by
    rw[← zs 0,←zs 1,←zs 2,
        ← zs 3,←zs 4]
    simp only[Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    refine sum_congr rfl fun A hA=>sum_congr rfl fun B hB=>?_
    have hle:(A∩B).card≤4:=le_trans (card_le_card inter_subset_left) (le_of_eq (mem_powersetCard.1 hA).2)
    rw[yq _ hle];simp only[Nat.choose_zero_right,Nat.cast_one];ring
  rw[hbinom]
  let Sk (k:Nat) (U:Finset (Fin 8)):Int:=∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then (f4 A:Int) else 0
  have hshift_k:∀ k≤4,
      (∑ U∈(univ:Finset (Fin 8)).powersetCard k,
        (∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then ((f4 A:Int)- M) else 0)^2) =
      (∑ U∈(univ:Finset (Fin 8)).powersetCard k,(Sk k U)^2) -
      2*(Nat.choose (8- k) (4- k):Int)*(Nat.choose 4 k:Int)*(M:Int)*(∑ A∈(univ:Finset (Fin 8)).powersetCard 4,(f4 A:Int)) +
      (Nat.choose 8 k:Int)*(Nat.choose (8- k) (4- k):Int)^2*(M:Int)^2:=by
    intro k hk
    have hinner:∀ U∈(univ:Finset (Fin 8)).powersetCard k,
        (∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then ((f4 A:Int)- M) else 0) =
        Sk k U-(Nat.choose (8- k) (4- k):Int)*M:=by
      intro U hU
      have hite:∀ A:Finset (Fin 8),(if U⊆ A then ((f4 A:Int)- M) else 0) =
          (if U⊆ A then (f4 A:Int) else 0)-(if U⊆ A then (1:Int) else 0)*M:=fun A=>by split_ifs <;> ring
      simp_rw[hite,Finset.sum_sub_distrib,←Finset.sum_mul,j1 k U (mem_powersetCard.1 hU).2 hk];rfl
    have hsq:(∑ U∈(univ:Finset (Fin 8)).powersetCard k,
        (∑ A∈(univ:Finset (Fin 8)).powersetCard 4,if U⊆ A then ((f4 A:Int)- M) else 0)^2) =
      ∑ U∈(univ:Finset (Fin 8)).powersetCard k,
        ((Sk k U)^2-2*(Nat.choose (8- k) (4- k):Int)*M*Sk k U+(Nat.choose (8- k) (4- k):Int)^2*M^2) :=
      sum_congr rfl fun U hU=>by rw[hinner U hU];ring
    rw[hsq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,wl k (fun A=>(f4 A:Int)),
        Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw[hshift_k 0 (by decide),hshift_k 1 (by decide),hshift_k 2 (by decide),hshift_k 3 (by decide),hshift_k 4 (by decide)]
  let tf:Fin 56→ Nat:=fun i=>let s:=zo[i.val]!;vf s.1+vf s.2.1+vf s.2.2.1+vf s.2.2.2.1+vf s.2.2.2.2
  let rf:Fin 28→ Nat:=fun i=>let s:=zd[i.val]!;tf s.1+tf s.2.1+tf s.2.2.1+tf s.2.2.2.1+tf s.2.2.2.2.1+tf s.2.2.2.2.2
  let wf:Fin 8→ Nat:=fun i=>let s:=qW[i.val]!;rf s.1+rf s.2.1+rf s.2.2.1+rf s.2.2.2.1+rf s.2.2.2.2.1+rf s.2.2.2.2.2.1+rf s.2.2.2.2.2.2
  obtain ⟨hinc3,hinc2,hinc1⟩:=x1
  simp only[List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true,beq_iff_eq] at hinc3 hinc2 hinc1
  have hSk4:∀ i:Fin 70,Sk 4 (set4 i)=(vf i:Int):=fun i=>by
    dsimp only[Sk];rw[hsum4,Finset.sum_eq_single i]
    · simp[hf4_eq i]
    · intro j _ hne
      have hnsub:¬ set4 i⊆ set4 j:=fun h=>by
        have hci:(set4 i).card=4:=(mem_powersetCard.1 (hsub4.2.1 ▸ List.mem_toFinset.2 (
          List.mem_map.2 ⟨qh[i.val]!,by rw[getElem!_pos qh i.val (by omega)];exact List.getElem_mem (by omega),rfl⟩))).2
        have hcj:(set4 j).card=4:=(mem_powersetCard.1 (hsub4.2.1 ▸ List.mem_toFinset.2 (
          List.mem_map.2 ⟨qh[j.val]!,by rw[getElem!_pos qh j.val (by omega)];exact List.getElem_mem (by omega),rfl⟩))).2
        exact hne (hset4_inj (Finset.eq_of_subset_of_card_le h (by omega))).symm
      simp[hnsub]
    · intro h;exact absurd (mem_univ i) h
  have hSk3:∀ i:Fin 56,Sk 3 (set3 i)=(tf i:Int):=fun i=>by
    dsimp only[Sk];rw[hsum4]
    obtain ⟨hnd,hmem⟩:=hinc3 i
    have hnd':([zo[i.val]!.1,zo[i.val]!.2.1,zo[i.val]!.2.2.1,
        zo[i.val]!.2.2.2.1,zo[i.val]!.2.2.2.2]:List (Fin 70)).Nodup:=of_decide_eq_true hnd
    have hfil:(∑ j:Fin 70,if set3 i⊆ set4 j then (f4 (set4 j):Int) else 0) =
        ∑ j∈([zo[i.val]!.1,zo[i.val]!.2.1,zo[i.val]!.2.2.1,
          zo[i.val]!.2.2.2.1,zo[i.val]!.2.2.2.2]:List (Fin 70)).toFinset,(vf j:Int):=by
      rw[← Finset.sum_filter];refine sum_congr ?_ fun j _=>by rw[hf4_eq j]
      ext j;simp only[mem_filter,mem_univ,true_and,List.mem_toFinset]
      have hm:=hmem j;rw[List.elem_eq_mem] at hm
      exact ⟨fun h=>of_decide_eq_true (hm.symm.trans (decide_eq_true h)),fun h=>of_decide_eq_true (hm.trans (decide_eq_true h))⟩
    rw[hfil,List.sum_toFinset _ hnd']
    dsimp only[tf];simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_add];ring
  have hSk2:∀ i:Fin 28,2*Sk 2 (set2 i)=(rf i:Int):=fun i=>by
    have hPcard:(set2 i).card=2:=(mem_powersetCard.1 (hsub2.2.1 ▸ List.mem_toFinset.2 (
      List.mem_map.2 ⟨qI[i.val]!,by rw[getElem!_pos qI i.val (by omega)];exact List.getElem_mem (by omega),rfl⟩))).2
    have hsup:=vd 2 (set2 i) hPcard (by decide) (fun A=>(f4 A:Int))
    rw[show ((4-2:Nat):Int)=2 by decide] at hsup
    rw[← hsup,hsum3]
    obtain ⟨hnd,hmem⟩:=hinc2 i
    have hnd':([zd[i.val]!.1,zd[i.val]!.2.1,zd[i.val]!.2.2.1,
        zd[i.val]!.2.2.2.1,zd[i.val]!.2.2.2.2.1,zd[i.val]!.2.2.2.2.2]:List (Fin 56)).Nodup:=of_decide_eq_true hnd
    have hfil:(∑ j:Fin 56,if set2 i⊆ set3 j then Sk 3 (set3 j) else 0) =
        ∑ j∈([zd[i.val]!.1,zd[i.val]!.2.1,zd[i.val]!.2.2.1,
          zd[i.val]!.2.2.2.1,zd[i.val]!.2.2.2.2.1,zd[i.val]!.2.2.2.2.2]:List (Fin 56)).toFinset,(tf j:Int):=by
      rw[← Finset.sum_filter];refine sum_congr ?_ fun j _=>hSk3 j
      ext j;simp only[mem_filter,mem_univ,true_and,List.mem_toFinset]
      have hm:=hmem j;rw[List.elem_eq_mem] at hm
      exact ⟨fun h=>of_decide_eq_true (hm.symm.trans (decide_eq_true h)),fun h=>of_decide_eq_true (hm.trans (decide_eq_true h))⟩
    rw[hfil,List.sum_toFinset _ hnd']
    dsimp only[rf];simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_add];ring
  have hSk1:∀ i:Fin 8,6*Sk 1 {i}=(wf i:Int):=fun i=>by
    have hsup:=vd 1 {i} (Finset.card_singleton i) (by decide) (fun A=>(f4 A:Int))
    rw[show ((4-1:Nat):Int)=3 by decide] at hsup
    have h6:6*Sk 1 {i}=∑ P∈(univ:Finset (Fin 8)).powersetCard 2,if {i}⊆ P then 2*Sk 2 P else 0:=by
      rw[show (6:Int)*Sk 1 {i}=2*(3*Sk 1 {i}) by ring,←hsup,Finset.mul_sum]
      refine sum_congr rfl fun P _=>by split_ifs <;> ring
    rw[h6,hsum2]
    obtain ⟨hnd,hmem⟩:=hinc1 i
    have hnd':([qW[i.val]!.1,qW[i.val]!.2.1,qW[i.val]!.2.2.1,
        qW[i.val]!.2.2.2.1,qW[i.val]!.2.2.2.2.1,qW[i.val]!.2.2.2.2.2.1,
        qW[i.val]!.2.2.2.2.2.2]:List (Fin 28)).Nodup:=of_decide_eq_true hnd
    have hfil:(∑ j:Fin 28,if {i}⊆ set2 j then 2*Sk 2 (set2 j) else 0) =
        ∑ j∈([qW[i.val]!.1,qW[i.val]!.2.1,qW[i.val]!.2.2.1,
          qW[i.val]!.2.2.2.1,qW[i.val]!.2.2.2.2.1,qW[i.val]!.2.2.2.2.2.1,
          qW[i.val]!.2.2.2.2.2.2]:List (Fin 28)).toFinset,(rf j:Int):=by
      rw[← Finset.sum_filter];refine sum_congr ?_ fun j _=>hSk2 j
      ext j;simp only[mem_filter,mem_univ,true_and,List.mem_toFinset]
      have hm:=hmem j;rw[List.elem_eq_mem] at hm
      exact ⟨fun h=>of_decide_eq_true (hm.symm.trans (decide_eq_true h)),fun h=>of_decide_eq_true (hm.trans (decide_eq_true h))⟩
    rw[hfil,List.sum_toFinset _ hnd']
    dsimp only[wf];simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_add];ring
  have hSk0:24*(∑ A∈(univ:Finset (Fin 8)).powersetCard 4,(f4 A:Int))=∑ i:Fin 8,(wf i:Int):=by
    have hsup:=vd 0 ∅ Finset.card_empty (by decide) (fun A=>(f4 A:Int))
    rw[show ((4-0:Nat):Int)=4 by decide] at hsup
    simp only[Finset.empty_subset,↓reduceIte] at hsup
    rw[show (24:Int)*_=6*(4*_) by ring,←hsup,Finset.mul_sum,hsum1]
    exact sum_congr rfl fun i _=>hSk1 i
  have hQ0:(∑ U∈(univ:Finset (Fin 8)).powersetCard 0,(Sk 0 U)^2) =
      (∑ A∈(univ:Finset (Fin 8)).powersetCard 4,(f4 A:Int))^2:=by
    have hp0:(univ:Finset (Fin 8)).powersetCard 0={∅}:=by ext S;simp
    rw[hp0,sum_singleton];simp[Sk]
  have hQ4:(∑ U∈(univ:Finset (Fin 8)).powersetCard 4,(Sk 4 U)^2)=∑ i:Fin 70,((vf i:Int)*(vf i:Int)):=by
    rw[hsum4];exact sum_congr rfl fun i _=>by rw[hSk4 i,sq]
  have hQ3:(∑ U∈(univ:Finset (Fin 8)).powersetCard 3,(Sk 3 U)^2)=∑ i:Fin 56,((tf i:Int)*(tf i:Int)):=by
    rw[hsum3];exact sum_congr rfl fun i _=>by rw[hSk3 i,sq]
  have hQ2:4*(∑ U∈(univ:Finset (Fin 8)).powersetCard 2,(Sk 2 U)^2)=∑ i:Fin 28,((rf i:Int)*(rf i:Int)):=by
    rw[Finset.mul_sum,hsum2];exact sum_congr rfl fun i _=>by rw[← hSk2 i];ring
  have hQ1:36*(∑ U∈(univ:Finset (Fin 8)).powersetCard 1,(Sk 1 U)^2)=∑ i:Fin 8,((wf i:Int)*(wf i:Int)):=by
    rw[Finset.mul_sum,hsum1];exact sum_congr rfl fun i _=>by rw[← hSk1 i];ring
  rw[hQ0]
  have hpoly:∀ (S0 Q1 Q2 Q3 Q4:Int),
      82736640*(S0^2-2*70*1*(M:Int)*S0+1*70^2*(M:Int)^2) -
      78140160*(Q1-2*35*4*(M:Int)*S0+8*35^2*(M:Int)^2) +
      74027520*(Q2-2*15*6*(M:Int)*S0+28*15^2*(M:Int)^2) -
      70326144*(Q3-2*5*4*(M:Int)*S0+56*5^2*(M:Int)^2) +
      66977280*(Q4-2*1*1*(M:Int)*S0+70*1^2*(M:Int)^2) =
      143640*((24*S0)*(24*S0))+18506880*(4*Q2)+66977280*Q4+12241152000*(M:Int)*M -
      (2170560*(36*Q1)+70326144*Q3+14572800*(M:Int)*(24*S0)):=by intros;ring
  have hc:(Nat.choose 8 0=1)∧(Nat.choose 8 1=8)∧(Nat.choose 8 2=28)∧(Nat.choose 8 3=56)∧(Nat.choose 8 4=70) ∧
            (Nat.choose 7 3=35)∧(Nat.choose 6 2=15)∧(Nat.choose 5 1=5)∧(Nat.choose 4 0=1) ∧
            (Nat.choose 4 1=4)∧(Nat.choose 4 2=6)∧(Nat.choose 4 3=4)∧(Nat.choose 4 4=1):=by decide
  simp only[Nat.sub_zero,Nat.sub_self,show 8-1=7 by decide,show 8-2=6 by decide,show 8-3=5 by decide,
    show 8-4=4 by decide,show 4-1=3 by decide,show 4-2=2 by decide,show 4-3=1 by decide,
    hc,Nat.cast_ofNat,Nat.cast_one]
  rw[hpoly,hSk0,hQ1,hQ2,hQ3,hQ4]
  have hnat_eq:∀ a b c d e:Nat,
      143640*((a:Int)*a)+18506880*(b:Int)+66977280*(c:Int)+12241152000*(M:Int)*M -
      (2170560*(d:Int)+70326144*(e:Int)+14572800*(M:Int)*a) =
      Int.ofNat (143640*(a*a)+18506880*b+66977280*c+12241152000*M*M) -
      Int.ofNat (2170560*d+70326144*e+14572800*M*a):=fun a b c d e=>by
    simp only[Int.ofNat_eq_natCast];push_cast;ring
  have hcast_sum:∀ {n:Nat} (f:Fin n→ Nat),(∑ i:Fin n,(f i:Int))=((∑ i:Fin n,f i:Nat):Int):=fun f=>by push_cast;rfl
  have hcast_sq:∀ {n:Nat} (f:Fin n→ Nat),(∑ i:Fin n,((f i:Int)*(f i:Int)))=((∑ i:Fin n,f i*f i:Nat):Int):=fun f=>by push_cast;rfl
  rw[hcast_sum wf,hcast_sq rf,hcast_sq vf,hcast_sq wf,hcast_sq tf,hnat_eq]
  unfold j7
  have hfin_fold:∀ {n:Nat} (g:Fin n→ Nat),(∑ i:Fin n,g i)=((List.finRange n).map g).foldl (·+·) 0:=fun g=>by
    rw[Fin.sum_univ_def,jm]
  have hfr70:List.finRange 70=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69]:=by decide
  have hfr56:List.finRange 56=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55]:=by decide
  have hfr28:List.finRange 28=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]:=by decide
  have hfr8:List.finRange 8=[0,1,2,3,4,5,6,7]:=by decide
  have hq4_eq:(∑ i:Fin 70,vf i*vf i)=vf 0*vf 0+vf 1*vf 1+vf 2*vf 2+vf 3*vf 3+vf 4*vf 4+vf 5*vf 5+vf 6*vf 6+vf 7*vf 7+vf 8*vf 8+vf 9*vf 9+vf 10*vf 10+vf 11*vf 11+vf 12*vf 12+vf 13*vf 13+vf 14*vf 14+vf 15*vf 15+vf 16*vf 16+vf 17*vf 17+vf 18*vf 18+vf 19*vf 19+vf 20*vf 20+vf 21*vf 21+vf 22*vf 22+vf 23*vf 23+vf 24*vf 24+vf 25*vf 25+vf 26*vf 26+vf 27*vf 27+vf 28*vf 28+vf 29*vf 29+vf 30*vf 30+vf 31*vf 31+vf 32*vf 32+vf 33*vf 33+vf 34*vf 34+vf 35*vf 35+vf 36*vf 36+vf 37*vf 37+vf 38*vf 38+vf 39*vf 39+vf 40*vf 40+vf 41*vf 41+vf 42*vf 42+vf 43*vf 43+vf 44*vf 44+vf 45*vf 45+vf 46*vf 46+vf 47*vf 47+vf 48*vf 48+vf 49*vf 49+vf 50*vf 50+vf 51*vf 51+vf 52*vf 52+vf 53*vf 53+vf 54*vf 54+vf 55*vf 55+vf 56*vf 56+vf 57*vf 57+vf 58*vf 58+vf 59*vf 59+vf 60*vf 60+vf 61*vf 61+vf 62*vf 62+vf 63*vf 63+vf 64*vf 64+vf 65*vf 65+vf 66*vf 66+vf 67*vf 67+vf 68*vf 68+vf 69*vf 69:=by
    rw[hfin_fold,hfr70];simp only[List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Nat.zero_add]
  have hq3_eq:(∑ i:Fin 56,tf i*tf i)=tf 0*tf 0+tf 1*tf 1+tf 2*tf 2+tf 3*tf 3+tf 4*tf 4+tf 5*tf 5+tf 6*tf 6+tf 7*tf 7+tf 8*tf 8+tf 9*tf 9+tf 10*tf 10+tf 11*tf 11+tf 12*tf 12+tf 13*tf 13+tf 14*tf 14+tf 15*tf 15+tf 16*tf 16+tf 17*tf 17+tf 18*tf 18+tf 19*tf 19+tf 20*tf 20+tf 21*tf 21+tf 22*tf 22+tf 23*tf 23+tf 24*tf 24+tf 25*tf 25+tf 26*tf 26+tf 27*tf 27+tf 28*tf 28+tf 29*tf 29+tf 30*tf 30+tf 31*tf 31+tf 32*tf 32+tf 33*tf 33+tf 34*tf 34+tf 35*tf 35+tf 36*tf 36+tf 37*tf 37+tf 38*tf 38+tf 39*tf 39+tf 40*tf 40+tf 41*tf 41+tf 42*tf 42+tf 43*tf 43+tf 44*tf 44+tf 45*tf 45+tf 46*tf 46+tf 47*tf 47+tf 48*tf 48+tf 49*tf 49+tf 50*tf 50+tf 51*tf 51+tf 52*tf 52+tf 53*tf 53+tf 54*tf 54+tf 55*tf 55:=by
    rw[hfin_fold,hfr56];simp only[List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Nat.zero_add]
  have hq2_eq:(∑ i:Fin 28,rf i*rf i)=rf 0*rf 0+rf 1*rf 1+rf 2*rf 2+rf 3*rf 3+rf 4*rf 4+rf 5*rf 5+rf 6*rf 6+rf 7*rf 7+rf 8*rf 8+rf 9*rf 9+rf 10*rf 10+rf 11*rf 11+rf 12*rf 12+rf 13*rf 13+rf 14*rf 14+rf 15*rf 15+rf 16*rf 16+rf 17*rf 17+rf 18*rf 18+rf 19*rf 19+rf 20*rf 20+rf 21*rf 21+rf 22*rf 22+rf 23*rf 23+rf 24*rf 24+rf 25*rf 25+rf 26*rf 26+rf 27*rf 27:=by
    rw[hfin_fold,hfr28];simp only[List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Nat.zero_add]
  have hq1_eq:(∑ i:Fin 8,wf i*wf i)=wf 0*wf 0+wf 1*wf 1+wf 2*wf 2+wf 3*wf 3+wf 4*wf 4+wf 5*wf 5+wf 6*wf 6+wf 7*wf 7:=by
    rw[hfin_fold,hfr8];simp only[List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Nat.zero_add]
  have hs0_eq:(∑ i:Fin 8,wf i)=wf 0+wf 1+wf 2+wf 3+wf 4+wf 5+wf 6+wf 7:=by
    rw[hfin_fold,hfr8];simp only[List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Nat.zero_add]
  rw[hq4_eq,hq3_eq,hq2_eq,hq1_eq,hs0_eq];rfl
lemma vX (fk0Tab vN:Nat→ Nat) (M:Nat)
    (hfk:∀ fk,fk0Tab fk<8) {g:Nat} (hsym:qd 8 g=true) :
    (∑ π:Equiv.Perm (Fin 8),
      qv (s:=0) (d:=4) rfl (qa 0 0)
        (fun G S=>(vN (fk0Tab (jv G S)):Int)-(M:Int)) ((qa 8 g).comap π)) =
    j7 vN M (jw 3 (qh.map fun t=>fk0Tab (xb g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val))):=by
  set G:=qa 8 g
  have hs:=jC (s:=0) (d:=4) rfl G (qa 0 0)
    (fun G' S=>(vN (fk0Tab (jv G' S)):Int)-(M:Int))
    (fun _ S=>(vN (fk0Tab (jv G S)):Int)-(M:Int))
    (fun g' S _=>by rw[xP])
  rw[hs]
  let r0:Fin 0↪Fin 8:=⟨Fin.elim0,fun a=>a.elim0⟩
  have hfilt:(univ:Finset (Fin 0↪Fin 8)).filter
      (fun r=>∀ i j:Fin 0,G.Adj (r i) (r j)↔(qa 0 0).Adj i j)={r0}:=by
    ext r;simp only[mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun _=>by ext i;exact i.elim0,fun _ i=>i.elim0⟩
  have hc:(Finset.univ.image r0)ᶜ=(univ:Finset (Fin 8)):=by
    ext x;simp only[mem_compl,mem_image,mem_univ,true_and,iff_true,not_exists];intro i;exact i.elim0
  rw[hfilt,sum_singleton,hc,Finset.sum_product]
  set fp:=jw 3 (qh.map fun t=>fk0Tab (xb g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val))
  rw[← yr vN M fp]
  have hsub:=vx
  have hlen:qh.length=70:=by decide
  have hnd_all:=hsub.2.2;simp only[List.all_eq_true,Bool.and_eq_true] at hnd_all
  have hmatch:∀ A∈(univ:Finset (Fin 8)).powersetCard 4,vN (fk0Tab (jv G A))=vG vN fp A:=by
    intro A hA
    have hmem:A∈(qh.map fun t=>({t.1,t.2.1,t.2.2.1,t.2.2.2.1}:Finset (Fin 8))).toFinset:=hsub.2.1.symm ▸ hA
    rw[List.mem_toFinset,List.mem_map] at hmem
    obtain ⟨t,ht,rfl⟩:=hmem
    obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.1 ht
    have hk70:k<70:=by omega
    let ki:Fin 70:=⟨k,hk70⟩
    have hex:∃ i∈ List.finRange 70,(let q:=qh[i.val]!;({q.1,q.2.1,q.2.2.1,q.2.2.2.1}:Finset (Fin 8)) ==
        {qh[k].1,qh[k].2.1,qh[k].2.2.1,qh[k].2.2.2.1})=true :=
      ⟨ki,List.mem_finRange ki,by dsimp only[ki];rw[getElem!_pos qh k hk];exact beq_self_eq_true _⟩
    dsimp only[vG]
    cases hf:(List.finRange 70).find? (fun i=>let q:=qh[i.val]!;({q.1,q.2.1,q.2.2.1,q.2.2.2.1}:Finset (Fin 8)) ==
        {qh[k].1,qh[k].2.1,qh[k].2.2.1,qh[k].2.2.2.1}) with
    | none =>
      rcases hex with ⟨i,hi,heq⟩;exfalso
      have hnone:=List.find?_eq_none.1 hf i hi
      exact hnone heq
    | some j =>
      have hj_eq:({qh[j.val]!.1,qh[j.val]!.2.1,qh[j.val]!.2.2.1,qh[j.val]!.2.2.2.1}:Finset (Fin 8)) =
          {qh[k].1,qh[k].2.1,qh[k].2.2.1,qh[k].2.2.2.1}:=by
        have hs:=List.find?_some hf;dsimp only at hs;exact beq_iff_eq.1 hs
      have hdec:(fp/ Nat.pow 2 (3*j.val))%8=fk0Tab (jv G {qh[j.val]!.1,qh[j.val]!.2.1,qh[j.val]!.2.2.1,qh[j.val]!.2.2.2.1}):=by
        have hlt_l:∀ x∈ qh.map (fun t=>fk0Tab (xb g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val)),x<2^3:=by
          intro x hx;rcases List.mem_map.1 hx with ⟨_,_,rfl⟩;exact hfk _
        have hd:=yP 3 _ hlt_l j.val (by simp[hlen,j.isLt])
        have hmemj:qh[j.val]!∈ qh:=by rw[getElem!_pos qh j.val (by omega)];exact List.getElem_mem (by omega)
        have hnd8:([qh[j.val]!.1.val,qh[j.val]!.2.1.val,qh[j.val]!.2.2.1.val,qh[j.val]!.2.2.2.1.val,
            qh[j.val]!.2.2.2.2.1.val,qh[j.val]!.2.2.2.2.2.1.val,qh[j.val]!.2.2.2.2.2.2.1.val,
            qh[j.val]!.2.2.2.2.2.2.2.val]:List Nat).Nodup:=of_decide_eq_true (hnd_all _ hmemj).2
        have hnd4:([qh[j.val]!.1.val,qh[j.val]!.2.1.val,qh[j.val]!.2.2.1.val,qh[j.val]!.2.2.2.1.val]:List Nat).Nodup:=by
          simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,not_false_eq_true,and_true] at hnd8 ⊢
          exact ⟨⟨hnd8.1.1,hnd8.1.2.1,hnd8.1.2.2.1⟩,⟨hnd8.2.1.1,hnd8.2.1.2.1⟩,hnd8.2.2.1.1⟩
        rw[yQ hsym hnd4]
        have hget:(qh.map fun t=>fk0Tab (xb g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val))[j.val]! =
            fk0Tab (xb g qh[j.val]!.1.val qh[j.val]!.2.1.val qh[j.val]!.2.2.1.val qh[j.val]!.2.2.2.1.val):=by
          rw[getElem!_pos _ j.val (by simp[hlen,j.isLt]),List.getElem_map,getElem!_pos qh j.val (by omega)]
        simpa [hget] using hd
      dsimp only;rw[hdec,hj_eq]
      rfl
  refine sum_congr rfl fun A hA=>sum_congr rfl fun B hB=>by rw[hmatch A hA,hmatch B hB]
def qr {α:Type} (f:α→ Int):List α→ Int→ Int
  | [],acc=>acc
  | x :: xs,acc=>jL (acc+f x) fun acc'=>qr f xs acc'
lemma qO {α:Type} (f:α→ Int) :
    ∀ (L:List α) (acc:Int),qr f L acc=acc+(L.map f).sum
  | [],acc=>by simp[qr]
  | x :: xs,acc=>by
    unfold qr;rw[j6,qO f xs];simp only[List.map_cons,List.sum_cons];ring
def z7 {α:Type} (f:α→ Option Int):List α→ Int→ Option Int
  | [],acc=>some acc
  | x :: xs,acc =>
    match f x with
    | none=>none
    | some v=>jL (acc+v) fun acc'=>z7 f xs acc'
lemma jK {α:Type} (f:α→ Option Int) (g:α→ Int) :
    ∀ (L:List α) (acc s:Int),
      (∀ x∈ L,∀ v,f x=some v→ g x=v) →
      z7 f L acc=some s→ acc+(L.map g).sum=s
  | [],acc,s,_,h=>by simp[z7] at h;simp[h]
  | x :: xs,acc,s,hfg,h=>by
    unfold z7 at h
    cases hfx:f x with
    | none=>simp[hfx] at h
    | some v =>
      simp only[hfx,j6] at h
      have hgx:g x=v:=hfg x (List.mem_cons_self ..) v hfx
      have htail:=jK f g xs (acc+v) s (fun y hy=>hfg y (List.mem_cons_of_mem _ hy)) h
      simp only[List.map_cons,List.sum_cons,hgx];linarith
def xA (g u v a b c:Nat):Nat :=
  qb (if qc g a b then 1 else 0) fun eab =>
  qb (if qc g a c then 1 else 0) fun eac =>
  qb (if qc g b c then 1 else 0) fun ebc =>
  qb (((if qc g a u then 1 else 0)+2*(if qc g a v then 1 else 0))*3+(eab+eac)) fun ca =>
  qb (((if qc g b u then 1 else 0)+2*(if qc g b v then 1 else 0))*3+(eab+ebc)) fun cb =>
  qb (((if qc g c u then 1 else 0)+2*(if qc g c v then 1 else 0))*3+(eac+ebc)) fun cc =>
  let p:=zj ca cb cc
  (p.1*12+p.2.1)*12+p.2.2
lemma kJ (g u v a b c:Nat):xA g u v a b c<1728:=by
  unfold xA;simp only[qk]
  have hs:∀ x y z:Nat,x<12→ y<12→ z<12 →
      ((zj x y z).1*12+(zj x y z).2.1)*12+(zj x y z).2.2<1728:=by
    intro x y z hx hy hz;unfold zj;split_ifs <;> dsimp only <;> omega
  apply hs <;> (split_ifs <;> omega)
lemma jx {g:Nat} (hsym:qd 8 g=true) (r:Fin 2↪Fin 8)
    {a b c:Fin 8} (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    qD (qa 8 g) r {a,b,c}=xA g (r 0).val (r 1).val a.val b.val c.val:=by
  rw[zW (qa 8 g) r hab hac hbc]
  have hG:=fun x y:Fin 8=>qi hsym x y
  have hsymA:∀ x y:Fin 8,qc g x.val y.val=qc g y.val x.val:=fun x y=>by
    have h1:=(qa 8 g).adj_comm x y
    rw[hG,hG] at h1;cases hx:qc g x.val y.val <;> cases hy:qc g y.val x.val <;> simp_all
  have hirr:∀ x:Fin 8,¬ (qa 8 g).Adj x x:=fun x=>(qa 8 g).loopless.irrefl x
  have hdeg:∀ u:Fin 8,(∑ y∈({a,b,c}:Finset (Fin 8)),if (qa 8 g).Adj u y then 1 else 0) =
      (if (qa 8 g).Adj u a then 1 else 0)+(if (qa 8 g).Adj u b then 1 else 0) +
      (if (qa 8 g).Adj u c then 1 else 0):=fun u=>by
    rw[sum_insert (by simp[hab,hac]),sum_insert (by simp[hbc]),sum_singleton];ring
  unfold xA;simp only[qk]
  rw[hdeg a,hdeg b,hdeg c]
  simp only[hirr,↓reduceIte,hG,hsymA b a,hsymA c a,hsymA c b,zero_add,add_zero]
def x2 (r0 r1 r2 r3 r4 r5:Fin 8) (i:Fin 6):Fin 8 :=
  match i.val with | 0=>r0 | 1=>r1 | 2=>r2 | 3=>r3 | 4=>r4 | _=>r5
lemma yR {r0 r1 r2 r3 r4 r5:Fin 8}
    (hnd:([r0.val,r1.val,r2.val,r3.val,r4.val,r5.val]:List Nat).Nodup) :
    Function.Injective (x2 r0 r1 r2 r3 r4 r5):=by
  simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,not_false_eq_true,and_true] at hnd
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only[x2] at hij <;> try rfl
  all_goals
    exfalso
    exact absurd (congrArg Fin.val hij) (by tauto)
def ve (q:Nat→ Nat→ Nat) (M f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19:Nat):Int :=
  qb f0 fun f0=>qb f1 fun f1=>qb f2 fun f2=>qb f3 fun f3=>qb f4 fun f4 =>
  qb f5 fun f5=>qb f6 fun f6=>qb f7 fun f7=>qb f8 fun f8=>qb f9 fun f9 =>
  qb f10 fun f10=>qb f11 fun f11=>qb f12 fun f12=>qb f13 fun f13=>qb f14 fun f14 =>
  qb f15 fun f15=>qb f16 fun f16=>qb f17 fun f17=>qb f18 fun f18=>qb f19 fun f19 =>
  let s3:=q f0 f0+q f1 f1+q f2 f2+q f3 f3+q f4 f4+q f5 f5+q f6 f6+q f7 f7+q f8 f8+q f9 f9+q f10 f10+q f11 f11+q f12 f12+q f13 f13+q f14 f14+q f15 f15+q f16 f16+q f17 f17+q f18 f18+q f19 f19
  let s0:=q f0 f19+q f1 f18+q f2 f17+q f3 f16+q f4 f15+q f5 f14+q f6 f13+q f7 f12+q f8 f11+q f9 f10
  let s1:=q f0 f7+q f0 f8+q f0 f9+q f0 f13+q f0 f14+q f0 f15+q f0 f16+q f0 f17+q f0 f18+q f1 f5+q f1 f6+q f1 f9+q f1 f11+q f1 f12+q f1 f15+q f1 f16+q f1 f17+q f1 f19+q f2 f4+q f2 f6+q f2 f8+q f2 f10+q f2 f12+q f2 f14+q f2 f16+q f2 f18+q f2 f19+q f3 f4+q f3 f5+q f3 f7+q f3 f10+q f3 f11+q f3 f13+q f3 f17+q f3 f18+q f3 f19+q f4 f9+q f4 f11+q f4 f12+q f4 f13+q f4 f14+q f4 f18+q f4 f19+q f5 f8+q f5 f10+q f5 f12+q f5 f13+q f5 f15+q f5 f17+q f5 f19+q f6 f7+q f6 f10+q f6 f11+q f6 f14+q f6 f15+q f6 f16+q f6 f19+q f7 f10+q f7 f11+q f7 f14+q f7 f15+q f7 f17+q f7 f18+q f8 f10+q f8 f12+q f8 f13+q f8 f15+q f8 f16+q f8 f18+q f9 f11+q f9 f12+q f9 f13+q f9 f14+q f9 f16+q f9 f17+q f10 f15+q f10 f18+q f10 f19+q f11 f14+q f11 f17+q f11 f19+q f12 f13+q f12 f16+q f12 f19+q f13 f17+q f13 f18+q f14 f16+q f14 f18+q f15 f16+q f15 f17
  let s2:=q f0 f1+q f0 f2+q f0 f3+q f0 f4+q f0 f5+q f0 f6+q f0 f10+q f0 f11+q f0 f12+q f1 f2+q f1 f3+q f1 f4+q f1 f7+q f1 f8+q f1 f10+q f1 f13+q f1 f14+q f2 f3+q f2 f5+q f2 f7+q f2 f9+q f2 f11+q f2 f13+q f2 f15+q f3 f6+q f3 f8+q f3 f9+q f3 f12+q f3 f14+q f3 f15+q f4 f5+q f4 f6+q f4 f7+q f4 f8+q f4 f10+q f4 f16+q f4 f17+q f5 f6+q f5 f7+q f5 f9+q f5 f11+q f5 f16+q f5 f18+q f6 f8+q f6 f9+q f6 f12+q f6 f17+q f6 f18+q f7 f8+q f7 f9+q f7 f13+q f7 f16+q f7 f19+q f8 f9+q f8 f14+q f8 f17+q f8 f19+q f9 f15+q f9 f18+q f9 f19+q f10 f11+q f10 f12+q f10 f13+q f10 f14+q f10 f16+q f10 f17+q f11 f12+q f11 f13+q f11 f15+q f11 f16+q f11 f18+q f12 f14+q f12 f15+q f12 f17+q f12 f18+q f13 f14+q f13 f15+q f13 f16+q f13 f19+q f14 f15+q f14 f17+q f14 f19+q f15 f18+q f15 f19+q f16 f17+q f16 f18+q f16 f19+q f17 f18+q f17 f19+q f18 f19
  Int.ofNat (216*s3+492480*s0+27360*s1+2880*s2)- Int.ofNat (M*7650720)
def zp:List (Fin 20×Fin 20):=[(0,19),(1,18),(2,17),(3,16),(4,15),(5,14),(6,13),(7,12),(8,11),(9,10)]
def zq:List (Fin 20×Fin 20):=[(0,7),(0,8),(0,9),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,5),(1,6),(1,9),(1,11),(1,12),(1,15),(1,16),(1,17),(1,19),(2,4),(2,6),(2,8),(2,10),(2,12),(2,14),(2,16),(2,18),(2,19),(3,4),(3,5),(3,7),(3,10),(3,11),(3,13),(3,17),(3,18),(3,19),(4,9),(4,11),(4,12),(4,13),(4,14),(4,18),(4,19),(5,8),(5,10),(5,12),(5,13),(5,15),(5,17),(5,19),(6,7),(6,10),(6,11),(6,14),(6,15),(6,16),(6,19),(7,10),(7,11),(7,14),(7,15),(7,17),(7,18),(8,10),(8,12),(8,13),(8,15),(8,16),(8,18),(9,11),(9,12),(9,13),(9,14),(9,16),(9,17),(10,15),(10,18),(10,19),(11,14),(11,17),(11,19),(12,13),(12,16),(12,19),(13,17),(13,18),(14,16),(14,18),(15,16),(15,17)]
def zr:List (Fin 20×Fin 20):=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,10),(0,11),(0,12),(1,2),(1,3),(1,4),(1,7),(1,8),(1,10),(1,13),(1,14),(2,3),(2,5),(2,7),(2,9),(2,11),(2,13),(2,15),(3,6),(3,8),(3,9),(3,12),(3,14),(3,15),(4,5),(4,6),(4,7),(4,8),(4,10),(4,16),(4,17),(5,6),(5,7),(5,9),(5,11),(5,16),(5,18),(6,8),(6,9),(6,12),(6,17),(6,18),(7,8),(7,9),(7,13),(7,16),(7,19),(8,9),(8,14),(8,17),(8,19),(9,15),(9,18),(9,19),(10,11),(10,12),(10,13),(10,14),(10,16),(10,17),(11,12),(11,13),(11,15),(11,16),(11,18),(12,14),(12,15),(12,17),(12,18),(13,14),(13,15),(13,16),(13,19),(14,15),(14,17),(14,19),(15,18),(15,19),(16,17),(16,18),(16,19),(17,18),(17,19),(18,19)]
def k1 :
    zp.Nodup∧zq.Nodup∧zr.Nodup ∧
    zp.all (fun p=>p.1.val< p.2.val)=true ∧
    zq.all (fun p=>p.1.val< p.2.val)=true ∧
    zr.all (fun p=>p.1.val< p.2.val)=true ∧
    (List.finRange 20).all (fun i=>(List.finRange 20).all fun j =>
      let a:=qe[i.val]!;let b:=qe[j.val]!
      let c:=(({a.1,a.2.1,a.2.2}:Finset (Fin 6))∩{b.1,b.2.1,b.2.2}).card
      (if c==3 then i==j
       else if c==0 then zp.elem (i,j)||zp.elem (j,i)
       else if c==1 then zq.elem (i,j)||zq.elem (j,i)
       else if c==2 then zr.elem (i,j)||zr.elem (j,i)
       else false) &&
      (if zp.elem (i,j) then c==0 else true) &&
      (if zq.elem (i,j) then c==1 else true) &&
      (if zr.elem (i,j) then c==2 else true))=true:=by
  decide +kernel
lemma kE (qN:Nat→ Nat→ Nat) (M:Nat) (hq_sym:∀ a b,qN a b=qN b a)
    (f:Fin 20→ Nat) :
    (∑ i:Fin 20,∑ j:Fin 20,
      ql 3 ((({qe[i.val]!.1,qe[i.val]!.2.1,qe[i.val]!.2.2}:Finset (Fin 6)) ∩
        {qe[j.val]!.1,qe[j.val]!.2.1,qe[j.val]!.2.2}).card) *
        ((qN (f i) (f j):Int)-(M:Int))) =
    ve qN M (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)
                  (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) (f 16) (f 17) (f 18) (f 19):=by
  let cOf:Fin 20→ Fin 20→ Nat:=fun i j =>
    (({qe[i.val]!.1,qe[i.val]!.2.1,qe[i.val]!.2.2}:Finset (Fin 6)) ∩
      {qe[j.val]!.1,qe[j.val]!.2.1,qe[j.val]!.2.2}).card
  obtain ⟨hnd0,hnd1,hnd2,hlt0,hlt1,hlt2,hall⟩:=k1
  simp only[List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true,decide_eq_true_eq] at hlt0 hlt1 hlt2 hall
  have hpart:∀ (L:List (Fin 20×Fin 20)) (k:Nat) (g:Fin 20→ Fin 20→ Int),
      (∀ i j,g i j=g j i)→ L.Nodup→ (∀ p∈ L,p.1.val< p.2.val) →
      (∀ i j:Fin 20,cOf i j=k↔(i,j)∈ L∨(j,i)∈ L) →
      (∑ p:Fin 20×Fin 20,if cOf p.1 p.2=k then g p.1 p.2 else 0) =
      2*((L.map fun p=>g p.1 p.2).sum):=by
    intro L k g hgsym hnd hlt hiff
    have hdisj:Disjoint L.toFinset (L.map Prod.swap).toFinset:=by
      rw[Finset.disjoint_left];intro p hp1 hp2
      rw[List.mem_toFinset] at hp1 hp2;rw[List.mem_map] at hp2
      rcases hp2 with ⟨q,hq,rfl⟩
      have h1:=hlt (q.2,q.1) hp1;have h2:=hlt q hq;dsimp at h1 h2;omega
    have hfil:(univ:Finset (Fin 20×Fin 20)).filter (fun p=>cOf p.1 p.2=k) =
        L.toFinset∪(L.map Prod.swap).toFinset:=by
      ext ⟨i,j⟩
      simp only[mem_filter,mem_univ,true_and,mem_union,List.mem_toFinset,List.mem_map,Prod.exists,Prod.swap_prod_mk,Prod.mk.injEq]
      rw[hiff i j]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨j,i,h,rfl,rfl⟩
      · rintro (h | ⟨a,b,hab,rfl,rfl⟩)
        · exact Or.inl h
        · exact Or.inr hab
    have hndS:(L.map Prod.swap).Nodup:=hnd.map (fun a b h=>by
      rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩;simp only[Prod.swap_prod_mk,Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1)
    rw[← Finset.sum_filter,hfil,Finset.sum_union hdisj,List.sum_toFinset _ hnd,List.sum_toFinset _ hndS,List.map_map]
    have hsw:(L.map ((fun p:Fin 20×Fin 20=>g p.1 p.2)∘Prod.swap)).sum=(L.map fun p=>g p.1 p.2).sum :=
      congrArg List.sum (List.map_congr_left fun p _=>by simp only[Function.comp_apply];exact hgsym _ _)
    rw[hsw];ring
  have hc_lt:∀ i j:Fin 20,cOf i j=0∨cOf i j=1∨cOf i j=2∨cOf i j=3:=by
    intro i j
    have h:=(hall i j).1.1.1
    by_cases h3:cOf i j=3
    · exact Or.inr (Or.inr (Or.inr h3))
    · by_cases h0:cOf i j=0
      · exact Or.inl h0
      · by_cases h1:cOf i j=1
        · exact Or.inr (Or.inl h1)
        · by_cases h2:cOf i j=2
          · exact Or.inr (Or.inr (Or.inl h2))
          · dsimp only[cOf] at h3 h0 h1 h2
            simp only[beq_false_of_ne h3,beq_false_of_ne h0,beq_false_of_ne h1,beq_false_of_ne h2,Bool.false_eq_true,↓reduceIte] at h
  have hiff3:∀ i j:Fin 20,cOf i j=3↔i=j:=by
    intro i j;constructor
    · intro h3;have h:=(hall i j).1.1.1;dsimp only[cOf] at h3
      simp only[h3,beq_self_eq_true,↓reduceIte,beq_iff_eq] at h;exact h
    · rintro rfl;have h:=(hall i i).1.1.1
      have hne0:(i,i) ∉ zp:=fun hm=>by have:=hlt0 (i,i) hm;dsimp at this;omega
      have hne1:(i,i) ∉ zq:=fun hm=>by have:=hlt1 (i,i) hm;dsimp at this;omega
      have hne2:(i,i) ∉ zr:=fun hm=>by have:=hlt2 (i,i) hm;dsimp at this;omega
      rcases hc_lt i i with h0 | h1 | h2 | h3
      · dsimp only[cOf] at h0;simp only[h0,show (0==3)=false from rfl,beq_self_eq_true,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,List.elem_eq_mem,decide_eq_true_eq,or_self] at h;exact absurd h hne0
      · dsimp only[cOf] at h1;simp only[h1,show (1==3)=false from rfl,show (1==0)=false from rfl,beq_self_eq_true,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,List.elem_eq_mem,decide_eq_true_eq,or_self] at h;exact absurd h hne1
      · dsimp only[cOf] at h2;simp only[h2,show (2==3)=false from rfl,show (2==0)=false from rfl,show (2==1)=false from rfl,beq_self_eq_true,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,List.elem_eq_mem,decide_eq_true_eq,or_self] at h;exact absurd h hne2
      · exact h3
  have hc_sym:∀ i j:Fin 20,cOf i j=cOf j i:=fun i j=>by dsimp only[cOf];rw[Finset.inter_comm]
  have hiff_k:∀ (L:List (Fin 20×Fin 20)) (k:Nat),
      (∀ i j,cOf i j=k→ (i,j)∈ L∨(j,i)∈ L)→ (∀ i j,(i,j)∈ L→ cOf i j=k) →
      ∀ i j,cOf i j=k↔(i,j)∈ L∨(j,i)∈ L:=fun L k h1 h2 i j =>
    ⟨h1 i j,fun h=>by
      rcases h with h | h
      · exact h2 i j h
      · rw[hc_sym];exact h2 j i h⟩
  have hiff0:=hiff_k zp 0
    (fun i j h0=>by have h:=(hall i j).1.1.1;dsimp only[cOf] at h0;simpa only[h0,show (0==3)=false from rfl,beq_self_eq_true,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,List.elem_eq_mem,decide_eq_true_eq] using h)
    (fun i j hm=>by have h:=(hall i j).1.1.2;dsimp only[cOf];simpa only[List.elem_eq_mem,hm,decide_true,↓reduceIte,beq_iff_eq] using h)
  have hiff1:=hiff_k zq 1
    (fun i j h1=>by have h:=(hall i j).1.1.1;dsimp only[cOf] at h1;simpa only[h1,show (1==3)=false from rfl,show (1==0)=false from rfl,beq_self_eq_true,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,List.elem_eq_mem,decide_eq_true_eq] using h)
    (fun i j hm=>by have h:=(hall i j).1.2;dsimp only[cOf];simpa only[List.elem_eq_mem,hm,decide_true,↓reduceIte,beq_iff_eq] using h)
  have hiff2:=hiff_k zr 2
    (fun i j h2=>by have h:=(hall i j).1.1.1;dsimp only[cOf] at h2;simpa only[h2,show (2==3)=false from rfl,show (2==0)=false from rfl,show (2==1)=false from rfl,beq_self_eq_true,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,List.elem_eq_mem,decide_eq_true_eq] using h)
    (fun i j hm=>by have h:=(hall i j).2;dsimp only[cOf];simpa only[List.elem_eq_mem,hm,decide_true,↓reduceIte,beq_iff_eq] using h)
  have hsplit:(∑ i:Fin 20,∑ j:Fin 20,ql 3 (cOf i j)*((qN (f i) (f j):Int)-(M:Int))) =
      (∑ p:Fin 20×Fin 20,ql 3 (cOf p.1 p.2)*(qN (f p.1) (f p.2):Int)) -
      (M:Int)*(∑ p:Fin 20×Fin 20,ql 3 (cOf p.1 p.2)):=by
    rw[← Fintype.sum_prod_type',Finset.mul_sum,←Finset.sum_sub_distrib]
    refine sum_congr rfl fun p _=>by ring
  rw[hsplit]
  have hw0:ql 3 0=246240:=by decide
  have hw1:ql 3 1=13680:=by decide
  have hw2:ql 3 2=1440:=by decide
  have hw3:ql 3 3=216:=by decide
  have hdecomp:∀ g:Fin 20×Fin 20→ Int,
      (∑ p:Fin 20×Fin 20,ql 3 (cOf p.1 p.2)*g p) =
      216*(∑ p:Fin 20×Fin 20,if cOf p.1 p.2=3 then g p else 0) +
      246240*(∑ p:Fin 20×Fin 20,if cOf p.1 p.2=0 then g p else 0) +
      13680*(∑ p:Fin 20×Fin 20,if cOf p.1 p.2=1 then g p else 0) +
      1440*(∑ p:Fin 20×Fin 20,if cOf p.1 p.2=2 then g p else 0):=by
    intro g;simp only[Finset.mul_sum,←Finset.sum_add_distrib]
    refine sum_congr rfl fun p _=>?_
    rcases hc_lt p.1 p.2 with h | h | h | h <;> simp[h,hw0,hw1,hw2,hw3]
  have hdiag:∀ g:Fin 20×Fin 20→ Int,
      (∑ p:Fin 20×Fin 20,if cOf p.1 p.2=3 then g p else 0)=∑ i:Fin 20,g (i,i):=fun g=>by
    have hfil:(univ:Finset (Fin 20×Fin 20)).filter (fun p=>cOf p.1 p.2=3)=univ.image (fun i:Fin 20=>(i,i)):=by
      ext ⟨i,j⟩;simp only[mem_filter,mem_univ,true_and,mem_image,Prod.mk.injEq,hiff3]
      exact ⟨fun h=>⟨i,rfl,h⟩,fun ⟨k,h1,h2⟩=>h1.symm.trans h2⟩
    rw[← Finset.sum_filter,hfil,Finset.sum_image (fun a _ b _ h=>(Prod.mk.inj h).1)]
  have hMsum:(∑ p:Fin 20×Fin 20,ql 3 (cOf p.1 p.2))=7650720:=by
    have:=hdecomp (fun _=>(1:Int))
    simp only[mul_one] at this;rw[this,hdiag]
    have h0':=hpart zp 0 (fun _ _=>(1:Int)) (fun _ _=>rfl) hnd0 hlt0 hiff0
    have h1':=hpart zq 1 (fun _ _=>(1:Int)) (fun _ _=>rfl) hnd1 hlt1 hiff1
    have h2':=hpart zr 2 (fun _ _=>(1:Int)) (fun _ _=>rfl) hnd2 hlt2 hiff2
    have hlen:zp.length=10∧zq.length=90∧zr.length=90:=by decide
    rw[h0',h1',h2'];simp[hlen.1,hlen.2.1,hlen.2.2]
  rw[hMsum,hdecomp (fun p=>(qN (f p.1) (f p.2):Int)),hdiag,
      hpart zp 0 (fun i j=>(qN (f i) (f j):Int)) (fun i j=>congrArg Nat.cast (hq_sym _ _)) hnd0 hlt0 hiff0,
      hpart zq 1 (fun i j=>(qN (f i) (f j):Int)) (fun i j=>congrArg Nat.cast (hq_sym _ _)) hnd1 hlt1 hiff1,
      hpart zr 2 (fun i j=>(qN (f i) (f j):Int)) (fun i j=>congrArg Nat.cast (hq_sym _ _)) hnd2 hlt2 hiff2]
  have hcastL:∀ L:List (Fin 20×Fin 20),(L.map fun p=>(qN (f p.1) (f p.2):Int)).sum =
      ((L.map fun p=>qN (f p.1) (f p.2)).sum:Int):=fun L=>by induction L <;> simp[*]
  have hcastD:(∑ i:Fin 20,(qN (f i) (f i):Int))=((∑ i:Fin 20,qN (f i) (f i):Nat):Int):=by push_cast;rfl
  rw[hcastD,hcastL,hcastL,hcastL]
  have hsub_nat:∀ a b c d:Nat,
      216*(a:Int)+246240*(2*(b:Int))+13680*(2*(c:Int))+1440*(2*(d:Int))-(M:Int)*7650720 =
      Int.ofNat (216*a+492480*b+27360*c+2880*d)- Int.ofNat (M*7650720):=fun a b c d=>by
    simp only[Int.ofNat_eq_natCast];push_cast;ring
  rw[hsub_nat]
  unfold ve;simp only[qk]
  have hfoldL:∀ L:List (Fin 20×Fin 20),(L.map fun p=>qN (f p.1) (f p.2)).sum =
      (L.map fun p=>qN (f p.1) (f p.2)).foldl (·+·) 0:=fun L=>jm _
  have hfr20:List.finRange 20=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]:=by decide
  have hd_eq:(∑ i:Fin 20,qN (f i) (f i))=qN (f 0) (f 0)+qN (f 1) (f 1)+qN (f 2) (f 2)+qN (f 3) (f 3)+qN (f 4) (f 4)+qN (f 5) (f 5)+qN (f 6) (f 6)+qN (f 7) (f 7)+qN (f 8) (f 8)+qN (f 9) (f 9)+qN (f 10) (f 10)+qN (f 11) (f 11)+qN (f 12) (f 12)+qN (f 13) (f 13)+qN (f 14) (f 14)+qN (f 15) (f 15)+qN (f 16) (f 16)+qN (f 17) (f 17)+qN (f 18) (f 18)+qN (f 19) (f 19):=by
    rw[Fin.sum_univ_def,jm,hfr20]
    simp only[List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Nat.zero_add]
  have h0_eq:(zp.map fun p=>qN (f p.1) (f p.2)).sum=qN (f 0) (f 19)+qN (f 1) (f 18)+qN (f 2) (f 17)+qN (f 3) (f 16)+qN (f 4) (f 15)+qN (f 5) (f 14)+qN (f 6) (f 13)+qN (f 7) (f 12)+qN (f 8) (f 11)+qN (f 9) (f 10):=by
    rw[hfoldL];simp only[zp,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Nat.zero_add]
  have h1_eq:(zq.map fun p=>qN (f p.1) (f p.2)).sum=qN (f 0) (f 7)+qN (f 0) (f 8)+qN (f 0) (f 9)+qN (f 0) (f 13)+qN (f 0) (f 14)+qN (f 0) (f 15)+qN (f 0) (f 16)+qN (f 0) (f 17)+qN (f 0) (f 18)+qN (f 1) (f 5)+qN (f 1) (f 6)+qN (f 1) (f 9)+qN (f 1) (f 11)+qN (f 1) (f 12)+qN (f 1) (f 15)+qN (f 1) (f 16)+qN (f 1) (f 17)+qN (f 1) (f 19)+qN (f 2) (f 4)+qN (f 2) (f 6)+qN (f 2) (f 8)+qN (f 2) (f 10)+qN (f 2) (f 12)+qN (f 2) (f 14)+qN (f 2) (f 16)+qN (f 2) (f 18)+qN (f 2) (f 19)+qN (f 3) (f 4)+qN (f 3) (f 5)+qN (f 3) (f 7)+qN (f 3) (f 10)+qN (f 3) (f 11)+qN (f 3) (f 13)+qN (f 3) (f 17)+qN (f 3) (f 18)+qN (f 3) (f 19)+qN (f 4) (f 9)+qN (f 4) (f 11)+qN (f 4) (f 12)+qN (f 4) (f 13)+qN (f 4) (f 14)+qN (f 4) (f 18)+qN (f 4) (f 19)+qN (f 5) (f 8)+qN (f 5) (f 10)+qN (f 5) (f 12)+qN (f 5) (f 13)+qN (f 5) (f 15)+qN (f 5) (f 17)+qN (f 5) (f 19)+qN (f 6) (f 7)+qN (f 6) (f 10)+qN (f 6) (f 11)+qN (f 6) (f 14)+qN (f 6) (f 15)+qN (f 6) (f 16)+qN (f 6) (f 19)+qN (f 7) (f 10)+qN (f 7) (f 11)+qN (f 7) (f 14)+qN (f 7) (f 15)+qN (f 7) (f 17)+qN (f 7) (f 18)+qN (f 8) (f 10)+qN (f 8) (f 12)+qN (f 8) (f 13)+qN (f 8) (f 15)+qN (f 8) (f 16)+qN (f 8) (f 18)+qN (f 9) (f 11)+qN (f 9) (f 12)+qN (f 9) (f 13)+qN (f 9) (f 14)+qN (f 9) (f 16)+qN (f 9) (f 17)+qN (f 10) (f 15)+qN (f 10) (f 18)+qN (f 10) (f 19)+qN (f 11) (f 14)+qN (f 11) (f 17)+qN (f 11) (f 19)+qN (f 12) (f 13)+qN (f 12) (f 16)+qN (f 12) (f 19)+qN (f 13) (f 17)+qN (f 13) (f 18)+qN (f 14) (f 16)+qN (f 14) (f 18)+qN (f 15) (f 16)+qN (f 15) (f 17):=by
    rw[hfoldL];simp only[zq,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Nat.zero_add]
  have h2_eq:(zr.map fun p=>qN (f p.1) (f p.2)).sum=qN (f 0) (f 1)+qN (f 0) (f 2)+qN (f 0) (f 3)+qN (f 0) (f 4)+qN (f 0) (f 5)+qN (f 0) (f 6)+qN (f 0) (f 10)+qN (f 0) (f 11)+qN (f 0) (f 12)+qN (f 1) (f 2)+qN (f 1) (f 3)+qN (f 1) (f 4)+qN (f 1) (f 7)+qN (f 1) (f 8)+qN (f 1) (f 10)+qN (f 1) (f 13)+qN (f 1) (f 14)+qN (f 2) (f 3)+qN (f 2) (f 5)+qN (f 2) (f 7)+qN (f 2) (f 9)+qN (f 2) (f 11)+qN (f 2) (f 13)+qN (f 2) (f 15)+qN (f 3) (f 6)+qN (f 3) (f 8)+qN (f 3) (f 9)+qN (f 3) (f 12)+qN (f 3) (f 14)+qN (f 3) (f 15)+qN (f 4) (f 5)+qN (f 4) (f 6)+qN (f 4) (f 7)+qN (f 4) (f 8)+qN (f 4) (f 10)+qN (f 4) (f 16)+qN (f 4) (f 17)+qN (f 5) (f 6)+qN (f 5) (f 7)+qN (f 5) (f 9)+qN (f 5) (f 11)+qN (f 5) (f 16)+qN (f 5) (f 18)+qN (f 6) (f 8)+qN (f 6) (f 9)+qN (f 6) (f 12)+qN (f 6) (f 17)+qN (f 6) (f 18)+qN (f 7) (f 8)+qN (f 7) (f 9)+qN (f 7) (f 13)+qN (f 7) (f 16)+qN (f 7) (f 19)+qN (f 8) (f 9)+qN (f 8) (f 14)+qN (f 8) (f 17)+qN (f 8) (f 19)+qN (f 9) (f 15)+qN (f 9) (f 18)+qN (f 9) (f 19)+qN (f 10) (f 11)+qN (f 10) (f 12)+qN (f 10) (f 13)+qN (f 10) (f 14)+qN (f 10) (f 16)+qN (f 10) (f 17)+qN (f 11) (f 12)+qN (f 11) (f 13)+qN (f 11) (f 15)+qN (f 11) (f 16)+qN (f 11) (f 18)+qN (f 12) (f 14)+qN (f 12) (f 15)+qN (f 12) (f 17)+qN (f 12) (f 18)+qN (f 13) (f 14)+qN (f 13) (f 15)+qN (f 13) (f 16)+qN (f 13) (f 19)+qN (f 14) (f 15)+qN (f 14) (f 17)+qN (f 14) (f 19)+qN (f 15) (f 18)+qN (f 15) (f 19)+qN (f 16) (f 17)+qN (f 16) (f 18)+qN (f 16) (f 19)+qN (f 17) (f 18)+qN (f 17) (f 19)+qN (f 18) (f 19):=by
    rw[hfoldL];simp only[zr,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Nat.zero_add]
  rw[hd_eq,h0_eq,h1_eq,h2_eq]
def jb (fk0 fk1:Nat→ Nat) (q0 q1:Nat→ Nat→ Nat) (M0 M1:Nat) (g:Nat)
    (t:Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8):Int :=
  let (u,v,r0,r1,r2,r3,r4,r5):=t
  let uv:=u.val;let vv:=v.val
  let a0:=r0.val;let a1:=r1.val;let a2:=r2.val;let a3:=r3.val;let a4:=r4.val;let a5:=r5.val
  let isEd:=qc g uv vv
  let fk:=if isEd then fk1 else fk0
  let q:=if isEd then q1 else q0
  let M:=if isEd then M1 else M0
  let fc (x y z:Nat):Nat:=fk (xA g uv vv x y z)
  ve q M
    (fc a0 a1 a2) (fc a0 a1 a3) (fc a0 a1 a4) (fc a0 a1 a5)
    (fc a0 a2 a3) (fc a0 a2 a4) (fc a0 a2 a5) (fc a0 a3 a4)
    (fc a0 a3 a5) (fc a0 a4 a5) (fc a1 a2 a3) (fc a1 a2 a4)
    (fc a1 a2 a5) (fc a1 a3 a4) (fc a1 a3 a5) (fc a1 a4 a5)
    (fc a2 a3 a4) (fc a2 a3 a5) (fc a2 a4 a5) (fc a3 a4 a5)
def vy (fk0 fk1:Nat→ Nat) (q0 q1:Nat→ Nat→ Nat) (M0 M1:Nat) (g:Nat):Int :=
  qr (jb fk0 fk1 q0 q1 M0 M1 g) qI 0
def qP (σEdge:Bool) (fk2Tab:Nat→ Nat) (qN:Nat→ Nat→ Nat) (M:Nat) (g:Nat)
    (t:Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8):Int :=
  let (u,v,r0,r1,r2,r3,r4,r5):=t
  if qc g u.val v.val != σEdge then 0
  else
    let uv:=u.val;let vv:=v.val
    let a0:=r0.val;let a1:=r1.val;let a2:=r2.val;let a3:=r3.val;let a4:=r4.val;let a5:=r5.val
    let fc (x y z:Nat):Nat:=fk2Tab (xA g uv vv x y z)
    ve qN M
      (fc a0 a1 a2) (fc a0 a1 a3) (fc a0 a1 a4) (fc a0 a1 a5)
      (fc a0 a2 a3) (fc a0 a2 a4) (fc a0 a2 a5) (fc a0 a3 a4)
      (fc a0 a3 a5) (fc a0 a4 a5) (fc a1 a2 a3) (fc a1 a2 a4)
      (fc a1 a2 a5) (fc a1 a3 a4) (fc a1 a3 a5) (fc a1 a4 a5)
      (fc a2 a3 a4) (fc a2 a3 a5) (fc a2 a4 a5) (fc a3 a4 a5)
lemma xm (fk0 fk1:Nat→ Nat) (q0 q1:Nat→ Nat→ Nat) (M0 M1 g:Nat) :
    qr (qP false fk0 q0 M0 g) qI 0 +
    qr (qP true fk1 q1 M1 g) qI 0 =
    vy fk0 fk1 q0 q1 M0 M1 g:=by
  unfold vy;simp only[qO,zero_add]
  have hadd:∀ L:List (Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8),
      (L.map (qP false fk0 q0 M0 g)).sum+(L.map (qP true fk1 q1 M1 g)).sum =
      (L.map (jb fk0 fk1 q0 q1 M0 M1 g)).sum:=fun L=>by
    induction L with
    | nil=>simp
    | cons t ts ih =>
      simp only[List.map_cons,List.sum_cons]
      have ht:qP false fk0 q0 M0 g t+qP true fk1 q1 M1 g t =
          jb fk0 fk1 q0 q1 M0 M1 g t:=by
        rcases t with ⟨u,v,r0,r1,r2,r3,r4,r5⟩
        unfold qP jb
        cases h:qc g u.val v.val
        · simp[h,bne,Bool.false_eq_true]
        · simp[h,bne]
      linarith
  exact hadd qI
lemma yt (σNat nf nvec:Nat)
    (vf:Nat→ Nat→ Int) (afSwap:Nat→ Nat)
    (omTri:Nat→ Nat→ Nat) (ov:Nat→ Int)
    (h_vf_sent:∀ k< nvec,vf k nf=0)
    (h_af_lt:∀ a< nf,afSwap a< nf) (h_af_sent:afSwap nf=nf)
    (h_af_inv:∀ a< nf,afSwap (afSwap a)=a)
    (h_om_swap:∀ a< nf,∀ b< nf,a≤ b →
      (if afSwap a≤ afSwap b then omTri (afSwap a) (afSwap b) else omTri (afSwap b) (afSwap a))=omTri a b)
    (h_ov_min:∀ a< nf,∀ b< nf,a≤ b →
      zn (a,b)≤ zn (qR (afSwap a) (afSwap b)) →
      ov (omTri a b)=(∑ k:Fin nvec,vf k.val a*vf k.val b) +
        (∑ k:Fin nvec,vf k.val (afSwap a)*vf k.val (afSwap b))) :
    let σ:=qa 2 σNat
    let om (a b:Nat):Nat:=if a≤ b then omTri a b else omTri b a
    let q (a b:Nat):Int:=if a< nf∧b< nf then ov (om a b) else 0
    let act2:Equiv.Perm (Fin 2)→ Nat→ Nat:=fun τ a=>if τ 0=0 then a else afSwap a
    (∀ a b,q a b=q b a) ∧
    ((univ:Finset (Equiv.Perm (Fin 2))).filter (qz σ)={1,Equiv.swap 0 1}) ∧
    (∀ a≤ nf,∀ b≤ nf,
      q a b=∑ τ∈(univ:Finset (Equiv.Perm (Fin 2))).filter (qz σ),
        ∑ k:Fin nvec,vf k.val (act2 τ a)*vf k.val (act2 τ b)):=by
  intro σ om q act2
  have hq_sym:∀ a b,q a b=q b a:=by
    intro a b;simp only[q,om];by_cases ha:a< nf <;> by_cases hb:b< nf
    · simp only[ha,hb,and_self,↓reduceIte]
      by_cases hle:a≤ b
      · by_cases hba:b≤ a
        · have hab:a=b:=by omega
          rw[hab]
        · simp[hle,hba]
      · have hba:b≤ a:=by omega
        simp[hle,hba]
    · simp[ha,hb]
    · simp[ha,hb]
    · simp[ha,hb]
  have hAut2:(univ:Finset (Equiv.Perm (Fin 2))).filter (qz σ)={1,Equiv.swap 0 1}:=by
    ext τ;simp only[mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    have hτ_cases:τ=1∨τ=Equiv.swap 0 1:=by
      by_cases h0:τ 0=0
      · left;ext i;fin_cases i
        · simp[h0]
        · have hne:τ 1≠τ 0:=fun h=>absurd (τ.injective h) (by decide)
          rw[h0] at hne;have hv:=(τ 1).isLt;have hv0:(τ 1).val≠0:=fun h=>hne (Fin.ext h)
          change (τ 1).val=1;omega
      · right
        have h01:τ 0=1:=by have hv:=(τ 0).isLt;have hv0:(τ 0).val≠0:=fun h=>h0 (Fin.ext h);exact Fin.ext (by omega)
        have h10:τ 1=0:=by
          have hne:τ 1≠τ 0:=fun h=>absurd (τ.injective h) (by decide)
          rw[h01] at hne;have hv:=(τ 1).isLt;have hv1:(τ 1).val≠1:=fun h=>hne (Fin.ext h)
          exact Fin.ext (by omega)
        ext i;fin_cases i <;> simp[h01,h10]
    constructor
    · intro _;exact hτ_cases
    · rintro (rfl | rfl)
      · intro i j;rfl
      · intro i j;fin_cases i <;> fin_cases j <;> simp[σ.adj_comm]
  have h1neSwap:(1:Equiv.Perm (Fin 2))≠Equiv.swap 0 1:=fun h=>by
    have:=congrArg (fun p:Equiv.Perm (Fin 2)=>p 0) h;simp at this
  have hsym_om:∀ u v,om u v=om v u:=fun u v=>by
    simp only[om]
    by_cases h1:u≤ v <;> by_cases h2:v≤ u
    · have huv:u=v:=by omega
      rw[huv]
    · simp[h1,h2]
    · simp[h1,h2]
    · omega
  refine ⟨hq_sym,hAut2,?_⟩
  intro a ha b hb
  by_cases ha':a< nf
  · by_cases hb':b< nf
    · simp only[q,ha',hb',and_self,↓reduceIte]
      have hres:=xZ σ (fun x y=>∑ k:Fin nvec,vf k.val x*vf k.val y)
        (fun x y=>sum_congr rfl fun _ _=>mul_comm _ _)
        act2
        (fun τ ρ _ _ x hx=>by
          by_cases hτ:τ 0=0 <;> by_cases hρ:ρ 0=0
          · have h1:(ρ*τ) 0=0:=by simp[Equiv.Perm.mul_apply,hτ,hρ]
            simp[act2,hτ,hρ,h1]
          · have hρ1:ρ 0=1:=by have:=(ρ 0).isLt;have:(ρ 0).val≠0:=fun h=>hρ (Fin.ext h);exact Fin.ext (by omega)
            simp[act2,hτ,hρ1]
          · have hτ1:τ 0=1:=by have:=(τ 0).isLt;have:(τ 0).val≠0:=fun h=>hτ (Fin.ext h);exact Fin.ext (by omega)
            have hρ1:ρ 1=1:=by
              have hne:ρ 1≠ρ 0:=fun h=>absurd (ρ.injective h) (by decide)
              rw[hρ] at hne;have:=(ρ 1).isLt;have:(ρ 1).val≠0:=fun h=>hne (Fin.ext h);exact Fin.ext (by omega)
            simp[act2,hρ,hτ1,hρ1]
          · have hτ1:τ 0=1:=by have:=(τ 0).isLt;have:(τ 0).val≠0:=fun h=>hτ (Fin.ext h);exact Fin.ext (by omega)
            have hρ0:ρ 0=1:=by have:=(ρ 0).isLt;have:(ρ 0).val≠0:=fun h=>hρ (Fin.ext h);exact Fin.ext (by omega)
            have hρ1:ρ 1=0:=by
              have hne:ρ 1≠ρ 0:=fun h=>absurd (ρ.injective h) (by decide)
              rw[hρ0] at hne;have:=(ρ 1).isLt;have:(ρ 1).val≠1:=fun h=>hne (Fin.ext h);exact Fin.ext (by omega)
            simp[act2,hρ,hτ1,hρ1,h_af_inv x hx])
        (fun τ _ x hx=>by unfold act2;split_ifs;exact hx;exact h_af_lt x hx)
        om hsym_om
        (fun τ _ x hx y hy=>by
          unfold act2;split_ifs
          · rfl
          · by_cases hle:x≤ y
            · simpa [om,hle] using h_om_swap x hx y hy hle
            · have hle':y≤ x:=by omega
              have hsw:=h_om_swap y hy x hx hle'
              rw[hsym_om (afSwap x) (afSwap y),hsym_om x y];simpa [om,hle'] using hsw)
        ov
        (fun x hx y hy hxy hmin=>by
          have hsw_aut:qz σ (Equiv.swap 0 1):=by
            have:Equiv.swap (0:Fin 2) 1∈(univ:Finset (Equiv.Perm (Fin 2))).filter (qz σ):=by
              rw[hAut2];simp
            exact (mem_filter.1 this).2
          have hm:=hmin (Equiv.swap 0 1) hsw_aut
          simp only[act2,Equiv.swap_apply_left,show (1:Fin 2)≠0 by decide,↓reduceIte] at hm
          rw[hAut2,sum_pair h1neSwap]
          simp only[om,hxy,↓reduceIte,act2,Equiv.Perm.one_apply,Equiv.swap_apply_left,
            show (1:Fin 2)≠0 by decide]
          exact h_ov_min x hx y hy hxy hm)
        a ha' b hb'
      exact hres
    · have hbeq:b=nf:=by omega
      rw[hbeq]
      simp only[q,lt_irrefl,and_false,↓reduceIte]
      symm;refine sum_eq_zero fun τ _=>sum_eq_zero fun k _=>?_
      have hactb:act2 τ nf=nf:=by unfold act2;split_ifs <;> simp[h_af_sent]
      rw[hactb,h_vf_sent k.val k.isLt,mul_zero]
  · have haeq:a=nf:=by omega
    rw[haeq]
    simp only[q,lt_irrefl,false_and,↓reduceIte]
    symm;refine sum_eq_zero fun τ _=>sum_eq_zero fun k _=>?_
    have hacta:act2 τ nf=nf:=by unfold act2;split_ifs <;> simp[h_af_sent]
    rw[hacta,h_vf_sent k.val k.isLt,zero_mul]
lemma xn (M:Nat) (fk2Tab:Nat→ Nat) (qN:Nat→ Nat→ Nat) (q:Nat→ Nat→ Int)
    (hqN_sym:∀ a b,qN a b=qN b a)
    (hqN_sub:∀ a b,(qN a b:Int)-(M:Int)=q a b)
    {g:Nat} (hsym:qd 8 g=true)
    (u v r0 r1 r2 r3 r4 r5:Fin 8) (huv:u≠v)
    (hcompl_t:({u,v}:Finset (Fin 8))ᶜ={r0,r1,r2,r3,r4,r5})
    (hnd6:([r0.val,r1.val,r2.val,r3.val,r4.val,r5.val]:List Nat).Nodup) :
    let G:=qa 8 g
    let rT:Fin 2↪Fin 8:=⟨fun i=>if i=0 then u else v,fun a b hab=>by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab huv | exact absurd hab.symm huv⟩
    let fc (x y z:Nat):Nat:=fk2Tab (xA g u.val v.val x y z)
    (∑ p∈({u,v}:Finset (Fin 8))ᶜ.powersetCard 3 ×ˢ ({u,v}:Finset (Fin 8))ᶜ.powersetCard 3,
      ql 3 (p.1∩p.2).card*q (fk2Tab (qD G rT p.1)) (fk2Tab (qD G rT p.2))) =
    ve qN M
      (fc r0.val r1.val r2.val) (fc r0.val r1.val r3.val) (fc r0.val r1.val r4.val) (fc r0.val r1.val r5.val)
      (fc r0.val r2.val r3.val) (fc r0.val r2.val r4.val) (fc r0.val r2.val r5.val) (fc r0.val r3.val r4.val)
      (fc r0.val r3.val r5.val) (fc r0.val r4.val r5.val) (fc r1.val r2.val r3.val) (fc r1.val r2.val r4.val)
      (fc r1.val r2.val r5.val) (fc r1.val r3.val r4.val) (fc r1.val r3.val r5.val) (fc r1.val r4.val r5.val)
      (fc r2.val r3.val r4.val) (fc r2.val r3.val r5.val) (fc r2.val r4.val r5.val) (fc r3.val r4.val r5.val):=by
  intro G rT fc
  let rem:Fin 6↪Fin 8:=⟨x2 r0 r1 r2 r3 r4 r5,yR hnd6⟩
  have hrem_img:Finset.univ.image rem=({u,v}:Finset (Fin 8))ᶜ:=by
    rw[hcompl_t];ext x;simp only[mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp[rem,x2]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩
  rw[jn rem ({u,v}:Finset (Fin 8)) hrem_img
    (fun A B=>ql 3 (A∩B).card*q (fk2Tab (qD G rT A)) (fk2Tab (qD G rT B))),Finset.sum_product]
  have htr:=xY
  have hlen3:qe.length=20:=by decide
  have htr_ne:=htr.2.2;simp only[List.all_eq_true,Bool.and_eq_true,bne_iff_ne] at htr_ne
  have h1:∀ f:Finset (Fin 6)→ ℤ,
      (∑ A∈(univ:Finset (Fin 6)).powersetCard 3,f A) =
      ∑ i:Fin 20,let a:=qe[i.val]!;f {a.1,a.2.1,a.2.2}:=fun f=>by
    rw[qs qe (fun p=>({p.1,p.2.1,p.2.2}:Finset (Fin 6))) _ f htr.1 htr.2.1,Fin.sum_univ_def]
    apply congrArg List.sum;refine List.ext_getElem (by simp[hlen3]) fun i h1 h2=>?_
    have hi:i<20:=by simp[hlen3] at h1;exact h1
    simp only[List.getElem_map,List.getElem_finRange,Fin.val_cast]
    rw[getElem!_pos qe i (by omega)]
  rw[h1];simp_rw[h1]
  let f20:Fin 20→ Nat:=fun i=>let a:=qe[i.val]!;fc (rem a.1).val (rem a.2.1).val (rem a.2.2).val
  have hfk_eq:∀ i:Fin 20,fk2Tab (qD G rT (({qe[i.val]!.1,qe[i.val]!.2.1,qe[i.val]!.2.2}:Finset (Fin 6)).image rem))=f20 i:=by
    intro i
    have hmem:qe[i.val]!∈ qe:=by rw[getElem!_pos qe i.val (by omega)];exact List.getElem_mem (by omega)
    have hne:=htr_ne _ hmem
    have himg3:({qe[i.val]!.1,qe[i.val]!.2.1,qe[i.val]!.2.2}:Finset (Fin 6)).image rem =
        {rem qe[i.val]!.1,rem qe[i.val]!.2.1,rem qe[i.val]!.2.2}:=by
      simp[Finset.image_insert,Finset.image_singleton]
    rw[himg3,jx hsym rT (fun h=>hne.1.1 (rem.injective h))
      (fun h=>hne.1.2 (rem.injective h)) (fun h=>hne.2 (rem.injective h))];rfl
  have hcard_inter:∀ i j:Fin 20,
      ((({qe[i.val]!.1,qe[i.val]!.2.1,qe[i.val]!.2.2}:Finset (Fin 6)).image rem) ∩
       (({qe[j.val]!.1,qe[j.val]!.2.1,qe[j.val]!.2.2}:Finset (Fin 6)).image rem)).card =
      (({qe[i.val]!.1,qe[i.val]!.2.1,qe[i.val]!.2.2}:Finset (Fin 6)) ∩
       {qe[j.val]!.1,qe[j.val]!.2.1,qe[j.val]!.2.2}).card:=fun i j=>by
    rw[← Finset.image_inter _ _ rem.injective,card_image_of_injective _ rem.injective]
  have hrew:(∑ i:Fin 20,∑ j:Fin 20,
      ql 3 ((({qe[i.val]!.1,qe[i.val]!.2.1,qe[i.val]!.2.2}:Finset (Fin 6)).image rem) ∩
        (({qe[j.val]!.1,qe[j.val]!.2.1,qe[j.val]!.2.2}:Finset (Fin 6)).image rem)).card *
        q (fk2Tab (qD G rT (({qe[i.val]!.1,qe[i.val]!.2.1,qe[i.val]!.2.2}:Finset (Fin 6)).image rem)))
          (fk2Tab (qD G rT (({qe[j.val]!.1,qe[j.val]!.2.1,qe[j.val]!.2.2}:Finset (Fin 6)).image rem)))) =
      ∑ i:Fin 20,∑ j:Fin 20,
        ql 3 (({qe[i.val]!.1,qe[i.val]!.2.1,qe[i.val]!.2.2}:Finset (Fin 6)) ∩
          {qe[j.val]!.1,qe[j.val]!.2.1,qe[j.val]!.2.2}).card*((qN (f20 i) (f20 j):Int)-(M:Int)) :=
    sum_congr rfl fun i _=>sum_congr rfl fun j _=>by rw[hcard_inter i j,hfk_eq i,hfk_eq j,←hqN_sub]
  rw[hrew,kE qN M hqN_sym f20];rfl
lemma jW (σNat nf nvec M:Nat) (hsymσ:qd 2 σNat=true)
    (fk2Tab:Nat→ Nat) (vf:Nat→ Nat→ Int) (afSwap:Nat→ Nat) (qN:Nat→ Nat→ Nat)
    (h_fk_lt:∀ fk<1728,fk2Tab fk≤ nf)
    (h_vf_sent:∀ k< nvec,vf k nf=0)
    (h_af_lt:∀ a< nf,afSwap a< nf) (h_af_sent:afSwap nf=nf)
    (h_af_inv:∀ a< nf,afSwap (afSwap a)=a)
    (h_fk_aut:∀ t0<12,∀ t1<12,∀ t2<12,t0≤ t1→ t1≤ t2 →
      fk2Tab (zV (Equiv.swap 0 1) ((t0*12+t1)*12+t2)) =
        afSwap (fk2Tab ((t0*12+t1)*12+t2)))
    (hqN_sym:∀ a b,qN a b=qN b a)
    (hqN_sent:∀ a≤ nf,∀ b≤ nf,¬ (a< nf∧b< nf)→ qN a b=M)
    (h_om_swap:∀ a< nf,∀ b< nf,a≤ b →
      (if afSwap a≤ afSwap b then qN (afSwap a) (afSwap b) else qN (afSwap b) (afSwap a))=qN a b)
    (h_ov_min:∀ a< nf,∀ b< nf,a≤ b →
      zn (a,b)≤ zn (qR (afSwap a) (afSwap b)) →
      (qN a b:Int)-(M:Int)=(∑ k:Fin nvec,vf k.val a*vf k.val b) +
        (∑ k:Fin nvec,vf k.val (afSwap a)*vf k.val (afSwap b)))
    {g:Nat} (hsym:qd 8 g=true) :
    (∑ k:Fin nvec,∑ π:Equiv.Perm (Fin 8),
      qv (s:=2) (d:=3) rfl (qa 2 σNat)
        (fun G S=>vf k.val (fk2Tab (qD G (Fin.castLEEmb (by decide)) S))) ((qa 8 g).comap π)) =
      qr (qP (qc σNat 0 1) fk2Tab qN M g) qI 0:=by
  let ov:Nat→ Int:=fun x=>(x:Int)-(M:Int)
  let om (a b:Nat):Nat:=if a≤ b then qN a b else qN b a
  let q (a b:Nat):Int:=if a< nf∧b< nf then ov (om a b) else 0
  have hom_eq:∀ a b,om a b=qN a b:=fun a b=>by
    dsimp only[om]
    split_ifs
    · rfl
    · exact hqN_sym b a
  have hq_eq_qN:∀ a≤ nf,∀ b≤ nf,q a b=(qN a b:Int)-(M:Int):=fun a ha b hb=>by
    dsimp only[q,ov]
    by_cases h:a< nf∧b< nf
    · rw[if_pos h,hom_eq]
    · rw[if_neg h,hqN_sent a ha b hb h,sub_self]
  set G:=qa 8 g
  set σ:=qa 2 σNat
  let act2:Equiv.Perm (Fin 2)→ Nat→ Nat:=fun τ a=>if τ 0=0 then a else afSwap a
  obtain ⟨_,hAut2,hq_aut⟩:=yt σNat nf nvec vf afSwap qN ov h_vf_sent h_af_lt h_af_sent h_af_inv h_om_swap h_ov_min
  have hstep:∀ k:Fin nvec,
      (∑ π:Equiv.Perm (Fin 8),qv (s:=2) (d:=3) rfl σ
        (fun G' S=>vf k.val (fk2Tab (qD G' (Fin.castLEEmb (by decide)) S))) (G.comap π)) =
      ∑ r∈(univ:Finset (Fin 2↪Fin 8)).filter (fun r=>∀ i j:Fin 2,G.Adj (r i) (r j)↔σ.Adj i j),
        ∑ p∈(univ.image r)ᶜ.powersetCard 3 ×ˢ (univ.image r)ᶜ.powersetCard 3,
          ql 3 (p.1∩p.2).card*(vf k.val (fk2Tab (qD G r p.1))*vf k.val (fk2Tab (qD G r p.2))):=by
    intro k
    exact jC (s:=2) (d:=3) rfl G σ
      (fun G' S=>vf k.val (fk2Tab (qD G' (Fin.castLEEmb (by decide)) S)))
      (fun r S=>vf k.val (fk2Tab (qD G r S)))
      (fun g' S _=>by rw[xQ])
  simp_rw[hstep]
  rw[Finset.sum_comm]
  let embOfSub2:Finset (Fin 8)→ Option (Fin 2↪Fin 8):=fun S =>
    if h:∃ u v:Fin 8,u≠v∧S={u,v}∧(G.Adj u v↔σ.Adj 0 1) then
      let u:=h.choose;let v:=h.choose_spec.choose
      some ⟨fun i=>if i=0 then u else v,fun a b hab=>by
        have huv:u≠v:=h.choose_spec.choose_spec.1
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab huv
        · exact absurd hab.symm huv
        · rfl⟩
    else none
  have h_some2:∀ S∈(univ:Finset (Fin 8)).powersetCard 2,∀ r0:Fin 2↪Fin 8,
      embOfSub2 S=some r0 →
        Finset.univ.image r0=S∧∀ i j:Fin 2,G.Adj (r0 i) (r0 j)↔σ.Adj i j:=by
    intro S _ r0 hr0
    by_cases h:∃ u v:Fin 8,u≠v∧S={u,v}∧(G.Adj u v↔σ.Adj 0 1)
    · simp only[embOfSub2,h,↓reduceDIte,Option.some.injEq] at hr0;subst hr0
      obtain ⟨huv,hS,hadj⟩:=h.choose_spec.choose_spec
      refine ⟨?_,?_⟩
      · have hEq:Finset.univ.image (⟨fun i:Fin 2=>if i=0 then h.choose else h.choose_spec.choose,
            by intro a b hab;fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab huv | exact absurd hab.symm huv⟩:Fin 2↪Fin 8) =
            {h.choose,h.choose_spec.choose}:=by
          ext x;simp only[mem_image,mem_univ,true_and,mem_insert,mem_singleton]
          constructor
          · rintro ⟨i,rfl⟩;fin_cases i <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0,by simp⟩
            · exact ⟨1,by simp⟩
        exact hEq.trans hS.symm
      · intro i j;fin_cases i <;> fin_cases j
        · simp[SimpleGraph.irrefl]
        · exact hadj
        · change G.Adj h.choose_spec.choose h.choose↔σ.Adj 1 0
          exact (G.adj_comm _ _).trans (hadj.trans (σ.adj_comm _ _))
        · simp[SimpleGraph.irrefl]
    · simp[embOfSub2,h] at hr0
  have h_none2:∀ S∈(univ:Finset (Fin 8)).powersetCard 2,embOfSub2 S=none →
      ¬ ∃ r:Fin 2↪Fin 8,Finset.univ.image r=S∧∀ i j:Fin 2,G.Adj (r i) (r j)↔σ.Adj i j:=by
    intro S _ hno ⟨r,hrS,hrAdj⟩
    have hex:∃ u v:Fin 8,u≠v∧S={u,v}∧(G.Adj u v↔σ.Adj 0 1):=by
      refine ⟨r 0,r 1,fun heq=>absurd (r.injective heq) (by decide),?_,hrAdj 0 1⟩
      rw[← hrS];ext x;simp only[mem_image,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro ⟨i,rfl⟩;fin_cases i <;> simp
      · rintro (rfl | rfl);exact ⟨0,rfl⟩;exact ⟨1,rfl⟩
    simp[embOfSub2,hex] at hno
  rw[zh G σ _ embOfSub2 h_some2 h_none2]
  have hsub2:=xt
  rw[qs qI (fun t=>({t.1,t.2.1}:Finset (Fin 8))) _ _ hsub2.1 hsub2.2.1]
  rw[qO,zero_add]
  congr 1
  refine List.map_congr_left fun t ht=>?_
  have hok_t:=(List.all_eq_true.1 hsub2.2.2 t ht)
  simp only[Bool.and_eq_true,beq_iff_eq] at hok_t
  obtain ⟨hcompl_t,hnd_t⟩:=hok_t
  have hnd8:([t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.1.val,t.2.2.2.2.1.val,t.2.2.2.2.2.1.val,
      t.2.2.2.2.2.2.1.val,t.2.2.2.2.2.2.2.val]:List Nat).Nodup:=of_decide_eq_true hnd_t
  have huv:t.1≠t.2.1:=by
    intro h;simp only[List.nodup_cons,List.mem_cons] at hnd8;exact hnd8.1 (Or.inl (congrArg Fin.val h))
  unfold qP;dsimp only
  by_cases hadj:qc g t.1.val t.2.1.val=qc σNat 0 1
  · have hiff:G.Adj t.1 t.2.1↔σ.Adj 0 1:=by
      rw[qi hsym,qi hsymσ];simp[hadj]
    have hex:∃ u v:Fin 8,u≠v∧({t.1,t.2.1}:Finset (Fin 8))={u,v}∧(G.Adj u v↔σ.Adj 0 1) :=
      ⟨t.1,t.2.1,huv,rfl,hiff⟩
    have hemb_some:∃ r0:Fin 2↪Fin 8,embOfSub2 {t.1,t.2.1}=some r0:=by
      unfold embOfSub2;simp only[hex,↓reduceDIte];exact ⟨_,rfl⟩
    obtain ⟨r0,hr0⟩:=hemb_some
    obtain ⟨hr0S,hr0Adj⟩:=h_some2 {t.1,t.2.1} (by rw[← hsub2.2.1];exact List.mem_toFinset.2 (List.mem_map.2 ⟨t,ht,rfl⟩)) r0 hr0
    simp only[hr0,bne_iff_ne,ne_eq,hadj,not_true_eq_false,↓reduceIte]
    let rT:Fin 2↪Fin 8:=⟨fun i=>if i=0 then t.1 else t.2.1,fun a b hab=>by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab huv
      · exact absurd hab.symm huv
      · rfl⟩
    have hrTS:Finset.univ.image rT={t.1,t.2.1}:=by
      ext x;simp only[mem_image,mem_univ,true_and,mem_insert,mem_singleton,rT]
      exact ⟨fun ⟨i,hi⟩=>by fin_cases i <;> [exact Or.inl hi.symm;exact Or.inr hi.symm],
        fun hx=>by rcases hx with rfl | rfl;exact ⟨0,rfl⟩;exact ⟨1,rfl⟩⟩
    have hshift:(∑ τ∈(univ:Finset (Equiv.Perm (Fin 2))).filter (qz σ),
        ∑ k:Fin nvec,∑ p∈(univ.image (τ.toEmbedding.trans r0))ᶜ.powersetCard 3 ×ˢ
            (univ.image (τ.toEmbedding.trans r0))ᶜ.powersetCard 3,
          ql 3 (p.1∩p.2).card*(vf k.val (fk2Tab (qD G (τ.toEmbedding.trans r0) p.1)) *
            vf k.val (fk2Tab (qD G (τ.toEmbedding.trans r0) p.2)))) =
      ∑ p∈({t.1,t.2.1}:Finset (Fin 8))ᶜ.powersetCard 3 ×ˢ ({t.1,t.2.1}:Finset (Fin 8))ᶜ.powersetCard 3,
        ql 3 (p.1∩p.2).card*q (fk2Tab (qD G rT p.1)) (fk2Tab (qD G rT p.2)):=by
      have himg_τ:∀ τ:Equiv.Perm (Fin 2),Finset.univ.image (τ.toEmbedding.trans r0)={t.1,t.2.1}:=by
        intro τ;rw[← hr0S];ext x;simp only[mem_image,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
        exact ⟨fun ⟨i,hi⟩=>⟨τ i,hi⟩,fun ⟨j,hj⟩=>⟨τ.symm j,by simpa using hj⟩⟩
      have hswap_r:∃ ρ:Equiv.Perm (Fin 2),qz σ ρ∧ρ.toEmbedding.trans rT=r0:=by
        have h0m:r0 0∈({t.1,t.2.1}:Finset (Fin 8)):=hr0S ▸ mem_image_of_mem r0 (mem_univ 0)
        have h1m:r0 1∈({t.1,t.2.1}:Finset (Fin 8)):=hr0S ▸ mem_image_of_mem r0 (mem_univ 1)
        have h01:r0 0≠r0 1:=fun h=>absurd (r0.injective h) (by decide)
        simp only[mem_insert,mem_singleton] at h0m h1m
        rcases h0m with h0m | h0m
        · have h1m':r0 1=t.2.1:=by rcases h1m with h1m | h1m;exact absurd (h0m.trans h1m.symm) h01;exact h1m
          refine ⟨1,fun _ _=>Iff.rfl,?_⟩
          apply DFunLike.ext;intro i;fin_cases i
          · exact h0m.symm
          · exact h1m'.symm
        · have h1m':r0 1=t.1:=by rcases h1m with h1m | h1m;exact h1m;exact absurd (h0m.trans h1m.symm) h01
          refine ⟨Equiv.swap 0 1,?_,?_⟩
          · have:Equiv.swap (0:Fin 2) 1∈(univ:Finset (Equiv.Perm (Fin 2))).filter (qz σ):=by rw[hAut2];simp
            exact (mem_filter.1 this).2
          · apply DFunLike.ext;intro i;fin_cases i
            · exact h0m.symm
            · exact h1m'.symm
      obtain ⟨ρ,hρ,hρeq⟩:=hswap_r
      simp_rw[himg_τ]
      have hreidx:(∑ τ∈(univ:Finset (Equiv.Perm (Fin 2))).filter (qz σ),
          ∑ k:Fin nvec,∑ p∈({t.1,t.2.1}:Finset (Fin 8))ᶜ.powersetCard 3 ×ˢ ({t.1,t.2.1}:Finset (Fin 8))ᶜ.powersetCard 3,
            ql 3 (p.1∩p.2).card*(vf k.val (fk2Tab (qD G (τ.toEmbedding.trans r0) p.1)) *
              vf k.val (fk2Tab (qD G (τ.toEmbedding.trans r0) p.2)))) =
        ∑ τ∈(univ:Finset (Equiv.Perm (Fin 2))).filter (qz σ),
          ∑ k:Fin nvec,∑ p∈({t.1,t.2.1}:Finset (Fin 8))ᶜ.powersetCard 3 ×ˢ ({t.1,t.2.1}:Finset (Fin 8))ᶜ.powersetCard 3,
            ql 3 (p.1∩p.2).card*(vf k.val (fk2Tab (qD G (τ.toEmbedding.trans rT) p.1)) *
              vf k.val (fk2Tab (qD G (τ.toEmbedding.trans rT) p.2))):=by
        refine Finset.sum_nbij' (fun τ=>ρ*τ) (fun τ=>ρ⁻¹*τ) ?_ ?_ ?_ ?_ ?_
        · intro τ hτ;exact mem_filter.2 ⟨mem_univ _,zL hρ (mem_filter.1 hτ).2⟩
        · intro τ hτ;exact mem_filter.2 ⟨mem_univ _,zL (vn hρ) (mem_filter.1 hτ).2⟩
        · intro τ _;simp
        · intro τ _;simp
        · intro τ _;have hcomp:(ρ*τ).toEmbedding.trans rT=τ.toEmbedding.trans r0:=by
            ext i;simp only[Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.Perm.mul_apply,←hρeq]
          rw[hcomp]
      rw[hreidx]
      simp_rw[Finset.sum_comm (s:=(univ:Finset (Fin nvec)))]
      rw[Finset.sum_comm]
      refine sum_congr rfl fun p hp=>?_
      have hc1:p.1.card=3:=(mem_powersetCard.1 (mem_product.1 hp).1).2
      have hc2:p.2.card=3:=(mem_powersetCard.1 (mem_product.1 hp).2).2
      have hfk_bound:∀ A:Finset (Fin 8),A.card=3 →
          qD G rT A<1728∧∀ τ:Equiv.Perm (Fin 2),
            fk2Tab (qD G (τ.toEmbedding.trans rT) A)=act2 τ (fk2Tab (qD G rT A)):=by
        intro A hAc
        rcases Finset.card_eq_three.1 hAc with ⟨x,y,z,hxy,hxz,hyz,rfl⟩
        have hlt_c:∀ w∈({x,y,z}:Finset (Fin 8)),
            ((if G.Adj w (rT 0) then 1 else 0)+2*(if G.Adj w (rT 1) then 1 else 0))*3 +
              (∑ v∈({x,y,z}:Finset (Fin 8)),if G.Adj w v then 1 else 0)<12:=by
          intro w hw
          have hadd:=Finset.add_sum_erase ({x,y,z}:Finset (Fin 8)) (fun v=>if G.Adj w v then 1 else 0) hw
          have h0:(if G.Adj w w then 1 else 0)=0:=by simp[SimpleGraph.irrefl]
          have hle2:(∑ v∈({x,y,z}:Finset (Fin 8)).erase w,if G.Adj w v then 1 else 0)≤2:=by
            calc _≤ ∑ _∈({x,y,z}:Finset (Fin 8)).erase w,1:=sum_le_sum fun _ _=>by split_ifs <;> omega
              _=(({x,y,z}:Finset (Fin 8)).erase w).card:=by simp
              _=2:=by rw[card_erase_of_mem hw,hAc]
          split_ifs <;> omega
        have hcx:=hlt_c x (by simp);have hcy:=hlt_c y (by simp);have hcz:=hlt_c z (by simp)
        rw[zW G rT hxy hxz hyz]
        set p3:=zj _ _ _
        have hps:=zk
          (((if G.Adj x (rT 0) then 1 else 0)+2*(if G.Adj x (rT 1) then 1 else 0))*3 +
            ∑ v∈({x,y,z}:Finset (Fin 8)),if G.Adj x v then 1 else 0)
          (((if G.Adj y (rT 0) then 1 else 0)+2*(if G.Adj y (rT 1) then 1 else 0))*3 +
            ∑ v∈({x,y,z}:Finset (Fin 8)),if G.Adj y v then 1 else 0)
          (((if G.Adj z (rT 0) then 1 else 0)+2*(if G.Adj z (rT 1) then 1 else 0))*3 +
            ∑ v∈({x,y,z}:Finset (Fin 8)),if G.Adj z v then 1 else 0)
        have hpw:([p3.1,p3.2.1,p3.2.2]:List Nat).Pairwise (·≤ ·):=by
          rw[← hps];exact Multiset.pairwise_sort _ _
        simp only[List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
          forall_eq_or_imp,forall_eq,List.Pairwise.nil,and_true] at hpw
        have hmem_p:∀ a,a∈([p3.1,p3.2.1,p3.2.2]:List Nat)→ a<12:=by
          intro a ha
          have h1:a∈(↑([p3.1,p3.2.1,p3.2.2]:List Nat):Multiset Nat):=ha
          rw[← hps,Multiset.sort_eq (r:=(·≤ ·))] at h1
          simp only[Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl <;> assumption
        have hp1:p3.1<12:=hmem_p p3.1 (by simp)
        have hp2:p3.2.1<12:=hmem_p p3.2.1 (by simp)
        have hp3:p3.2.2<12:=hmem_p p3.2.2 (by simp)
        refine ⟨by omega,fun τ=>?_⟩
        rw[wE G rT τ hAc,zW G rT hxy hxz hyz]
        by_cases h0:τ 0=0
        · simp only[zV,act2,h0,↓reduceIte];rfl
        · have hact:zV τ ((p3.1*12+p3.2.1)*12+p3.2.2) =
              zV (Equiv.swap 0 1) ((p3.1*12+p3.2.1)*12+p3.2.2):=by
            simp[zV,h0]
          rw[hact,h_fk_aut p3.1 hp1 p3.2.1 hp2 p3.2.2 hp3 hpw.1.1 hpw.2.1]
          simp[act2,h0]
      obtain ⟨h1lt,h1aut⟩:=hfk_bound p.1 hc1
      obtain ⟨h2lt,h2aut⟩:=hfk_bound p.2 hc2
      simp_rw[← mul_sum]
      congr 1
      rw[show q (fk2Tab (qD G rT p.1)) (fk2Tab (qD G rT p.2))=_ from
        hq_aut _ (h_fk_lt _ h1lt) _ (h_fk_lt _ h2lt)]
      refine sum_congr rfl fun τ _=>sum_congr rfl fun k _=>?_
      rw[h1aut τ,h2aut τ]
    rw[hshift]
    have hq_sub2:∀ p∈({t.1,t.2.1}:Finset (Fin 8))ᶜ.powersetCard 3 ×ˢ ({t.1,t.2.1}:Finset (Fin 8))ᶜ.powersetCard 3,
        q (fk2Tab (qD G rT p.1)) (fk2Tab (qD G rT p.2))=(qN (fk2Tab (qD G rT p.1)) (fk2Tab (qD G rT p.2)):Int)-(M:Int):=by
      intro p hp
      have hlt1:qD G rT p.1<1728:=by
        have hc:=(mem_powersetCard.1 (mem_product.1 hp).1).2
        rcases Finset.card_eq_three.1 hc with ⟨x,y,z,hxy,hxz,hyz,hp1⟩
        rw[hp1,jx hsym rT hxy hxz hyz];exact kJ ..
      have hlt2:qD G rT p.2<1728:=by
        have hc:=(mem_powersetCard.1 (mem_product.1 hp).2).2
        rcases Finset.card_eq_three.1 hc with ⟨x,y,z,hxy,hxz,hyz,hp2⟩
        rw[hp2,jx hsym rT hxy hxz hyz];exact kJ ..
      exact hq_eq_qN _ (h_fk_lt _ hlt1) _ (h_fk_lt _ hlt2)
    rw[sum_congr rfl fun p hp=>by rw[hq_sub2 p hp]]
    exact xn M fk2Tab qN (fun a b=>(qN a b:Int)-(M:Int)) hqN_sym (fun _ _=>rfl) hsym
      t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2
      huv hcompl_t (List.nodup_cons.1 (List.nodup_cons.1 hnd8).2).2
  · have hno:embOfSub2 {t.1,t.2.1}=none:=by
      unfold embOfSub2;split_ifs with h
      · exfalso;obtain ⟨u,v,huv',hS,hiff⟩:=h
        have hpair:(u=t.1∧v=t.2.1)∨(u=t.2.1∧v=t.1):=by
          have hu:u∈({t.1,t.2.1}:Finset (Fin 8)):=hS ▸ mem_insert_self u {v}
          have hv:v∈({t.1,t.2.1}:Finset (Fin 8)):=hS ▸ mem_insert_of_mem (mem_singleton_self v)
          simp only[mem_insert,mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv'
          · exact Or.inl ⟨rfl,rfl⟩
          · exact Or.inr ⟨rfl,rfl⟩
          · exact absurd rfl huv'
        have hiff':G.Adj t.1 t.2.1↔σ.Adj 0 1:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact hiff
          · rwa[G.adj_comm] at hiff
        rw[qi hsym,qi hsymσ] at hiff'
        simp only[Fin.val_zero,Fin.val_one] at hiff'
        exact hadj (Bool.eq_iff_iff.2 hiff')
      · rfl
    simp only[hno,bne_iff_ne,ne_eq,hadj,not_false_eq_true,↓reduceIte]
def qZ (mask M:Nat) (vfCol:Nat→ Nat) (k f:Nat):Int :=
  Int.ofNat ((vfCol f/ mask^ k)%mask)- Int.ofNat M
def zM (u0 u1 u2 u3 u4 u5:Int):Int :=
  let s:=u0+u1+u2+u3+u4+u5
  76*s*s-68*(u0*u0+u1*u1+u2*u2+u3*u3+u4*u4+u5*u5) +
    2584*(u0*u5+u1*u4+u2*u3)
lemma xB (u:Finset (Fin 4)→ Int) :
    (∑ p∈(univ:Finset (Fin 4)).powersetCard 2 ×ˢ (univ:Finset (Fin 4)).powersetCard 2,
      ql 2 (p.1∩p.2).card*(u p.1*u p.2)) =
    zM (u {0,1}) (u {0,2}) (u {0,3}) (u {1,2}) (u {1,3}) (u {2,3}):=by
  have hp4:=yO
  rw[Finset.sum_product]
  have h1:∀ g:Finset (Fin 4)→ ℤ,
      (∑ A∈(univ:Finset (Fin 4)).powersetCard 2,g A) =
      g {0,1}+g {0,2}+g {0,3}+g {1,2}+g {1,3}+g {2,3}:=fun g=>by
    rw[qs jV (fun p=>({p.1,p.2}:Finset (Fin 4))) _ g hp4.1 hp4.2.1]
    simp only[jV,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero];ring
  rw[h1];simp_rw[h1]
  have hc00:ql 2 (({0,1}:Finset (Fin 4))∩{0,1}).card=8:=by decide
  have hc01:ql 2 (({0,1}:Finset (Fin 4))∩{0,2}).card=76:=by decide
  have hc02:ql 2 (({0,1}:Finset (Fin 4))∩{0,3}).card=76:=by decide
  have hc03:ql 2 (({0,1}:Finset (Fin 4))∩{1,2}).card=76:=by decide
  have hc04:ql 2 (({0,1}:Finset (Fin 4))∩{1,3}).card=76:=by decide
  have hc05:ql 2 (({0,1}:Finset (Fin 4))∩{2,3}).card=1368:=by decide
  have hc11:ql 2 (({0,2}:Finset (Fin 4))∩{0,2}).card=8:=by decide
  have hc12:ql 2 (({0,2}:Finset (Fin 4))∩{0,3}).card=76:=by decide
  have hc13:ql 2 (({0,2}:Finset (Fin 4))∩{1,2}).card=76:=by decide
  have hc14:ql 2 (({0,2}:Finset (Fin 4))∩{1,3}).card=1368:=by decide
  have hc15:ql 2 (({0,2}:Finset (Fin 4))∩{2,3}).card=76:=by decide
  have hc22:ql 2 (({0,3}:Finset (Fin 4))∩{0,3}).card=8:=by decide
  have hc23:ql 2 (({0,3}:Finset (Fin 4))∩{1,2}).card=1368:=by decide
  have hc24:ql 2 (({0,3}:Finset (Fin 4))∩{1,3}).card=76:=by decide
  have hc25:ql 2 (({0,3}:Finset (Fin 4))∩{2,3}).card=76:=by decide
  have hc33:ql 2 (({1,2}:Finset (Fin 4))∩{1,2}).card=8:=by decide
  have hc34:ql 2 (({1,2}:Finset (Fin 4))∩{1,3}).card=76:=by decide
  have hc35:ql 2 (({1,2}:Finset (Fin 4))∩{2,3}).card=76:=by decide
  have hc44:ql 2 (({1,3}:Finset (Fin 4))∩{1,3}).card=8:=by decide
  have hc45:ql 2 (({1,3}:Finset (Fin 4))∩{2,3}).card=76:=by decide
  have hc55:ql 2 (({2,3}:Finset (Fin 4))∩{2,3}).card=8:=by decide
  have hc10:ql 2 (({0,2}:Finset (Fin 4))∩{0,1}).card=76:=by decide
  have hc20:ql 2 (({0,3}:Finset (Fin 4))∩{0,1}).card=76:=by decide
  have hc21:ql 2 (({0,3}:Finset (Fin 4))∩{0,2}).card=76:=by decide
  have hc30:ql 2 (({1,2}:Finset (Fin 4))∩{0,1}).card=76:=by decide
  have hc31:ql 2 (({1,2}:Finset (Fin 4))∩{0,2}).card=76:=by decide
  have hc32:ql 2 (({1,2}:Finset (Fin 4))∩{0,3}).card=1368:=by decide
  have hc40:ql 2 (({1,3}:Finset (Fin 4))∩{0,1}).card=76:=by decide
  have hc41:ql 2 (({1,3}:Finset (Fin 4))∩{0,2}).card=1368:=by decide
  have hc42:ql 2 (({1,3}:Finset (Fin 4))∩{0,3}).card=76:=by decide
  have hc43:ql 2 (({1,3}:Finset (Fin 4))∩{1,2}).card=76:=by decide
  have hc50:ql 2 (({2,3}:Finset (Fin 4))∩{0,1}).card=1368:=by decide
  have hc51:ql 2 (({2,3}:Finset (Fin 4))∩{0,2}).card=76:=by decide
  have hc52:ql 2 (({2,3}:Finset (Fin 4))∩{0,3}).card=76:=by decide
  have hc53:ql 2 (({2,3}:Finset (Fin 4))∩{1,2}).card=76:=by decide
  have hc54:ql 2 (({2,3}:Finset (Fin 4))∩{1,3}).card=76:=by decide
  rw[hc00,hc01,hc02,hc03,hc04,hc05,hc10,hc11,hc12,hc13,hc14,hc15,
      hc20,hc21,hc22,hc23,hc24,hc25,hc30,hc31,hc32,hc33,hc34,hc35,
      hc40,hc41,hc42,hc43,hc44,hc45,hc50,hc51,hc52,hc53,hc54,hc55]
  unfold zM;ring
def zN (mask M:Nat) :
    Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Int
  | 0,_,_,_,_,_,_,accP,accN=>(accP:Int)-(accN:Int)
  | k'+1,w0,w1,w2,w3,w4,w5,accP,accN =>
    qb (w0%mask) fun a0=>qb (w1%mask) fun a1 =>
    qb (w2%mask) fun a2=>qb (w3%mask) fun a3 =>
    qb (w4%mask) fun a4=>qb (w5%mask) fun a5 =>
    qb (a0+a1+a2+a3+a4+a5) fun s =>
    qb (accP+76*s*s+2584*(a0*a5+a1*a4+a2*a3)+10080*M*M) fun accP' =>
    qb (accN+68*(a0*a0+a1*a1+a2*a2+a3*a3+a4*a4+a5*a5)+3360*M*s) fun accN' =>
    qb (w0/ mask) fun w0'=>qb (w1/ mask) fun w1' =>
    qb (w2/ mask) fun w2'=>qb (w3/ mask) fun w3' =>
    qb (w4/ mask) fun w4'=>qb (w5/ mask) fun w5' =>
    zN mask M k' w0' w1' w2' w3' w4' w5' accP' accN'
lemma vg (mask M:Nat) (w0 w1 w2 w3 w4 w5:Nat) :
    ∀ k j accP accN,
      zN mask M k (w0/ mask^ j) (w1/ mask^ j) (w2/ mask^ j)
        (w3/ mask^ j) (w4/ mask^ j) (w5/ mask^ j) accP accN =
      (accP:Int)-(accN:Int)+∑ i∈ Finset.range k,zM
        (Int.ofNat ((w0/ mask^(j+i))%mask)- Int.ofNat M)
        (Int.ofNat ((w1/ mask^(j+i))%mask)- Int.ofNat M)
        (Int.ofNat ((w2/ mask^(j+i))%mask)- Int.ofNat M)
        (Int.ofNat ((w3/ mask^(j+i))%mask)- Int.ofNat M)
        (Int.ofNat ((w4/ mask^(j+i))%mask)- Int.ofNat M)
        (Int.ofNat ((w5/ mask^(j+i))%mask)- Int.ofNat M)
  | 0,_,accP,accN=>by simp[zN]
  | k'+1,j,accP,accN=>by
    unfold zN
    simp only[qk,Nat.div_div_eq_div_mul]
    simp_rw[← pow_succ]
    rw[vg mask M w0 w1 w2 w3 w4 w5 k' (j+1)]
    rw[Finset.sum_range_succ']
    have hsum:(∑ i∈ Finset.range k',zM
          (Int.ofNat ((w0/ mask^(j+1+i))%mask)- Int.ofNat M)
          (Int.ofNat ((w1/ mask^(j+1+i))%mask)- Int.ofNat M)
          (Int.ofNat ((w2/ mask^(j+1+i))%mask)- Int.ofNat M)
          (Int.ofNat ((w3/ mask^(j+1+i))%mask)- Int.ofNat M)
          (Int.ofNat ((w4/ mask^(j+1+i))%mask)- Int.ofNat M)
          (Int.ofNat ((w5/ mask^(j+1+i))%mask)- Int.ofNat M)) =
        ∑ i∈ Finset.range k',zM
          (Int.ofNat ((w0/ mask^(j+(i+1)))%mask)- Int.ofNat M)
          (Int.ofNat ((w1/ mask^(j+(i+1)))%mask)- Int.ofNat M)
          (Int.ofNat ((w2/ mask^(j+(i+1)))%mask)- Int.ofNat M)
          (Int.ofNat ((w3/ mask^(j+(i+1)))%mask)- Int.ofNat M)
          (Int.ofNat ((w4/ mask^(j+(i+1)))%mask)- Int.ofNat M)
          (Int.ofNat ((w5/ mask^(j+(i+1)))%mask)- Int.ofNat M) :=
      sum_congr rfl fun i _=>by rw[show j+1+i=j+(i+1) by omega]
    rw[hsum,Nat.add_zero]
    have hstep:∀ a0 a1 a2 a3 a4 a5:Nat,
        ((accP+76*(a0+a1+a2+a3+a4+a5)*(a0+a1+a2+a3+a4+a5) +
          2584*(a0*a5+a1*a4+a2*a3)+10080*M*M:Nat):Int) -
        ((accN+68*(a0*a0+a1*a1+a2*a2+a3*a3+a4*a4+a5*a5) +
          3360*M*(a0+a1+a2+a3+a4+a5):Nat):Int) =
        (accP:Int)-(accN:Int)+zM
          (Int.ofNat a0- Int.ofNat M) (Int.ofNat a1- Int.ofNat M)
          (Int.ofNat a2- Int.ofNat M) (Int.ofNat a3- Int.ofNat M)
          (Int.ofNat a4- Int.ofNat M) (Int.ofNat a5- Int.ofNat M):=by
      intro a0 a1 a2 a3 a4 a5;unfold zM;push_cast;simp only[Int.ofNat_eq_natCast];ring
    rw[hstep];ring
lemma yu (mask M:Nat) (vfCol:Nat→ Nat) (nvec f0 f1 f2 f3 f4 f5:Nat) :
    zN mask M nvec (vfCol f0) (vfCol f1) (vfCol f2) (vfCol f3) (vfCol f4) (vfCol f5) 0 0 =
    ∑ k:Fin nvec,zM
      (qZ mask M vfCol k.val f0) (qZ mask M vfCol k.val f1)
      (qZ mask M vfCol k.val f2) (qZ mask M vfCol k.val f3)
      (qZ mask M vfCol k.val f4) (qZ mask M vfCol k.val f5):=by
  have h:=vg mask M (vfCol f0) (vfCol f1) (vfCol f2) (vfCol f3) (vfCol f4) (vfCol f5) nvec 0 0 0
  simp only[pow_zero,Nat.div_one,zero_add,Int.natCast_zero,sub_self] at h
  rw[h,←Fin.sum_univ_eq_sum_range];rfl
def zb (g e0 e1 e2 e3 u:Nat):Nat :=
  (if qc g u e0 then 1 else 0)+(if qc g u e1 then 2 else 0) +
  (if qc g u e2 then 4 else 0)+(if qc g u e3 then 8 else 0)
lemma yh (g e0 e1 e2 e3 u:Nat):zb g e0 e1 e2 e3 u<16:=by
  unfold zb;split_ifs <;> omega
def qw (ed m0 m1:Nat):Nat :=
  ed*256+(if m0≤ m1 then m0*16+m1 else m1*16+m0)
lemma x3 {g:Nat} (hsym:qd 8 g=true) (r:Fin 4↪Fin 8)
    {u v:Fin 8} (huv:u≠v) :
    qS (qa 8 g) r {u,v} =
      qw (if qc g u.val v.val then 1 else 0)
        (zb g (r 0).val (r 1).val (r 2).val (r 3).val u.val)
        (zb g (r 0).val (r 1).val (r 2).val (r 3).val v.val):=by
  rw[vc (qa 8 g) r huv]
  have hG:=fun x y:Fin 8=>qi hsym x y
  have hm:∀ w:Fin 8,(∑ i:Fin 4,if (qa 8 g).Adj w (r i) then 2^ i.val else 0) =
      zb g (r 0).val (r 1).val (r 2).val (r 3).val w.val:=fun w=>by
    rw[Fin.sum_univ_four];unfold zb;simp only[hG];rfl
  rw[hm u,hm v,hG u v]
  unfold qw
  by_cases hle:zb g (r 0).val (r 1).val (r 2).val (r 3).val u.val ≤
      zb g (r 0).val (r 1).val (r 2).val (r 3).val v.val
  · simp only[hle,↓reduceIte,min_eq_left hle,max_eq_right hle];split_ifs <;> ring
  · have hle':zb g (r 0).val (r 1).val (r 2).val (r 3).val v.val ≤
        zb g (r 0).val (r 1).val (r 2).val (r 3).val u.val:=le_of_not_ge hle
    simp only[hle,↓reduceIte,min_eq_right hle',max_eq_left hle'];split_ifs <;> ring
def xC (r0 r1 r2 r3:Fin 8) (i:Fin 4):Fin 8 :=
  match i.val with | 0=>r0 | 1=>r1 | 2=>r2 | _=>r3
lemma yS {r0 r1 r2 r3:Fin 8}
    (hnd:([r0.val,r1.val,r2.val,r3.val]:List Nat).Nodup) :
    Function.Injective (xC r0 r1 r2 r3):=by
  simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,not_false_eq_true,and_true] at hnd
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only[xC] at hij <;> try rfl
  all_goals
    exfalso
    exact absurd (congrArg Fin.val hij) (by tauto)
def q6 (a0 a1 a2 a3 i:Nat):Nat:=match i with | 0=>a0 | 1=>a1 | 2=>a2 | _=>a3
def qY (m i j:Nat):Bool :=
  if i==j then false
  else
    let a:=if i< j then i else j
    let b:=if i< j then j else i
    let bit:=match a,b with
      | 0,1=>0 | 0,2=>1 | 0,3=>2 | 1,2=>3 | 1,3=>4 | _,_=>5
    (m/ Nat.pow 2 bit)%2==1
lemma yv (b01 b02 b03 b12 b13 b23:Bool) :
    let m:=(if b01 then 1 else 0)+(if b02 then 2 else 0)+(if b03 then 4 else 0) +
             (if b12 then 8 else 0)+(if b13 then 16 else 0)+(if b23 then 32 else 0)
    qY m 0 1=b01∧qY m 0 2=b02∧qY m 0 3=b03 ∧
    qY m 1 2=b12∧qY m 1 3=b13∧qY m 2 3=b23 ∧
    qY m 1 0=b01∧qY m 2 0=b02∧qY m 3 0=b03 ∧
    qY m 2 1=b12∧qY m 3 1=b13∧qY m 3 2=b23 ∧
    qY m 0 0=false∧qY m 1 1=false∧qY m 2 2=false∧qY m 3 3=false:=by
  cases b01 <;> cases b02 <;> cases b03 <;> cases b12 <;> cases b13 <;> cases b23 <;> decide
def zO (σ m pCode:Nat):Bool :=
  (List.range 4).all fun i=>(List.range 4).all fun j =>
    qY m (qg pCode i) (qg pCode j)==qc σ i j
def vt (qG zg:Nat→ Nat):Bool :=
  (List.range 64).all fun m =>
    let code:=zg m
    let bi:=code%8
    let p0:=(code/8)%4;let p1:=(code/32)%4
    let p2:=(code/128)%4;let p3:=code/512
    let pCode:=p0+8*(p1+8*(p2+8*p3))
    if bi==7 then
      (List.range 7).all fun bi'=>jo.all fun c=>!zO (qG bi') m c
    else
      bi<7&&p3<4&&qt 4 pCode&&zO (qG bi) m pCode &&
      (List.range 7).all fun bi'=>if bi'==bi then true else jo.all fun c=>!zO (qG bi') m c
lemma yw {a0 a1 a2 a3:Nat} (h0:a0<8) (h1:a1<8) (h2:a2<8) (h3:a3<8) :
    let c:=a0+8*(a1+8*(a2+8*a3))
    qg c 0=a0∧qg c 1=a1∧qg c 2=a2∧qg c 3=a3:=by
  dsimp only[qg]
  have q0:Nat.pow 2 (3*0)=1:=rfl
  have q1:Nat.pow 2 (3*1)=8:=rfl
  have q2:Nat.pow 2 (3*2)=64:=rfl
  have q3:Nat.pow 2 (3*3)=512:=rfl
  rw[q0,q1,q2,q3];refine ⟨by omega,by omega,by omega,by omega⟩
def vK :
    ∀ τ:Equiv.Perm (Fin 4),∃ c∈ jo,∀ i:Fin 4,qg c i.val=(τ i).val:=by
  decide +kernel
lemma k3 {qG zg:Nat→ Nat} (hchk:vt qG zg=true)
    (hsym4:∀ bi<7,qd 4 (qG bi)=true)
    {g:Nat} (hsym:qd 8 g=true)
    {a0 a1 a2 a3:Fin 8} (hnd:([a0.val,a1.val,a2.val,a3.val]:List Nat).Nodup) :
    let G:=qa 8 g
    let S:Finset (Fin 8):={a0,a1,a2,a3}
    let m:=(if qc g a0.val a1.val then 1 else 0)+(if qc g a0.val a2.val then 2 else 0) +
             (if qc g a0.val a3.val then 4 else 0)+(if qc g a1.val a2.val then 8 else 0) +
             (if qc g a1.val a3.val then 16 else 0)+(if qc g a2.val a3.val then 32 else 0)
    let code:=zg m
    let bi:=code%8
    (bi=7→ ∀ bi'<7,¬ ∃ r:Fin 4↪Fin 8,Finset.univ.image r=S ∧
        ∀ i j:Fin 4,G.Adj (r i) (r j)↔(qa 4 (qG bi')).Adj i j) ∧
    (bi≠7→ bi<7 ∧
      (∀ bi'<7,bi'≠bi→ ¬ ∃ r:Fin 4↪Fin 8,Finset.univ.image r=S ∧
        ∀ i j:Fin 4,G.Adj (r i) (r j)↔(qa 4 (qG bi')).Adj i j) ∧
      ∃ rC:Fin 4↪Fin 8,Finset.univ.image rC=S ∧
        (∀ i j:Fin 4,G.Adj (rC i) (rC j)↔(qa 4 (qG bi)).Adj i j) ∧
        (rC 0).val=q6 a0.val a1.val a2.val a3.val ((code/8)%4) ∧
        (rC 1).val=q6 a0.val a1.val a2.val a3.val ((code/32)%4) ∧
        (rC 2).val=q6 a0.val a1.val a2.val a3.val ((code/128)%4) ∧
        (rC 3).val=q6 a0.val a1.val a2.val a3.val (code/512)):=by
  intro G S m code bi
  have hm_lt:m<64:=by dsimp only[m];split_ifs <;> omega
  let enumS:Fin 4↪Fin 8:=⟨xC a0 a1 a2 a3,yS hnd⟩
  have henum_img:Finset.univ.image enumS=S:=by
    ext x;simp only[mem_image,mem_univ,true_and,mem_insert,mem_singleton,S]
    constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp[enumS,xC]
    · rintro (rfl | rfl | rfl | rfl) <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩
  have hadj_m:∀ i j:Fin 4,qY m i.val j.val=true↔G.Adj (enumS i) (enumS j):=by
    intro i j
    have hG:=fun x y:Fin 8=>qi hsym x y
    have hsymG:∀ x y:Fin 8,qc g x.val y.val=qc g y.val x.val:=fun x y=>by
      have:=G.adj_comm x y;rw[hG,hG] at this;exact Bool.eq_iff_iff.2 this
    have hlooG:∀ x:Fin 8,qc g x.val x.val=false:=fun x=>by
      have:=G.loopless.irrefl x;rw[hG] at this;exact Bool.eq_false_iff.2 this
    have hbits:=yv (qc g a0.val a1.val) (qc g a0.val a2.val) (qc g a0.val a3.val)
      (qc g a1.val a2.val) (qc g a1.val a3.val) (qc g a2.val a3.val)
    dsimp only at hbits
    rw[hG]
    rcases i with ⟨i,hi⟩;rcases j with ⟨j,hj⟩
    interval_cases i <;> interval_cases j <;> dsimp only[enumS,xC,Function.Embedding.coeFn_mk]
    · simp only[m,hbits.2.2.2.2.2.2.2.2.2.2.2.2.1,hlooG]
    · simp only[m,hbits.1]
    · simp only[m,hbits.2.1]
    · simp only[m,hbits.2.2.1]
    · simp only[m,hbits.2.2.2.2.2.2.1,hsymG a1 a0]
    · simp only[m,hbits.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hlooG]
    · simp only[m,hbits.2.2.2.1]
    · simp only[m,hbits.2.2.2.2.1]
    · simp only[m,hbits.2.2.2.2.2.2.2.1,hsymG a2 a0]
    · simp only[m,hbits.2.2.2.2.2.2.2.2.2.1,hsymG a2 a1]
    · simp only[m,hbits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hlooG]
    · simp only[m,hbits.2.2.2.2.2.1]
    · simp only[m,hbits.2.2.2.2.2.2.2.2.1,hsymG a3 a0]
    · simp only[m,hbits.2.2.2.2.2.2.2.2.2.2.1,hsymG a3 a1]
    · simp only[m,hbits.2.2.2.2.2.2.2.2.2.2.2.1,hsymG a3 a2]
    · simp only[m,hbits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,hlooG]
  have hno_emb_of_all:∀ bi'<7,(∀ c∈ jo,zO (qG bi') m c=false) →
      ¬ ∃ r:Fin 4↪Fin 8,Finset.univ.image r=S ∧
        ∀ i j:Fin 4,G.Adj (r i) (r j)↔(qa 4 (qG bi')).Adj i j:=by
    intro bi' hbi' hno ⟨r,hrS,hrAdj⟩
    have hmem:∀ i:Fin 4,∃ j:Fin 4,enumS j=r i:=by
      intro i;rcases mem_image.1 (henum_img.symm ▸ hrS ▸ mem_image_of_mem r (mem_univ i)) with ⟨j,_,hj⟩;exact ⟨j,hj⟩
    let τ:Equiv.Perm (Fin 4):=Equiv.ofBijective (fun i=>(hmem i).choose)
      (Finite.injective_iff_bijective.1 fun x y hxy =>
        r.injective ((hmem x).choose_spec.symm.trans ((congrArg enumS hxy).trans (hmem y).choose_spec)))
    obtain ⟨c,hc_mem,hc_eq⟩:=vK τ
    have hiso:zO (qG bi') m c=true:=by
      unfold zO;simp only[List.all_eq_true,List.mem_range,beq_iff_eq]
      intro i hi j hj
      rw[hc_eq ⟨i,hi⟩,hc_eq ⟨j,hj⟩]
      apply Bool.eq_iff_iff.2
      rw[hadj_m,←qi (hsym4 bi' hbi') ⟨i,hi⟩ ⟨j,hj⟩]
      have h1:enumS (τ ⟨i,hi⟩)=r ⟨i,hi⟩:=(hmem ⟨i,hi⟩).choose_spec
      have h2:enumS (τ ⟨j,hj⟩)=r ⟨j,hj⟩:=(hmem ⟨j,hj⟩).choose_spec
      rw[h1,h2];exact hrAdj ⟨i,hi⟩ ⟨j,hj⟩
    rw[hno c hc_mem] at hiso;exact Bool.false_ne_true hiso
  unfold vt at hchk
  have hm_ok:=List.all_eq_true.1 hchk m (List.mem_range.2 hm_lt)
  dsimp only at hm_ok
  change (if bi==7 then _ else _)=true at hm_ok
  constructor
  · intro hbi7 bi' hbi'
    simp only[hbi7,beq_self_eq_true,↓reduceIte,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at hm_ok
    exact hno_emb_of_all bi' hbi' (hm_ok bi' hbi')
  · intro hne7
    simp only[beq_false_of_ne hne7,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hm_ok
    obtain ⟨⟨⟨⟨hbi_lt,hp3_lt⟩,hp_ok⟩,hiso_ok⟩,hno_other⟩:=hm_ok
    refine ⟨hbi_lt,?_,?_⟩
    · intro bi' hbi' hne'
      have h1:=List.all_eq_true.1 hno_other bi' (List.mem_range.2 hbi')
      change (if bi'==bi then true else jo.all fun c=>!zO (qG bi') m c)=true at h1
      simp only[beq_false_of_ne hne',Bool.false_eq_true,↓reduceIte,List.all_eq_true,Bool.not_eq_true'] at h1
      exact hno_emb_of_all bi' hbi' h1
    · set p0:=(code/8)%4;set p1:=(code/32)%4
      set p2:=(code/128)%4;set p3:=code/512
      set pCode:=p0+8*(p1+8*(p2+8*p3))
      let π:Equiv.Perm (Fin 4):=qn (s:=4) pCode
      let rC:Fin 4↪Fin 8:=π.toEmbedding.trans enumS
      have hπ_val:∀ i:Fin 4,(π i).val=qg pCode i.val:=qF hp_ok
      have hdec_p:qg pCode 0=p0∧qg pCode 1=p1∧qg pCode 2=p2∧qg pCode 3=p3 :=
        yw (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
          (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
          (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
          (Nat.lt_trans hp3_lt (by decide))
      have hpick:∀ i:Fin 4,(enumS i).val=q6 a0.val a1.val a2.val a3.val i.val:=fun i=>by
        fin_cases i <;> rfl
      refine ⟨rC,?_,?_,?_,?_,?_,?_⟩
      · rw[← henum_img];ext x
        simp only[mem_image,mem_univ,true_and,rC,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
        exact ⟨fun ⟨i,hi⟩=>⟨π i,hi⟩,fun ⟨j,hj⟩=>⟨π.symm j,by simpa using hj⟩⟩
      · intro i j
        simp only[rC,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
        rw[← hadj_m,qi (hsym4 bi hbi_lt)]
        unfold zO at hiso_ok
        simp only[List.all_eq_true,List.mem_range,beq_iff_eq] at hiso_ok
        have h:=hiso_ok i.val i.isLt j.val j.isLt
        rw[← hπ_val i,←hπ_val j] at h;rw[h]
      · simp only[rC,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,hpick,hπ_val 0,Fin.val_zero,hdec_p.1]
      · simp only[rC,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,hpick,hπ_val 1,Fin.val_one,hdec_p.2.1]
      · simp only[rC,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,hpick,hπ_val 2,Fin.val_two,hdec_p.2.2.1]
      · simp only[rC,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,hpick,hπ_val 3,show (3:Fin 4).val=3 from rfl,hdec_p.2.2.2]
lemma vL {c e a b:Nat} (hc:qt 4 c=true) (ha:a<16) (hb:b<16) :
    xg (qn (s:=4) c) (qw e a b) =
      qw e (qE c a) (qE c b):=by
  unfold qw xg
  by_cases hab:a≤ b
  · simp only[hab,↓reduceIte]
    have hd1:(e*256+(a*16+b))/256=e:=by omega
    have hd2:((e*256+(a*16+b))/16)%16=a:=by omega
    have hd3:(e*256+(a*16+b))%16=b:=by omega
    rw[hd1,hd2,hd3,←z4 hc,←z4 hc]
    split_ifs <;> omega
  · simp only[hab,↓reduceIte]
    have hd1:(e*256+(b*16+a))/256=e:=by omega
    have hd2:((e*256+(b*16+a))/16)%16=b:=by omega
    have hd3:(e*256+(b*16+a))%16=a:=by omega
    rw[hd1,hd2,hd3,←z4 hc,←z4 hc]
    split_ifs <;> omega
def zX (zg:Nat→ Nat) (qA:Nat→ Nat→ Nat)
    (zv:Nat→ List Nat) (qL:Nat→ Nat→ Nat) (qB qy za:Nat→ Nat) (g:Nat)
    (t:Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8):Int :=
  let (s0,s1,s2,s3,r0,r1,r2,r3):=t
  let a0:=s0.val;let a1:=s1.val;let a2:=s2.val;let a3:=s3.val
  qb ((if qc g a0 a1 then 1 else 0)+(if qc g a0 a2 then 2 else 0) +
           (if qc g a0 a3 then 4 else 0)+(if qc g a1 a2 then 8 else 0) +
           (if qc g a1 a3 then 16 else 0)+(if qc g a2 a3 then 32 else 0)) fun mask =>
  qb (zg mask) fun code =>
  qb (code%8) fun bi =>
  if bi==7 then 0 else
    qb (q6 a0 a1 a2 a3 ((code/8)%4)) fun e0 =>
    qb (q6 a0 a1 a2 a3 ((code/32)%4)) fun e1 =>
    qb (q6 a0 a1 a2 a3 ((code/128)%4)) fun e2 =>
    qb (q6 a0 a1 a2 a3 (code/512)) fun e3 =>
    qb (zb g e0 e1 e2 e3 r0.val) fun m0 =>
    qb (zb g e0 e1 e2 e3 r1.val) fun m1 =>
    qb (zb g e0 e1 e2 e3 r2.val) fun m2 =>
    qb (zb g e0 e1 e2 e3 r3.val) fun m3 =>
    let e01:=if qc g r0.val r1.val then 1 else 0
    let e02:=if qc g r0.val r2.val then 1 else 0
    let e03:=if qc g r0.val r3.val then 1 else 0
    let e12:=if qc g r1.val r2.val then 1 else 0
    let e13:=if qc g r1.val r3.val then 1 else 0
    let e23:=if qc g r2.val r3.val then 1 else 0
    let fk:=qA bi;let col:=qL bi
    qr (fun c =>
      qb (qE c m0) fun pm0=>qb (qE c m1) fun pm1 =>
      qb (qE c m2) fun pm2=>qb (qE c m3) fun pm3 =>
      zN (qB bi) (za bi) (qy bi)
        (col (fk (qw e01 pm0 pm1))) (col (fk (qw e02 pm0 pm2)))
        (col (fk (qw e03 pm0 pm3))) (col (fk (qw e12 pm1 pm2)))
        (col (fk (qw e13 pm1 pm3))) (col (fk (qw e23 pm2 pm3))) 0 0) (zv bi) 0
def jh (zg:Nat→ Nat) (qA:Nat→ Nat→ Nat)
    (zv:Nat→ List Nat) (qL:Nat→ Nat→ Nat) (qB qy za:Nat→ Nat) (g:Nat):Int :=
  qr (zX zg qA zv qL qB qy za g) qh 0
def ji (zg:Nat→ Nat) (qA:Nat→ Nat→ Nat)
    (zv:Nat→ List Nat) (qL:Nat→ Nat→ Nat) (qB qy za:Nat→ Nat) (g:Nat)
    (t:Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8):Int :=
  let (s0,s1,s2,s3,r0,r1,r2,r3):=t
  let a0:=s0.val;let a1:=s1.val;let a2:=s2.val;let a3:=s3.val
  qb ((if qc g a0 a1 then 1 else 0)+(if qc g a0 a2 then 2 else 0) +
           (if qc g a0 a3 then 4 else 0)+(if qc g a1 a2 then 8 else 0) +
           (if qc g a1 a3 then 16 else 0)+(if qc g a2 a3 then 32 else 0)) fun mask =>
  qb (zg mask) fun code =>
  qb (code%8) fun bi =>
  if bi==7 then 0 else if qy bi==0 then 0 else
    qb (q6 a0 a1 a2 a3 ((code/8)%4)) fun e0 =>
    qb (q6 a0 a1 a2 a3 ((code/32)%4)) fun e1 =>
    qb (q6 a0 a1 a2 a3 ((code/128)%4)) fun e2 =>
    qb (q6 a0 a1 a2 a3 (code/512)) fun e3 =>
    qb (zb g e0 e1 e2 e3 r0.val) fun m0 =>
    qb (zb g e0 e1 e2 e3 r1.val) fun m1 =>
    qb (zb g e0 e1 e2 e3 r2.val) fun m2 =>
    qb (zb g e0 e1 e2 e3 r3.val) fun m3 =>
    let e01:=if qc g r0.val r1.val then 1 else 0
    let e02:=if qc g r0.val r2.val then 1 else 0
    let e03:=if qc g r0.val r3.val then 1 else 0
    let e12:=if qc g r1.val r2.val then 1 else 0
    let e13:=if qc g r1.val r3.val then 1 else 0
    let e23:=if qc g r2.val r3.val then 1 else 0
    let fk:=qA bi;let col:=qL bi
    qr (fun c =>
      qb (qE c m0) fun pm0=>qb (qE c m1) fun pm1 =>
      qb (qE c m2) fun pm2=>qb (qE c m3) fun pm3 =>
      zN (qB bi) (za bi) (qy bi)
        (col (fk (qw e01 pm0 pm1))) (col (fk (qw e02 pm0 pm2)))
        (col (fk (qw e03 pm0 pm3))) (col (fk (qw e12 pm1 pm2)))
        (col (fk (qw e13 pm1 pm3))) (col (fk (qw e23 pm2 pm3))) 0 0) (zv bi) 0
lemma xT {α:Type} (f:α→ Int) (hf:∀ x,f x=0) (L:List α):qr f L 0=0:=by
  rw[qO,zero_add]
  induction L with
  | nil=>rfl
  | cons x xs ih=>simp only[List.map_cons,List.sum_cons,hf x,ih,add_zero]
lemma xo (zg:Nat→ Nat) (qA:Nat→ Nat→ Nat)
    (zv:Nat→ List Nat) (qL:Nat→ Nat→ Nat) (qB qy za:Nat→ Nat) (g:Nat)
    (t:Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8) :
    ji zg qA zv qL qB qy za g t =
      zX zg qA zv qL qB qy za g t:=by
  obtain ⟨s0,s1,s2,s3,r0,r1,r2,r3⟩:=t
  unfold ji zX;dsimp only;simp only[qk]
  refine ite_congr rfl (fun _=>rfl) (fun _=>?_)
  refine ite_eq_right_iff.2 fun h0=>?_
  rw[beq_iff_eq] at h0;rw[h0]
  exact (xT _ (fun c=>by simp[zN]) _).symm
def vM (zg:Nat→ Nat) (qA:Nat→ Nat→ Nat)
    (zv:Nat→ List Nat) (qL:Nat→ Nat→ Nat) (qB qy za:Nat→ Nat) (g:Nat):Int :=
  qr (ji zg qA zv qL qB qy za g) qh 0
lemma yx (zg:Nat→ Nat) (qA:Nat→ Nat→ Nat)
    (zv:Nat→ List Nat) (qL:Nat→ Nat→ Nat) (qB qy za:Nat→ Nat) (g:Nat) :
    vM zg qA zv qL qB qy za g=jh zg qA zv qL qB qy za g:=by
  unfold vM jh
  rw[show ji zg qA zv qL qB qy za g=zX zg qA zv qL qB qy za g from
    funext fun t=>xo zg qA zv qL qB qy za g t]
lemma js {α β:Type*} (L1:List α) (L2:List β) (f:α→ β→ Int) :
    (L1.map fun a=>(L2.map fun b=>f a b).sum).sum =
      (L2.map fun b=>(L1.map fun a=>f a b).sum).sum:=by
  induction L1 with
  | nil=>simp
  | cons a as ih =>
    simp only[List.map_cons,List.sum_cons,ih];clear ih
    induction L2 with
    | nil=>simp
    | cons b bs ih2=>simp only[List.map_cons,List.sum_cons];linarith
lemma yy (qG zg:Nat→ Nat) (qy:Nat→ Nat)
    (qA:Nat→ Nat→ Nat) (zB:Nat→ Nat→ Nat→ Int)
    (zv:Nat→ List Nat) (qL:Nat→ Nat→ Nat) (qB za:Nat→ Nat)
    (hsym4:∀ bi<7,qd 4 (qG bi)=true)
    (htab:vt qG zg=true)
    (haut4:∀ bi<7,z2 4 (qG bi) (zv bi)=true)
    (hvf_col:∀ bi<7,∀ k f,zB bi k f=qZ (qB bi) (za bi) (qL bi) k f)
    {g:Nat} (hsym:qd 8 g=true) :
    ((List.range 7).map fun bi =>
      ∑ k:Fin (qy bi),∑ π:Equiv.Perm (Fin 8),
        qv (s:=4) (d:=2) rfl (qa 4 (qG bi))
          (fun G S=>zB bi k.val (qA bi (qS G (Fin.castLEEmb (by decide)) S)))
          ((qa 8 g).comap π)).sum =
      jh zg qA zv qL qB qy za g:=by
  set G:=qa 8 g
  have hsub4:=vx
  let embOfSub4:Nat→ Finset (Fin 8)→ Option (Fin 4↪Fin 8):=fun bi S =>
    if h:∃ r:Fin 4↪Fin 8,Finset.univ.image r=S ∧
        ∀ i j:Fin 4,G.Adj (r i) (r j)↔(qa 4 (qG bi)).Adj i j
    then some h.choose else none
  have h_some4:∀ bi,∀ S∈(univ:Finset (Fin 8)).powersetCard 4,∀ r0:Fin 4↪Fin 8,
      embOfSub4 bi S=some r0→ Finset.univ.image r0=S ∧
        ∀ i j:Fin 4,G.Adj (r0 i) (r0 j)↔(qa 4 (qG bi)).Adj i j:=by
    intro bi S _ r0 hr0
    by_cases h:∃ r:Fin 4↪Fin 8,Finset.univ.image r=S ∧
        ∀ i j:Fin 4,G.Adj (r i) (r j)↔(qa 4 (qG bi)).Adj i j
    · simp only[embOfSub4,h,↓reduceDIte,Option.some.injEq] at hr0;subst hr0;exact h.choose_spec
    · simp[embOfSub4,h] at hr0
  have h_none4:∀ bi,∀ S∈(univ:Finset (Fin 8)).powersetCard 4,embOfSub4 bi S=none →
      ¬ ∃ r:Fin 4↪Fin 8,Finset.univ.image r=S ∧
        ∀ i j:Fin 4,G.Adj (r i) (r j)↔(qa 4 (qG bi)).Adj i j:=by
    intro bi S _ hno h;unfold embOfSub4 at hno;simp[h] at hno
  let biSubVal (bi:Nat) (t:Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8):Int :=
    match embOfSub4 bi {t.1,t.2.1,t.2.2.1,t.2.2.2.1} with
    | none=>0
    | some r0 =>
      ∑ τ∈(univ:Finset (Equiv.Perm (Fin 4))).filter (qz (qa 4 (qG bi))),
        ∑ k:Fin (qy bi),
          ∑ p∈(univ.image (τ.toEmbedding.trans r0))ᶜ.powersetCard 2 ×ˢ
              (univ.image (τ.toEmbedding.trans r0))ᶜ.powersetCard 2,
            ql 2 (p.1∩p.2).card *
              (zB bi k.val (qA bi (qS G (τ.toEmbedding.trans r0) p.1)) *
               zB bi k.val (qA bi (qS G (τ.toEmbedding.trans r0) p.2)))
  have hbi_eq:∀ bi∈ List.range 7,
      (∑ k:Fin (qy bi),∑ π:Equiv.Perm (Fin 8),
        qv (s:=4) (d:=2) rfl (qa 4 (qG bi))
          (fun G' S=>zB bi k.val (qA bi (qS G' (Fin.castLEEmb (by decide)) S)))
          (G.comap π))=(qh.map (biSubVal bi)).sum:=by
    intro bi _
    have hstep:∀ k:Fin (qy bi),
        (∑ π:Equiv.Perm (Fin 8),qv (s:=4) (d:=2) rfl (qa 4 (qG bi))
          (fun G' S=>zB bi k.val (qA bi (qS G' (Fin.castLEEmb (by decide)) S))) (G.comap π)) =
        ∑ r∈(univ:Finset (Fin 4↪Fin 8)).filter (fun r=>∀ i j:Fin 4,G.Adj (r i) (r j)↔(qa 4 (qG bi)).Adj i j),
          ∑ p∈(univ.image r)ᶜ.powersetCard 2 ×ˢ (univ.image r)ᶜ.powersetCard 2,
            ql 2 (p.1∩p.2).card *
              (zB bi k.val (qA bi (qS G r p.1))*zB bi k.val (qA bi (qS G r p.2))):=fun k =>
      jC (s:=4) (d:=2) rfl G (qa 4 (qG bi))
        (fun G' S=>zB bi k.val (qA bi (qS G' (Fin.castLEEmb (by decide)) S)))
        (fun r S=>zB bi k.val (qA bi (qS G r S))) (fun g' S _=>by rw[xR])
    simp_rw[hstep];rw[Finset.sum_comm,zh G (qa 4 (qG bi)) _ (embOfSub4 bi) (h_some4 bi) (h_none4 bi)]
    rw[qs qh (fun t=>({t.1,t.2.1,t.2.2.1,t.2.2.2.1}:Finset (Fin 8))) _ _ hsub4.1 hsub4.2.1]
    congr 1;refine List.map_congr_left fun t _=>?_
    dsimp only[biSubVal];cases embOfSub4 bi {t.1,t.2.1,t.2.2.1,t.2.2.2.1}
    · rfl
    · exact sum_congr (by ext;simp) fun _ _=>rfl
  rw[List.map_congr_left hbi_eq,js (List.range 7) qh]
  unfold jh;rw[qO,zero_add]
  congr 1;refine List.map_congr_left fun t ht=>?_
  have hok_t:=List.all_eq_true.1 hsub4.2.2 t ht
  simp only[Bool.and_eq_true,beq_iff_eq] at hok_t
  obtain ⟨hcompl_t,hnd_t⟩:=hok_t
  have hnd8:([t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.1.val,t.2.2.2.2.1.val,t.2.2.2.2.2.1.val,
      t.2.2.2.2.2.2.1.val,t.2.2.2.2.2.2.2.val]:List Nat).Nodup:=of_decide_eq_true hnd_t
  have hnd4:([t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.1.val]:List Nat).Nodup:=by
    simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,not_false_eq_true,and_true] at hnd8 ⊢
    exact ⟨⟨hnd8.1.1,hnd8.1.2.1,hnd8.1.2.2.1⟩,⟨hnd8.2.1.1,hnd8.2.1.2.1⟩,hnd8.2.2.1.1⟩
  have hnd_rem:([t.2.2.2.2.1.val,t.2.2.2.2.2.1.val,t.2.2.2.2.2.2.1.val,t.2.2.2.2.2.2.2.val]:List Nat).Nodup :=
    (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hnd8).2).2).2).2
  set Sset:Finset (Fin 8):={t.1,t.2.1,t.2.2.1,t.2.2.2.1}
  obtain ⟨htab7,htabLt⟩:=k3 htab hsym4 hsym hnd4
  unfold zX;dsimp only;simp only[qk]
  set m:=(if qc g t.1.val t.2.1.val then 1 else 0)+(if qc g t.1.val t.2.2.1.val then 2 else 0) +
           (if qc g t.1.val t.2.2.2.1.val then 4 else 0)+(if qc g t.2.1.val t.2.2.1.val then 8 else 0) +
           (if qc g t.2.1.val t.2.2.2.1.val then 16 else 0)+(if qc g t.2.2.1.val t.2.2.2.1.val then 32 else 0)
  set code:=zg m
  set bi:=code%8
  by_cases hbi7:bi=7
  · simp only[hbi7,beq_self_eq_true,↓reduceIte]
    have hz:∀ bi'∈ List.range 7,biSubVal bi' t=0:=by
      intro bi' hbi'
      have hno:=htab7 hbi7 bi' (List.mem_range.1 hbi')
      have hn:embOfSub4 bi' Sset=none:=by dsimp only[embOfSub4,Sset];exact dif_neg hno
      dsimp only[biSubVal];rw[show ({t.1,t.2.1,t.2.2.1,t.2.2.2.1}:Finset (Fin 8))=Sset from rfl,hn]
    rw[List.map_congr_left hz];decide
  · simp only[beq_false_of_ne hbi7,Bool.false_eq_true,↓reduceIte]
    obtain ⟨hbi_lt,hno_other,rC,hrC_img,hrC_adj,hr0v,hr1v,hr2v,hr3v⟩:=htabLt hbi7
    change Finset.univ.image rC=Sset at hrC_img
    have hunique:((List.range 7).map fun b'=>biSubVal b' t).sum=biSubVal bi t:=by
      rw[← List.sum_toFinset _ List.nodup_range,Finset.sum_eq_single bi]
      · intro b' hb' hne'
        have hno:=hno_other b' (List.mem_range.1 (List.mem_toFinset.1 hb')) hne'
        have hn:embOfSub4 b' Sset=none:=by dsimp only[embOfSub4,Sset];exact dif_neg hno
        dsimp only[biSubVal];rw[show ({t.1,t.2.1,t.2.2.1,t.2.2.2.1}:Finset (Fin 8))=Sset from rfl,hn]
      · intro hnot;exact absurd (List.mem_toFinset.2 (List.mem_range.2 hbi_lt)) hnot
    rw[hunique]
    have hex_r:∃ r:Fin 4↪Fin 8,Finset.univ.image r=Sset ∧
        ∀ i j:Fin 4,G.Adj (r i) (r j)↔(qa 4 (qG bi)).Adj i j:=⟨rC,hrC_img,hrC_adj⟩
    have hsome_r:∃ r0,embOfSub4 bi Sset=some r0:=by unfold embOfSub4;simp only[hex_r,↓reduceDIte];exact ⟨_,rfl⟩
    obtain ⟨r0,hr0⟩:=hsome_r
    obtain ⟨hr0S,hr0Adj⟩:=h_some4 bi Sset (by rw[← hsub4.2.1];exact List.mem_toFinset.2 (List.mem_map.2 ⟨t,ht,rfl⟩)) r0 hr0
    have hmem_c:∀ i:Fin 4,∃ j:Fin 4,rC j=r0 i:=by
      intro i;rcases mem_image.1 (hrC_img.symm ▸ hr0S ▸ mem_image_of_mem r0 (mem_univ i)) with ⟨j,_,hj⟩;exact ⟨j,hj⟩
    let ρ:Equiv.Perm (Fin 4):=Equiv.ofBijective (fun i=>(hmem_c i).choose)
      (Finite.injective_iff_bijective.1 fun a b hab =>
        r0.injective ((hmem_c a).choose_spec.symm.trans ((congrArg rC hab).trans (hmem_c b).choose_spec)))
    have hρ_eq:ρ.toEmbedding.trans rC=r0:=by
      apply DFunLike.ext;intro i
      simp only[Function.Embedding.trans_apply,Equiv.coe_toEmbedding,ρ,Equiv.ofBijective_apply]
      exact (hmem_c i).choose_spec
    have hρ_aut:qz (qa 4 (qG bi)) ρ:=by
      intro i j;rw[← hrC_adj,←hr0Adj];simp only[← hρ_eq,Function.Embedding.trans_apply,Equiv.coe_toEmbedding];rfl
    unfold biSubVal;simp only[show {t.1,t.2.1,t.2.2.1,t.2.2.2.1}=Sset from rfl,hr0]
    have hreidx:(∑ τ∈(univ:Finset (Equiv.Perm (Fin 4))).filter (qz (qa 4 (qG bi))),
        ∑ k:Fin (qy bi),∑ p∈(univ.image (τ.toEmbedding.trans r0))ᶜ.powersetCard 2 ×ˢ
            (univ.image (τ.toEmbedding.trans r0))ᶜ.powersetCard 2,
          ql 2 (p.1∩p.2).card*(zB bi k.val (qA bi (qS G (τ.toEmbedding.trans r0) p.1)) *
            zB bi k.val (qA bi (qS G (τ.toEmbedding.trans r0) p.2)))) =
      ∑ τ∈(univ:Finset (Equiv.Perm (Fin 4))).filter (qz (qa 4 (qG bi))),
        ∑ k:Fin (qy bi),∑ p∈(univ.image (τ.toEmbedding.trans rC))ᶜ.powersetCard 2 ×ˢ
            (univ.image (τ.toEmbedding.trans rC))ᶜ.powersetCard 2,
          ql 2 (p.1∩p.2).card*(zB bi k.val (qA bi (qS G (τ.toEmbedding.trans rC) p.1)) *
            zB bi k.val (qA bi (qS G (τ.toEmbedding.trans rC) p.2))):=by
      refine Finset.sum_nbij' (fun τ=>ρ*τ) (fun τ=>ρ⁻¹*τ) ?_ ?_ ?_ ?_ ?_
      · intro τ hτ;exact mem_filter.2 ⟨mem_univ _,zL hρ_aut (mem_filter.1 hτ).2⟩
      · intro τ hτ;exact mem_filter.2 ⟨mem_univ _,zL (vn hρ_aut) (mem_filter.1 hτ).2⟩
      · intro τ _;simp
      · intro τ _;simp
      · intro τ _;have hc:(ρ*τ).toEmbedding.trans rC=τ.toEmbedding.trans r0:=by
          ext i;simp only[Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.Perm.mul_apply,←hρ_eq]
        rw[hc]
    rw[hreidx]
    have himg_τ:∀ τ:Equiv.Perm (Fin 4),Finset.univ.image (τ.toEmbedding.trans rC)=Sset:=by
      intro τ;rw[← hrC_img];ext x
      simp only[mem_image,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
      exact ⟨fun ⟨i,hi⟩=>⟨τ i,hi⟩,fun ⟨j,hj⟩=>⟨τ.symm j,by simpa using hj⟩⟩
    simp_rw[himg_τ]
    let rem:Fin 4↪Fin 8:=⟨xC t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2,yS hnd_rem⟩
    have hrem_img:Finset.univ.image rem=Ssetᶜ:=by
      rw[hcompl_t];ext x;simp only[mem_image,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro ⟨i,rfl⟩;fin_cases i <;> simp[rem,xC]
      · rintro (rfl | rfl | rfl | rfl) <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩
    have hcard_int:∀ A B:Finset (Fin 4),(A.image rem∩B.image rem).card=(A∩B).card:=fun A B=>by
      rw[← Finset.image_inter _ _ rem.injective,card_image_of_injective _ rem.injective]
    have hpair_fk:∀ i j:Fin 4,i≠j →
        qS G rC (({i,j}:Finset (Fin 4)).image rem) =
          qw (if qc g (rem i).val (rem j).val then 1 else 0)
            (zb g (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/8)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/32)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/128)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val (code/512)) (rem i).val)
            (zb g (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/8)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/32)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/128)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val (code/512)) (rem j).val):=by
      intro i j hij
      have himg2:({i,j}:Finset (Fin 4)).image rem={rem i,rem j}:=by simp[Finset.image_insert,Finset.image_singleton]
      rw[himg2,x3 hsym rC (fun h=>hij (rem.injective h)),hr0v,hr1v,hr2v,hr3v]
    simp only[qO,zero_add]
    have haut:=haut4 bi hbi_lt
    rw[vq (by decide:4≤8) (hsym4 bi hbi_lt) (zv bi) haut]
    congr 1;refine List.map_congr_left fun c hc_mem=>?_
    have hc_perm:qt 4 c=true:=by
      unfold z2 at haut
      simp only[qk,Bool.and_eq_true,List.all_eq_true] at haut
      exact (haut.1.2 c hc_mem).1
    have hterm:∀ k:Fin (qy bi),
        (∑ p∈ Ssetᶜ.powersetCard 2 ×ˢ Ssetᶜ.powersetCard 2,
          ql 2 (p.1∩p.2).card *
            (zB bi k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) p.1)) *
             zB bi k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) p.2)))) =
        zM
          (qZ (qB bi) (za bi) (qL bi) k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) (({0,1}:Finset (Fin 4)).image rem))))
          (qZ (qB bi) (za bi) (qL bi) k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) (({0,2}:Finset (Fin 4)).image rem))))
          (qZ (qB bi) (za bi) (qL bi) k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) (({0,3}:Finset (Fin 4)).image rem))))
          (qZ (qB bi) (za bi) (qL bi) k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) (({1,2}:Finset (Fin 4)).image rem))))
          (qZ (qB bi) (za bi) (qL bi) k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) (({1,3}:Finset (Fin 4)).image rem))))
          (qZ (qB bi) (za bi) (qL bi) k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) (({2,3}:Finset (Fin 4)).image rem)))):=fun k=>by
      simp_rw[hvf_col bi hbi_lt k.val]
      rw[jn rem Sset hrem_img
        (fun A B=>ql 2 (A∩B).card *
          (qZ (qB bi) (za bi) (qL bi) k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) A)) *
           qZ (qB bi) (za bi) (qL bi) k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) B))))]
      simp_rw[hcard_int]
      exact xB (fun A=>qZ (qB bi) (za bi) (qL bi) k.val (qA bi (qS G ((qn (s:=4) c).toEmbedding.trans rC) (A.image rem))))
    rw[sum_congr rfl fun k _=>hterm k,←yu]
    have hpair_aut:∀ i j:Fin 4,i≠j →
        qS G ((qn (s:=4) c).toEmbedding.trans rC) (({i,j}:Finset (Fin 4)).image rem) =
          qw (if qc g (rem i).val (rem j).val then 1 else 0)
            (qE c (zb g (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/8)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/32)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/128)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val (code/512)) (rem i).val))
            (qE c (zb g (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/8)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/32)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val ((code/128)%4))
                      (q6 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val (code/512)) (rem j).val)):=by
      intro i j hij
      have hc2:(({i,j}:Finset (Fin 4)).image rem).card=2:=by
        rw[card_image_of_injective _ rem.injective,Finset.card_pair hij]
      rw[wF G rC (qn (s:=4) c) hc2,hpair_fk i j hij]
      exact vL hc_perm (yh ..) (yh ..)
    rw[hpair_aut 0 1 (by decide),hpair_aut 0 2 (by decide),hpair_aut 0 3 (by decide),
        hpair_aut 1 2 (by decide),hpair_aut 1 3 (by decide),hpair_aut 2 3 (by decide)]
    rfl
inductive FpTree:Type
  | nil:FpTree
  | node (fp ri:Nat) (l r:FpTree):FpTree
def FpTree.find:FpTree→ Nat→ Option Nat
  | .nil,_=>none
  | .node k v l r,fp=>if fp< k then l.find fp else if fp==k then some v else r.find fp
def FpTree.toList:FpTree→ List (Nat×Nat)
  | .nil=>[]
  | .node k v l r=>l.toList ++ [(k,v)] ++ r.toList
def FpTree.bstOk (lo hi:Nat):FpTree→ Bool
  | .nil=>true
  | .node k _ l r=>lo≤ k&&k< hi&&l.bstOk lo k&&r.bstOk (k+1) hi
lemma FpTree.mem_bounds {t:FpTree} {lo hi:Nat} (hok:t.bstOk lo hi=true) :
    ∀ p∈ t.toList,lo≤ p.1∧p.1< hi:=by
  induction t generalizing lo hi with
  | nil=>intro p hp;simp[FpTree.toList] at hp
  | node k v l r ihl ihr =>
    unfold FpTree.bstOk at hok
    simp only[Bool.and_eq_true,decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hlo,hhi⟩,hl⟩,hr⟩:=hok
    intro p hp;simp only[FpTree.toList,List.mem_append,List.mem_singleton] at hp
    rcases hp with (h1 | rfl) | h2
    · obtain ⟨a,b⟩:=ihl hl p h1;exact ⟨a,lt_trans b hhi⟩
    · exact ⟨hlo,hhi⟩
    · obtain ⟨a,b⟩:=ihr hr p h2;exact ⟨by omega,b⟩
lemma FpTree.find_sound {t:FpTree} {lo hi:Nat} (hok:t.bstOk lo hi=true) (fp:Nat) :
    (∀ v,t.find fp=some v→ (fp,v)∈ t.toList) ∧
    (t.find fp=none→ ∀ p∈ t.toList,p.1≠fp):=by
  induction t generalizing lo hi with
  | nil=>simp[FpTree.find,FpTree.toList]
  | node k v l r ihl ihr =>
    unfold FpTree.bstOk at hok
    simp only[Bool.and_eq_true,decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hlo,hhi⟩,hl⟩,hr⟩:=hok
    unfold FpTree.find
    by_cases hlt:fp< k
    · simp only[hlt,↓reduceIte]
      obtain ⟨h1,h2⟩:=ihl hl
      refine ⟨fun w hw=>by simp only[FpTree.toList,List.mem_append];exact Or.inl (Or.inl (h1 w hw)),
        fun hnone p hp=>?_⟩
      simp only[FpTree.toList,List.mem_append,List.mem_singleton] at hp
      rcases hp with (hm | rfl) | hm
      · exact h2 hnone p hm
      · omega
      · have:=(FpTree.mem_bounds hr p hm).1;omega
    · simp only[hlt,↓reduceIte]
      by_cases heq:fp=k
      · simp only[heq,beq_self_eq_true,↓reduceIte,Option.some.injEq,reduceCtorEq,false_implies,and_true]
        intro w hw;subst hw;simp[FpTree.toList]
      · simp only[beq_false_of_ne heq,Bool.false_eq_true,↓reduceIte]
        obtain ⟨h1,h2⟩:=ihr hr
        refine ⟨fun w hw=>by simp only[FpTree.toList,List.mem_append];exact Or.inr (h1 w hw),
          fun hnone p hp=>?_⟩
        simp only[FpTree.toList,List.mem_append,List.mem_singleton] at hp
        rcases hp with (hm | rfl) | hm
        · have:=(FpTree.mem_bounds hl p hm).2;omega
        · exact fun h=>heq h.symm
        · exact h2 hnone p hm
def z5 (a0 a1 a2 a3 a4 a5:Nat):Nat×Nat×Nat×Nat×Nat×Nat :=
  let (a1,a2):=if a1≤ a2 then (a1,a2) else (a2,a1)
  let (a4,a5):=if a4≤ a5 then (a4,a5) else (a5,a4)
  let (a0,a2):=if a0≤ a2 then (a0,a2) else (a2,a0)
  let (a3,a5):=if a3≤ a5 then (a3,a5) else (a5,a3)
  let (a0,a1):=if a0≤ a1 then (a0,a1) else (a1,a0)
  let (a3,a4):=if a3≤ a4 then (a3,a4) else (a4,a3)
  let (a0,a3):=if a0≤ a3 then (a0,a3) else (a3,a0)
  let (a2,a5):=if a2≤ a5 then (a2,a5) else (a5,a2)
  let (a1,a4):=if a1≤ a4 then (a1,a4) else (a4,a1)
  let (a1,a3):=if a1≤ a3 then (a1,a3) else (a3,a1)
  let (a2,a4):=if a2≤ a4 then (a2,a4) else (a4,a2)
  let (a2,a3):=if a2≤ a3 then (a2,a3) else (a3,a2)
  (a0,a1,a2,a3,a4,a5)
def yi (a0 a1 a2 a3 a4 a5:Nat):Nat :=
  let p:=z5 a0 a1 a2 a3 a4 a5
  (((((p.1*256+p.2.1)*256+p.2.2.1)*256+p.2.2.2.1)*256+p.2.2.2.2.1)*256+p.2.2.2.2.2)
lemma xU (a0 a1 a2 a3 a4 a5:Nat) :
    let p:=z5 a0 a1 a2 a3 a4 a5
    [p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2].Perm [a0,a1,a2,a3,a4,a5]:=by
  dsimp only[z5]
  have step:∀ {x y:Nat} {L:List Nat},
      let (u,v):=if x≤ y then (x,y) else (y,x);(u :: v :: L).Perm (x :: y :: L):=by
    intro x y L;split_ifs
    · exact List.Perm.refl _
    · exact List.Perm.swap x y L
  have sw12:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b1≤ b2 then (b1,b2) else (b2,b1)
      [b0,u,v,b3,b4,b5].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5 =>
    (step (x:=b1) (y:=b2) (L:=[b3,b4,b5])).cons b0
  have sw45:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b4≤ b5 then (b4,b5) else (b5,b4)
      [b0,b1,b2,b3,u,v].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5 =>
    ((((step (x:=b4) (y:=b5) (L:=[])).cons b3).cons b2).cons b1).cons b0
  have sw02:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b0≤ b2 then (b0,b2) else (b2,b0)
      [u,b1,v,b3,b4,b5].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5=>by
    split_ifs
    · exact List.Perm.refl _
    · exact ((List.Perm.swap b1 b2 _).trans ((List.Perm.swap b0 b2 _).cons b1)).trans (List.Perm.swap b0 b1 _)
  have sw35:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b3≤ b5 then (b3,b5) else (b5,b3)
      [b0,b1,b2,u,b4,v].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5=>by
    split_ifs
    · exact List.Perm.refl _
    · exact (((((List.Perm.swap b4 b5 [b3]).trans ((List.Perm.swap b3 b5 []).cons b4)).trans (List.Perm.swap b3 b4 [b5])).cons b2).cons b1).cons b0
  have sw01:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b0≤ b1 then (b0,b1) else (b1,b0)
      [u,v,b2,b3,b4,b5].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5 =>
    step (x:=b0) (y:=b1) (L:=[b2,b3,b4,b5])
  have sw34:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b3≤ b4 then (b3,b4) else (b4,b3)
      [b0,b1,b2,u,v,b5].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5 =>
    (((step (x:=b3) (y:=b4) (L:=[b5])).cons b2).cons b1).cons b0
  have sw03:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b0≤ b3 then (b0,b3) else (b3,b0)
      [u,b1,b2,v,b4,b5].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5=>by
    split_ifs
    · exact List.Perm.refl _
    · have h1:[b3,b1,b2,b0,b4,b5].Perm [b1,b2,b3,b0,b4,b5] :=
        (List.Perm.swap b1 b3 _).trans ((List.Perm.swap b2 b3 _).cons b1)
      have h2:[b1,b2,b3,b0,b4,b5].Perm [b1,b2,b0,b3,b4,b5] :=
        ((List.Perm.swap b0 b3 _).cons b2).cons b1
      have h3:[b1,b2,b0,b3,b4,b5].Perm [b0,b1,b2,b3,b4,b5] :=
        ((List.Perm.swap b0 b2 _).cons b1).trans (List.Perm.swap b0 b1 _)
      exact h1.trans (h2.trans h3)
  have sw25:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b2≤ b5 then (b2,b5) else (b5,b2)
      [b0,b1,u,b3,b4,v].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5=>by
    split_ifs
    · exact List.Perm.refl _
    · have h1:[b5,b3,b4,b2].Perm [b3,b4,b5,b2] :=
        (List.Perm.swap b3 b5 _).trans ((List.Perm.swap b4 b5 _).cons b3)
      have h2:[b3,b4,b5,b2].Perm [b3,b4,b2,b5] :=
        ((List.Perm.swap b2 b5 []).cons b4).cons b3
      have h3:[b3,b4,b2,b5].Perm [b2,b3,b4,b5] :=
        ((List.Perm.swap b2 b4 [b5]).cons b3).trans (List.Perm.swap b2 b3 [b4,b5])
      exact ((h1.trans (h2.trans h3)).cons b1).cons b0
  have sw14:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b1≤ b4 then (b1,b4) else (b4,b1)
      [b0,u,b2,b3,v,b5].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5=>by
    split_ifs
    · exact List.Perm.refl _
    · have h1:[b4,b2,b3,b1,b5].Perm [b2,b3,b4,b1,b5] :=
        (List.Perm.swap b2 b4 _).trans ((List.Perm.swap b3 b4 _).cons b2)
      have h2:[b2,b3,b4,b1,b5].Perm [b2,b3,b1,b4,b5] :=
        ((List.Perm.swap b1 b4 _).cons b3).cons b2
      have h3:[b2,b3,b1,b4,b5].Perm [b1,b2,b3,b4,b5] :=
        ((List.Perm.swap b1 b3 _).cons b2).trans (List.Perm.swap b1 b2 _)
      exact (h1.trans (h2.trans h3)).cons b0
  have sw13:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b1≤ b3 then (b1,b3) else (b3,b1)
      [b0,u,b2,v,b4,b5].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5=>by
    split_ifs
    · exact List.Perm.refl _
    · exact (((List.Perm.swap b2 b3 _).trans ((List.Perm.swap b1 b3 _).cons b2)).trans (List.Perm.swap b1 b2 _)).cons b0
  have sw24:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b2≤ b4 then (b2,b4) else (b4,b2)
      [b0,b1,u,b3,v,b5].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5=>by
    split_ifs
    · exact List.Perm.refl _
    · exact ((((List.Perm.swap b3 b4 _).trans ((List.Perm.swap b2 b4 _).cons b3)).trans (List.Perm.swap b2 b3 _)).cons b1).cons b0
  have sw23:∀ b0 b1 b2 b3 b4 b5:Nat,
      let (u,v):=if b2≤ b3 then (b2,b3) else (b3,b2)
      [b0,b1,u,v,b4,b5].Perm [b0,b1,b2,b3,b4,b5]:=fun b0 b1 b2 b3 b4 b5 =>
    ((step (x:=b2) (y:=b3) (L:=[b4,b5])).cons b1).cons b0
  exact (sw23 ..).trans ((sw24 ..).trans ((sw13 ..).trans ((sw14 ..).trans ((sw25 ..).trans
    ((sw03 ..).trans ((sw34 ..).trans ((sw01 ..).trans ((sw35 ..).trans ((sw02 ..).trans
      ((sw45 ..).trans (sw12 ..)))))))))))
lemma xp (a0 a1 a2 a3 a4 a5:Nat) :
    let p:=z5 a0 a1 a2 a3 a4 a5
    p.1≤ p.2.1∧p.2.1≤ p.2.2.1∧p.2.2.1≤ p.2.2.2.1∧p.2.2.2.1≤ p.2.2.2.2.1∧p.2.2.2.2.1≤ p.2.2.2.2.2:=by
  dsimp only[z5]
  set p1:=if a1≤ a2 then (a1,a2) else (a2,a1)
  have h1:p1.1≤ p1.2:=by dsimp only[p1];split_ifs <;> omega
  set p2:=if a4≤ a5 then (a4,a5) else (a5,a4)
  have h2:p2.1≤ p2.2:=by dsimp only[p2];split_ifs <;> omega
  set p3:=if a0≤ p1.2 then (a0,p1.2) else (p1.2,a0)
  have h3:p3.1≤ p3.2∧p1.1≤ p3.2:=by dsimp only[p3];split_ifs <;> omega
  set p4:=if a3≤ p2.2 then (a3,p2.2) else (p2.2,a3)
  have h4:p4.1≤ p4.2∧p2.1≤ p4.2:=by dsimp only[p4];split_ifs <;> omega
  set p5:=if p3.1≤ p1.1 then (p3.1,p1.1) else (p1.1,p3.1)
  have h5:p5.1≤ p5.2∧p5.2≤ p3.2:=by dsimp only[p5];split_ifs <;> omega
  set p6:=if p4.1≤ p2.1 then (p4.1,p2.1) else (p2.1,p4.1)
  have h6:p6.1≤ p6.2∧p6.2≤ p4.2:=by dsimp only[p6];split_ifs <;> omega
  set p7:=if p5.1≤ p6.1 then (p5.1,p6.1) else (p6.1,p5.1)
  have h7:p7.1≤ p7.2∧p7.1≤ p5.2∧p7.1≤ p6.2:=by dsimp only[p7];split_ifs <;> omega
  set p8:=if p3.2≤ p4.2 then (p3.2,p4.2) else (p4.2,p3.2)
  have h8:p8.1≤ p8.2∧p5.2≤ p8.2∧p6.2≤ p8.2∧p7.2≤ p8.2:=by dsimp only[p7,p8];split_ifs <;> omega
  set p9:=if p5.2≤ p6.2 then (p5.2,p6.2) else (p6.2,p5.2)
  have h9:p9.1≤ p9.2∧p7.1≤ p9.1∧p9.2≤ p8.2:=by dsimp only[p9];split_ifs <;> omega
  have h9a:p7.2≤ p9.2:=by dsimp only[p7,p9];split_ifs <;> omega
  have h9b:p9.1≤ p8.1:=by dsimp only[p8,p9];split_ifs <;> omega
  set p10:=if p9.1≤ p7.2 then (p9.1,p7.2) else (p7.2,p9.1)
  have h10:p10.1≤ p10.2∧p7.1≤ p10.1∧p10.1≤ p8.1∧p10.2≤ p9.2:=by dsimp only[p10];split_ifs <;> omega
  set p11:=if p8.1≤ p9.2 then (p8.1,p9.2) else (p9.2,p8.1)
  have h11:p11.1≤ p11.2∧p11.2≤ p8.2∧p10.1≤ p11.1∧p10.2≤ p11.2:=by dsimp only[p11];split_ifs <;> omega
  set p12:=if p11.1≤ p10.2 then (p11.1,p10.2) else (p10.2,p11.1)
  have h12:p12.1≤ p12.2∧p10.1≤ p12.1∧p12.2≤ p11.2:=by dsimp only[p12];split_ifs <;> omega
  exact ⟨h10.2.1,h12.2.1,h12.1,h12.2.2,h11.2.1⟩
lemma kF (a0 a1 a2 a3 a4 a5:Nat) :
    let p:=z5 a0 a1 a2 a3 a4 a5
    zK [a0,a1,a2,a3,a4,a5]=[p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2]:=by
  have hperm:(zK [a0,a1,a2,a3,a4,a5]).Perm [a0,a1,a2,a3,a4,a5]:=by
    rw[zA];exact List.mergeSort_perm _ _
  have hpw1:(zK [a0,a1,a2,a3,a4,a5]).Pairwise (·≤ ·):=by
    rw[zA];exact List.pairwise_mergeSort' _ _
  have hs:=xp a0 a1 a2 a3 a4 a5
  have hpw2:(let p:=z5 a0 a1 a2 a3 a4 a5
      [p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2]).Pairwise (·≤ ·):=by
    dsimp only
    simp only[List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,List.Pairwise.nil,and_true]
    refine ⟨⟨hs.1,by omega,by omega,by omega,by omega⟩,⟨hs.2.1,by omega,by omega,by omega⟩,
      ⟨hs.2.2.1,by omega,by omega⟩,⟨hs.2.2.2.1,by omega⟩,hs.2.2.2.2,fun _ h=>h.elim⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2=>le_antisymm h1 h2) hpw1 hpw2
    (hperm.trans (xU a0 a1 a2 a3 a4 a5).symm)
def jD (g a0 a1 a2 a3 a4 a5:Nat):Nat×Nat×Nat×Nat×Nat×Nat×Nat :=
  let e01:=if qc g a0 a1 then 1 else 0;let e02:=if qc g a0 a2 then 1 else 0
  let e03:=if qc g a0 a3 then 1 else 0;let e04:=if qc g a0 a4 then 1 else 0
  let e05:=if qc g a0 a5 then 1 else 0;let e12:=if qc g a1 a2 then 1 else 0
  let e13:=if qc g a1 a3 then 1 else 0;let e14:=if qc g a1 a4 then 1 else 0
  let e15:=if qc g a1 a5 then 1 else 0;let e23:=if qc g a2 a3 then 1 else 0
  let e24:=if qc g a2 a4 then 1 else 0;let e25:=if qc g a2 a5 then 1 else 0
  let e34:=if qc g a3 a4 then 1 else 0;let e35:=if qc g a3 a5 then 1 else 0
  let e45:=if qc g a4 a5 then 1 else 0
  let d0:=e01+e02+e03+e04+e05;let d1:=e01+e12+e13+e14+e15
  let d2:=e02+e12+e23+e24+e25;let d3:=e03+e13+e23+e34+e35
  let d4:=e04+e14+e24+e34+e45;let d5:=e05+e15+e25+e35+e45
  let c0:=32*d0+e01*d1+e02*d2+e03*d3+e04*d4+e05*d5
  let c1:=32*d1+e01*d0+e12*d2+e13*d3+e14*d4+e15*d5
  let c2:=32*d2+e02*d0+e12*d1+e23*d3+e24*d4+e25*d5
  let c3:=32*d3+e03*d0+e13*d1+e23*d2+e34*d4+e35*d5
  let c4:=32*d4+e04*d0+e14*d1+e24*d2+e34*d3+e45*d5
  let c5:=32*d5+e05*d0+e15*d1+e25*d2+e35*d3+e45*d4
  (yi c0 c1 c2 c3 c4 c5,d0,d1,d2,d3,d4,d5)
def x4 (g a0 a1 a2 a3 a4 a5:Nat):Nat:=(jD g a0 a1 a2 a3 a4 a5).1
lemma xq {g a0 a1 a2 a3 a4 a5:Nat} (hsym:qd 8 g=true)
    (h0:a0<8) (h1:a1<8) (h2:a2<8) (h3:a3<8) (h4:a4<8) (h5:a5<8) :
    x4 g a0 a1 a2 a3 a4 a5=zG g [a0,a1,a2,a3,a4,a5]:=by
  have hsymA:∀ a b,a<8→ b<8→ qc g a b=qc g b a:=by
    unfold qd at hsym;simp only[qk,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at hsym
    intro a b ha hb;exact (hsym a ha).2 b hb
  have hlooA:∀ a,a<8→ qc g a a=false:=by
    unfold qd at hsym;simp only[qk,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.not_eq_true'] at hsym
    intro a ha;exact (hsym a ha).1
  unfold x4 jD zG yi;simp only[List.map_cons,List.map_nil]
  have hd0:qj g [a0,a1,a2,a3,a4,a5] a0=(if qc g a0 a1 then 1 else 0)+(if qc g a0 a2 then 1 else 0) +
      (if qc g a0 a3 then 1 else 0)+(if qc g a0 a4 then 1 else 0)+(if qc g a0 a5 then 1 else 0):=by
    unfold qj;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a0 h0,Bool.false_eq_true,↓reduceIte,zero_add,add_zero];ring
  have hd1:qj g [a0,a1,a2,a3,a4,a5] a1=(if qc g a0 a1 then 1 else 0)+(if qc g a1 a2 then 1 else 0) +
      (if qc g a1 a3 then 1 else 0)+(if qc g a1 a4 then 1 else 0)+(if qc g a1 a5 then 1 else 0):=by
    unfold qj;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a1 h1,hsymA a1 a0 h1 h0,Bool.false_eq_true,↓reduceIte,zero_add,add_zero];ring
  have hd2:qj g [a0,a1,a2,a3,a4,a5] a2=(if qc g a0 a2 then 1 else 0)+(if qc g a1 a2 then 1 else 0) +
      (if qc g a2 a3 then 1 else 0)+(if qc g a2 a4 then 1 else 0)+(if qc g a2 a5 then 1 else 0):=by
    unfold qj;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a2 h2,hsymA a2 a0 h2 h0,hsymA a2 a1 h2 h1,Bool.false_eq_true,↓reduceIte,zero_add,add_zero];ring
  have hd3:qj g [a0,a1,a2,a3,a4,a5] a3=(if qc g a0 a3 then 1 else 0)+(if qc g a1 a3 then 1 else 0) +
      (if qc g a2 a3 then 1 else 0)+(if qc g a3 a4 then 1 else 0)+(if qc g a3 a5 then 1 else 0):=by
    unfold qj;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a3 h3,hsymA a3 a0 h3 h0,hsymA a3 a1 h3 h1,hsymA a3 a2 h3 h2,Bool.false_eq_true,↓reduceIte,zero_add,add_zero];ring
  have hd4:qj g [a0,a1,a2,a3,a4,a5] a4=(if qc g a0 a4 then 1 else 0)+(if qc g a1 a4 then 1 else 0) +
      (if qc g a2 a4 then 1 else 0)+(if qc g a3 a4 then 1 else 0)+(if qc g a4 a5 then 1 else 0):=by
    unfold qj;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a4 h4,hsymA a4 a0 h4 h0,hsymA a4 a1 h4 h1,hsymA a4 a2 h4 h2,hsymA a4 a3 h4 h3,Bool.false_eq_true,↓reduceIte,zero_add,add_zero];ring
  have hd5:qj g [a0,a1,a2,a3,a4,a5] a5=(if qc g a0 a5 then 1 else 0)+(if qc g a1 a5 then 1 else 0) +
      (if qc g a2 a5 then 1 else 0)+(if qc g a3 a5 then 1 else 0)+(if qc g a4 a5 then 1 else 0):=by
    unfold qj;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a5 h5,hsymA a5 a0 h5 h0,hsymA a5 a1 h5 h1,hsymA a5 a2 h5 h2,hsymA a5 a3 h5 h3,hsymA a5 a4 h5 h4,Bool.false_eq_true,↓reduceIte,add_zero];ring
  have hmul:∀ (b:Bool) (u:Nat),(if b=true then qj g [a0,a1,a2,a3,a4,a5] u else 0) =
      (if b=true then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] u:=fun b u=>by cases b <;> simp
  have hv0:qx g [a0,a1,a2,a3,a4,a5] a0=32*qj g [a0,a1,a2,a3,a4,a5] a0 +
      (if qc g a0 a1 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a1 +
      (if qc g a0 a2 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a2 +
      (if qc g a0 a3 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a3 +
      (if qc g a0 a4 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a4 +
      (if qc g a0 a5 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a5:=by
    unfold qx;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a0 h0,Bool.false_eq_true,↓reduceIte,add_zero,hmul];ring
  have hv1:qx g [a0,a1,a2,a3,a4,a5] a1=32*qj g [a0,a1,a2,a3,a4,a5] a1 +
      (if qc g a0 a1 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a0 +
      (if qc g a1 a2 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a2 +
      (if qc g a1 a3 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a3 +
      (if qc g a1 a4 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a4 +
      (if qc g a1 a5 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a5:=by
    unfold qx;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a1 h1,hsymA a1 a0 h1 h0,Bool.false_eq_true,↓reduceIte,add_zero,hmul];ring
  have hv2:qx g [a0,a1,a2,a3,a4,a5] a2=32*qj g [a0,a1,a2,a3,a4,a5] a2 +
      (if qc g a0 a2 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a0 +
      (if qc g a1 a2 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a1 +
      (if qc g a2 a3 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a3 +
      (if qc g a2 a4 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a4 +
      (if qc g a2 a5 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a5:=by
    unfold qx;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a2 h2,hsymA a2 a0 h2 h0,hsymA a2 a1 h2 h1,Bool.false_eq_true,↓reduceIte,add_zero,hmul];ring
  have hv3:qx g [a0,a1,a2,a3,a4,a5] a3=32*qj g [a0,a1,a2,a3,a4,a5] a3 +
      (if qc g a0 a3 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a0 +
      (if qc g a1 a3 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a1 +
      (if qc g a2 a3 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a2 +
      (if qc g a3 a4 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a4 +
      (if qc g a3 a5 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a5:=by
    unfold qx;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a3 h3,hsymA a3 a0 h3 h0,hsymA a3 a1 h3 h1,hsymA a3 a2 h3 h2,Bool.false_eq_true,↓reduceIte,add_zero,hmul];ring
  have hv4:qx g [a0,a1,a2,a3,a4,a5] a4=32*qj g [a0,a1,a2,a3,a4,a5] a4 +
      (if qc g a0 a4 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a0 +
      (if qc g a1 a4 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a1 +
      (if qc g a2 a4 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a2 +
      (if qc g a3 a4 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a3 +
      (if qc g a4 a5 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a5:=by
    unfold qx;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a4 h4,hsymA a4 a0 h4 h0,hsymA a4 a1 h4 h1,hsymA a4 a2 h4 h2,hsymA a4 a3 h4 h3,Bool.false_eq_true,↓reduceIte,add_zero,hmul];ring
  have hv5:qx g [a0,a1,a2,a3,a4,a5] a5=32*qj g [a0,a1,a2,a3,a4,a5] a5 +
      (if qc g a0 a5 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a0 +
      (if qc g a1 a5 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a1 +
      (if qc g a2 a5 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a2 +
      (if qc g a3 a5 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a3 +
      (if qc g a4 a5 then 1 else 0)*qj g [a0,a1,a2,a3,a4,a5] a4:=by
    unfold qx;simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hlooA a5 h5,hsymA a5 a0 h5 h0,hsymA a5 a1 h5 h1,hsymA a5 a2 h5 h2,hsymA a5 a3 h5 h3,hsymA a5 a4 h5 h4,Bool.false_eq_true,↓reduceIte,add_zero,hmul];ring
  rw[hv0,hv1,hv2,hv3,hv4,hv5,hd0,hd1,hd2,hd3,hd4,hd5,kF]
  simp only[List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,jN];ring
def zY {α:Type} (f:α→ Option Nat):List α→ Option Nat
  | []=>none
  | x :: xs=>match f x with | some c=>some c | none=>zY f xs
lemma xc {α:Type} {f:α→ Option Nat} {L:List α} {c:Nat}
    (h:zY f L=some c):∃ x∈ L,f x=some c:=by
  induction L with
  | nil=>simp[zY] at h
  | cons a as ih =>
    unfold zY at h
    cases hf:f a with
    | some v=>simp only[hf,Option.some.injEq] at h;subst h;exact ⟨a,List.mem_cons_self ..,hf⟩
    | none=>simp only[hf] at h;obtain ⟨x,hx,hfx⟩:=ih h;exact ⟨x,List.mem_cons_of_mem _ hx,hfx⟩
def vu (g σ dσPack s0 s1 s2 s3 s4 s5 dg0 dg1 dg2 dg3 dg4 dg5:Nat):Option Nat :=
  let S:=[s0,s1,s2,s3,s4,s5]
  let dσ0:=dσPack%8;let dσ1:=(dσPack/8)%8;let dσ2:=(dσPack/64)%8
  let dσ3:=(dσPack/512)%8;let dσ4:=(dσPack/4096)%8;let dσ5:=dσPack/32768
  let degOf (v:Nat):Nat :=
    if v==s0 then dg0 else if v==s1 then dg1 else if v==s2 then dg2
    else if v==s3 then dg3 else if v==s4 then dg4 else dg5
  zY (fun v0=>if degOf v0 != dσ0 then none else
  zY (fun v1=>if v1==v0||degOf v1 != dσ1||qc g v1 v0 != qc σ 1 0 then none else
  zY (fun v2=>if v2==v0||v2==v1||degOf v2 != dσ2||qc g v2 v0 != qc σ 2 0||qc g v2 v1 != qc σ 2 1 then none else
  zY (fun v3=>if v3==v0||v3==v1||v3==v2||degOf v3 != dσ3 ||
      qc g v3 v0 != qc σ 3 0||qc g v3 v1 != qc σ 3 1||qc g v3 v2 != qc σ 3 2 then none else
  zY (fun v4=>if v4==v0||v4==v1||v4==v2||v4==v3||degOf v4 != dσ4 ||
      qc g v4 v0 != qc σ 4 0||qc g v4 v1 != qc σ 4 1||qc g v4 v2 != qc σ 4 2||qc g v4 v3 != qc σ 4 3 then none else
  zY (fun v5=>if v5==v0||v5==v1||v5==v2||v5==v3||v5==v4||degOf v5 != dσ5 ||
      qc g v5 v0 != qc σ 5 0||qc g v5 v1 != qc σ 5 1||qc g v5 v2 != qc σ 5 2 ||
      qc g v5 v3 != qc σ 5 3||qc g v5 v4 != qc σ 5 4 then none else
      some (v0+8*(v1+8*(v2+8*(v3+8*(v4+8*v5)))))) S) S) S) S) S) S
lemma zH {α:Type} {c:Bool} {L:List α} {f:α→ Option Nat} {r:Nat}
    (h:(if c then none else zY f L)=some r):c=false∧∃ x∈ L,f x=some r:=by
  cases hc:c with
  | true=>simp[hc] at h
  | false=>simp only[hc,Bool.false_eq_true,↓reduceIte] at h;exact ⟨rfl,xc h⟩
lemma yz {c:Bool} {a r:Nat}
    (h:(if c then none else some a)=some r):c=false∧a=r:=by
  cases hc:c with
  | true=>simp[hc] at h
  | false=>simp only[hc,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at h;exact ⟨rfl,h⟩
lemma yA {a0 a1 a2 a3 a4 a5:Nat}
    (h0:a0<8) (h1:a1<8) (h2:a2<8) (h3:a3<8) (h4:a4<8) (h5:a5<8) :
    let c:=a0+8*(a1+8*(a2+8*(a3+8*(a4+8*a5))))
    qg c 0=a0∧qg c 1=a1∧qg c 2=a2 ∧
    qg c 3=a3∧qg c 4=a4∧qg c 5=a5:=by
  have step:∀ a b:Nat,a<8→ (a+8*b)%8=a∧(a+8*b)/8=b:=fun a b ha =>
    ⟨by rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha],
     by rw[Nat.add_mul_div_left _ _ (by decide:0<8),Nat.div_eq_of_lt ha,Nat.zero_add]⟩
  dsimp only[qg]
  have q0:Nat.pow 2 (3*0)=1:=rfl;have q1:Nat.pow 2 (3*1)=8:=rfl
  have q2:Nat.pow 2 (3*2)=8*8:=rfl;have q3:Nat.pow 2 (3*3)=8*(8*8):=rfl
  have q4:Nat.pow 2 (3*4)=8*(8*(8*8)):=rfl;have q5:Nat.pow 2 (3*5)=8*(8*(8*(8*8))):=rfl
  rw[q0,q1,q2,q3,q4,q5,Nat.div_one]
  simp only[← Nat.div_div_eq_div_mul,(step a0 _ h0).1,(step a0 _ h0).2,
    (step a1 _ h1).1,(step a1 _ h1).2,(step a2 _ h2).1,(step a2 _ h2).2,
    (step a3 _ h3).1,(step a3 _ h3).2,(step a4 _ h4).1,(step a4 _ h4).2,Nat.mod_eq_of_lt h5,and_self]
lemma xV {g σ dσPack s0 s1 s2 s3 s4 s5 dg0 dg1 dg2 dg3 dg4 dg5 code:Nat}
    (hsym:qd 8 g=true) (hsymσ:qd 6 σ=true)
    (hnd:([s0,s1,s2,s3,s4,s5]:List Nat).Nodup)
    (hlt:∀ x∈([s0,s1,s2,s3,s4,s5]:List Nat),x<8)
    (h:vu g σ dσPack s0 s1 s2 s3 s4 s5 dg0 dg1 dg2 dg3 dg4 dg5=some code) :
    ∃ r:Fin 6↪Fin 8,
      (∀ i:Fin 6,(r i).val=qg code i.val) ∧
      Finset.univ.image r=(([s0,s1,s2,s3,s4,s5]:List Nat).pmap Fin.mk hlt).toFinset ∧
      ∀ i j:Fin 6,(qa 8 g).Adj (r i) (r j)↔(qa 6 σ).Adj i j:=by
  unfold vu at h
  obtain ⟨v0,hv0,h1⟩:=xc h
  obtain ⟨_,v1,hv1,h2⟩:=zH h1
  obtain ⟨c1,v2,hv2,h3⟩:=zH h2
  obtain ⟨c2,v3,hv3,h4⟩:=zH h3
  obtain ⟨c3,v4,hv4,h5⟩:=zH h4
  obtain ⟨c4,v5,hv5,h6⟩:=zH h5
  obtain ⟨c5,rfl⟩:=yz h6
  simp only[Bool.or_eq_false_iff,beq_eq_false_iff_ne,bne_eq_false_iff_eq] at c1 c2 c3 c4 c5
  obtain ⟨⟨hne10,_⟩,ha10⟩:=c1
  obtain ⟨⟨⟨⟨hne20,hne21⟩,_⟩,ha20⟩,ha21⟩:=c2
  obtain ⟨⟨⟨⟨⟨⟨hne30,hne31⟩,hne32⟩,_⟩,ha30⟩,ha31⟩,ha32⟩:=c3
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hne40,hne41⟩,hne42⟩,hne43⟩,_⟩,ha40⟩,ha41⟩,ha42⟩,ha43⟩:=c4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne50,hne51⟩,hne52⟩,hne53⟩,hne54⟩,_⟩,ha50⟩,ha51⟩,ha52⟩,ha53⟩,ha54⟩:=c5
  have hlt0:v0<8:=hlt v0 hv0;have hlt1:v1<8:=hlt v1 hv1;have hlt2:v2<8:=hlt v2 hv2
  have hlt3:v3<8:=hlt v3 hv3;have hlt4:v4<8:=hlt v4 hv4;have hlt5:v5<8:=hlt v5 hv5
  let f:Fin 6→ Fin 8:=fun i=>match i.val with
    | 0=>⟨v0,hlt0⟩ | 1=>⟨v1,hlt1⟩ | 2=>⟨v2,hlt2⟩ | 3=>⟨v3,hlt3⟩ | 4=>⟨v4,hlt4⟩ | _=>⟨v5,hlt5⟩
  have hinj_lt:∀ i j:Fin 6,j.val< i.val→ (f i).val≠(f j).val:=by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
    interval_cases i <;> interval_cases j <;>
      first | omega | exact hne10 | exact hne20 | exact hne21 | exact hne30 | exact hne31 | exact hne32 | exact hne40 | exact hne41 | exact hne42 | exact hne43 | exact hne50 | exact hne51 | exact hne52 | exact hne53 | exact hne54
  have hinj:Function.Injective f:=fun i j hij=>by
    rcases Nat.lt_trichotomy i.val j.val with hlt_ij | heq_ij | hgt_ij
    · exact absurd (congrArg Fin.val hij).symm (hinj_lt j i hlt_ij)
    · exact Fin.ext heq_ij
    · exact absurd (congrArg Fin.val hij) (hinj_lt i j hgt_ij)
  refine ⟨⟨f,hinj⟩,?_,?_,?_⟩
  · have hdp:=yA hlt0 hlt1 hlt2 hlt3 hlt4 hlt5
    rintro ⟨i,hi⟩
    interval_cases i
    · exact hdp.1.symm
    · exact hdp.2.1.symm
    · exact hdp.2.2.1.symm
    · exact hdp.2.2.2.1.symm
    · exact hdp.2.2.2.2.1.symm
    · exact hdp.2.2.2.2.2.symm
  · have hsub:Finset.univ.image (⟨f,hinj⟩:Fin 6↪Fin 8)⊆(([s0,s1,s2,s3,s4,s5]:List Nat).pmap Fin.mk hlt).toFinset:=by
      intro x hx;rcases mem_image.1 hx with ⟨i,_,rfl⟩
      rw[List.mem_toFinset,List.mem_pmap]
      fin_cases i
      · exact ⟨v0,hv0,rfl⟩
      · exact ⟨v1,hv1,rfl⟩
      · exact ⟨v2,hv2,rfl⟩
      · exact ⟨v3,hv3,rfl⟩
      · exact ⟨v4,hv4,rfl⟩
      · exact ⟨v5,hv5,rfl⟩
    have hcard:(Finset.univ.image (⟨f,hinj⟩:Fin 6↪Fin 8)).card =
        (([s0,s1,s2,s3,s4,s5]:List Nat).pmap Fin.mk hlt).toFinset.card:=by
      rw[card_image_of_injective _ (⟨f,hinj⟩:Fin 6↪Fin 8).injective,card_univ,Fintype.card_fin]
      have hnd_p:(([s0,s1,s2,s3,s4,s5]:List Nat).pmap Fin.mk hlt).Nodup :=
        List.Nodup.pmap (fun _ _ _ _ h=>Fin.mk.inj h) hnd
      rw[List.toFinset_card_of_nodup hnd_p,List.length_pmap];rfl
    exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  · have hadj_gt:∀ i j:Fin 6,j.val< i.val→ qc g (f i).val (f j).val=qc σ i.val j.val:=by
      rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
      interval_cases i <;> interval_cases j <;>
        first | omega | exact ha10 | exact ha20 | exact ha21 | exact ha30 | exact ha31 | exact ha32 | exact ha40 | exact ha41 | exact ha42 | exact ha43 | exact ha50 | exact ha51 | exact ha52 | exact ha53 | exact ha54
    intro i j
    rcases Nat.lt_trichotomy i.val j.val with hlt_ij | heq_ij | hgt_ij
    · rw[(qa 8 g).adj_comm,(qa 6 σ).adj_comm,qi hsym,qi hsymσ]
      exact iff_of_eq (congrArg (·=true) (hadj_gt j i hlt_ij))
    · have:i=j:=Fin.ext heq_ij;subst this
      exact ⟨fun h=>absurd h ((qa 8 g).loopless.irrefl _),fun h=>absurd h ((qa 6 σ).loopless.irrefl _)⟩
    · rw[qi hsym,qi hsymσ]
      exact iff_of_eq (congrArg (·=true) (hadj_gt i j hgt_ij))
def qC (w i:Nat):Nat:=(w/ Nat.pow 2 (4*i))%16
def qp (w i:Nat):Int:=(qC w i:Int)
def zi (a b:Nat):Nat:=a*b+(8- a)*(8- b)
lemma yj {a b:Nat} (ha:a≤8) (hb:b≤8) :
    (zi a b:Int)=qm (a:Int) (b:Int):=by
  unfold zi qm
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_sub hb]
  push_cast;ring
def qf (m:Fin 6→ Bool):Nat :=
  ∑ i:Fin 6,if m i then 2^ i.val else 0
def jE (g e0 e1 e2 e3 e4 e5 u:Nat):Nat :=
  (if qc g u e0 then 1 else 0)+(if qc g u e1 then 2 else 0) +
  (if qc g u e2 then 4 else 0)+(if qc g u e3 then 8 else 0) +
  (if qc g u e4 then 16 else 0)+(if qc g u e5 then 32 else 0)
lemma yk (g e0 e1 e2 e3 e4 e5 u:Nat):jE g e0 e1 e2 e3 e4 e5 u<64:=by
  unfold jE;split_ifs <;> omega
def zP (B pPack poutPack:Nat) (rrConst:Int) (ed:Bool) (m0 m1:Nat):Int :=
  qb m0 fun m0=>qb m1 fun m1 =>
  qb (qC poutPack m0) fun pm0=>qb (qC poutPack m1) fun pm1 =>
  qb (
    (if ed then 684*zi pm0 pm1 else 0) +
    ((if m0%2==1 then 38*zi (qC pPack 0) pm0 else 0) +
     (if (m0/2)%2==1 then 38*zi (qC pPack 1) pm0 else 0) +
     (if (m0/4)%2==1 then 38*zi (qC pPack 2) pm0 else 0) +
     (if (m0/8)%2==1 then 38*zi (qC pPack 3) pm0 else 0) +
     (if (m0/16)%2==1 then 38*zi (qC pPack 4) pm0 else 0) +
     (if (m0/32)%2==1 then 38*zi (qC pPack 5) pm0 else 0)) +
    ((if m1%2==1 then 38*zi (qC pPack 0) pm1 else 0) +
     (if (m1/2)%2==1 then 38*zi (qC pPack 1) pm1 else 0) +
     (if (m1/4)%2==1 then 38*zi (qC pPack 2) pm1 else 0) +
     (if (m1/8)%2==1 then 38*zi (qC pPack 3) pm1 else 0) +
     (if (m1/16)%2==1 then 38*zi (qC pPack 4) pm1 else 0) +
     (if (m1/32)%2==1 then 38*zi (qC pPack 5) pm1 else 0))) fun pos =>
  Int.ofNat pos+2*rrConst-128*(B:Int)
def vh (R pPack:Nat):Int :=
  ((List.range 6).map fun i =>
    ((List.range 6).map fun j=>if qc R i j then qm (qp pPack i) (qp pPack j) else 0).sum).sum
lemma kG {R:Nat} (hsymR:qd 6 R=true) (pPack:Nat) :
    vh R pPack=∑ i:Fin 6,∑ j:Fin 6,
      if (qa 6 R).Adj i j then qm (qp pPack i.val) (qp pPack j.val) else 0:=by
  unfold vh
  have h1:∀ f:Fin 6→ Int,(∑ i:Fin 6,f i)=((List.range 6).map fun i=>if h:i<6 then f ⟨i,h⟩ else 0).sum:=by
    intro f;rw[Fin.sum_univ_six];simp[List.range_succ];ring
  rw[h1];congr 1
  refine List.ext_getElem (by simp) fun i h1' h2'=>?_
  have hi:i<6:=by simp at h1';exact h1'
  simp only[List.getElem_map,List.getElem_range,hi,↓reduceDIte]
  rw[h1];congr 1
  refine List.ext_getElem (by simp) fun j h3 h4=>?_
  have hj:j<6:=by simp at h3;exact h3
  simp only[List.getElem_map,List.getElem_range,hj,↓reduceDIte,qi hsymR]
def zZ (m:Nat):Nat :=
  (m%2)+((m/2)%2)+((m/4)%2)+((m/8)%2)+((m/16)%2)+((m/32)%2)
lemma wm (b0 b1 b2 b3 b4 b5:Nat) (h0:b0<2) (h1:b1<2) (h2:b2<2) (h3:b3<2)
    (h4:b4<2) (h5:b5<2) :
    zZ ((if b0==1 then 1 else 0)+(if b1==1 then 2 else 0)+(if b2==1 then 4 else 0) +
      (if b3==1 then 8 else 0)+(if b4==1 then 16 else 0)+(if b5==1 then 32 else 0)) =
      b0+b1+b2+b3+b4+b5:=by
  interval_cases b0 <;> interval_cases b1 <;> interval_cases b2 <;> interval_cases b3 <;>
    interval_cases b4 <;> interval_cases b5 <;> rfl
lemma zQ {c:Nat} (hc:qt 6 c=true) (m:Nat) :
    zZ (qu c m)=zZ m:=by
  let b:Fin 6→ Nat:=fun j=>(m/ Nat.pow 2 j.val)%2
  have h1:zZ (qu c m)=∑ i:Fin 6,b (qn (s:=6) c i):=by
    unfold qu
    rw[wm _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),Fin.sum_univ_six]
    simp only[b,qF hc];rfl
  have h2:zZ m=∑ j:Fin 6,b j:=by
    unfold zZ;rw[Fin.sum_univ_six]
    have e0:m/ Nat.pow 2 ((0:Fin 6):Nat)=m:=by simp
    have e1:m/ Nat.pow 2 ((1:Fin 6):Nat)=m/2:=rfl
    have e2:m/ Nat.pow 2 ((2:Fin 6):Nat)=m/4:=rfl
    have e3:m/ Nat.pow 2 ((3:Fin 6):Nat)=m/8:=rfl
    have e4:m/ Nat.pow 2 ((4:Fin 6):Nat)=m/16:=rfl
    have e5:m/ Nat.pow 2 ((5:Fin 6):Nat)=m/32:=rfl
    simp only[b,e0,e1,e2,e3,e4,e5]
  rw[h1,h2];exact Equiv.sum_comp (qn (s:=6) c) b
def vi (R:Nat):Int :=
  ((List.range 6).map fun i =>
    ((List.range 6).map fun j=>if qc R i j then (1:Int) else 0).sum).sum
lemma kH {R:Nat} (hsymR:qd 6 R=true) :
    vi R=∑ i:Fin 6,∑ j:Fin 6,if (qa 6 R).Adj i j then (1:Int) else 0:=by
  unfold vi
  have h1:∀ f:Fin 6→ Int,(∑ i:Fin 6,f i)=((List.range 6).map fun i=>if h:i<6 then f ⟨i,h⟩ else 0).sum:=by
    intro f;rw[Fin.sum_univ_six];simp[List.range_succ];ring
  rw[h1];congr 1
  refine List.ext_getElem (by simp) fun i h1' h2'=>?_
  have hi:i<6:=by simp at h1';exact h1'
  simp only[List.getElem_map,List.getElem_range,hi,↓reduceDIte]
  rw[h1];congr 1
  refine List.ext_getElem (by simp) fun j h3 h4=>?_
  have hj:j<6:=by simp at h3;exact h3
  simp only[List.getElem_map,List.getElem_range,hj,↓reduceDIte,qi hsymR]
def jz (a b rrEd:Int) (ed:Bool) (m0 m1:Nat):Int :=
  if a==0&&b==0 then 0
  else a*((if ed then (684:Int) else 0)+38*((zZ m0:Int)+(zZ m1:Int))+2*rrEd)+2*b
lemma vj (c m:Nat):qu c m<64:=by
  unfold qu;split_ifs <;> omega
lemma x5 {c:Nat} (hc:qt 6 c=true) (a b rrEd:Int) (ed:Bool) (m0 m1:Nat) :
    jz a b rrEd ed (qu c m0) (qu c m1)=jz a b rrEd ed m0 m1:=by
  unfold jz;rw[zQ hc m0,zQ hc m1]
def vO (pPack poutPack:Nat):Bool :=
  (List.range 6).all (fun i=>qC pPack i==qC pPack 0) &&
  (List.range 64).all (fun m=>qC poutPack m==qC poutPack (Nat.pow 2 (zZ m)-1))
lemma jA (A b:Nat) (h:b<2):(if b==1 then A else 0)=A*b:=by
  interval_cases b <;> simp
lemma kK (A m:Nat) :
    (if m%2==1 then A else 0)+(if (m/2)%2==1 then A else 0)+(if (m/4)%2==1 then A else 0) +
    (if (m/8)%2==1 then A else 0)+(if (m/16)%2==1 then A else 0)+(if (m/32)%2==1 then A else 0) =
      A*zZ m:=by
  unfold zZ
  rw[jA A (m%2) (Nat.mod_lt _ (by decide)),jA A (m/2%2) (Nat.mod_lt _ (by decide)),
    jA A (m/4%2) (Nat.mod_lt _ (by decide)),jA A (m/8%2) (Nat.mod_lt _ (by decide)),
    jA A (m/16%2) (Nat.mod_lt _ (by decide)),jA A (m/32%2) (Nat.mod_lt _ (by decide))]
  ring
lemma vV {pPack poutPack:Nat} (h:vO pPack poutPack=true) (B:Nat) (rr:Int)
    (ed:Bool) (m0 m1:Nat) (h0:m0<64) (h1:m1<64) :
    zP B pPack poutPack rr ed m0 m1 =
      Int.ofNat ((if ed then 684*zi (qC poutPack (Nat.pow 2 (zZ m0)-1)) (qC poutPack (Nat.pow 2 (zZ m1)-1)) else 0) +
        38*zi (qC pPack 0) (qC poutPack (Nat.pow 2 (zZ m0)-1))*zZ m0 +
        38*zi (qC pPack 0) (qC poutPack (Nat.pow 2 (zZ m1)-1))*zZ m1)+2*rr-128*(B:Int):=by
  unfold vO at h
  simp only[Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨hP,hO⟩:=h
  unfold zP;simp only[qk]
  rw[hO m0 h0,hO m1 h1,hP 1 (by decide),hP 2 (by decide),hP 3 (by decide),hP 4 (by decide),hP 5 (by decide),
    kK,kK]
lemma x6 {pPack poutPack:Nat} (h:vO pPack poutPack=true) {c:Nat}
    (hc:qt 6 c=true) (B:Nat) (rr:Int) (ed:Bool) (m0 m1:Nat) (h0:m0<64) (h1:m1<64) :
    zP B pPack poutPack rr ed (qu c m0) (qu c m1) =
      zP B pPack poutPack rr ed m0 m1:=by
  rw[vV h B rr ed _ _ (vj c m0) (vj c m1),vV h B rr ed m0 m1 h0 h1,
    zQ hc m0,zQ hc m1]
def jF (vfN:Nat→ Nat→ Nat) (M m0 m1:Nat):Nat→ Nat→ Nat→ Int
  | 0,accP,accN=>Int.ofNat accP- Int.ofNat accN
  | k'+1,accP,accN =>
    qb (vfN k' m0) fun a=>qb (vfN k' m1) fun b =>
    qb (accP+a*a+b*b+36*a*b+38*M*M) fun accP' =>
    qb (accN+38*M*(a+b)) fun accN' =>
    jF vfN M m0 m1 k' accP' accN'
lemma vW (vfN:Nat→ Nat→ Nat) (M m0 m1:Nat) :
    ∀ k accP accN,jF vfN M m0 m1 k accP accN =
      (accP:Int)-(accN:Int)+∑ i∈ Finset.range k,
        (((vfN i m0:Int)-(M:Int))*((vfN i m0:Int)-(M:Int)) +
         ((vfN i m1:Int)-(M:Int))*((vfN i m1:Int)-(M:Int)) +
         36*((vfN i m0:Int)-(M:Int))*((vfN i m1:Int)-(M:Int)))
  | 0,accP,accN=>by simp[jF]
  | k'+1,accP,accN=>by
    unfold jF;simp only[qk,vW vfN M m0 m1 k',Finset.sum_range_succ]
    push_cast;ring
def q8 (B:Nat) (ebForRi:Int×Int×Int) (cutsForRi:List (Int×Nat×Nat×Int))
    (sosForRi:List (Nat×Nat×(Nat→ Nat→ Nat))) (ed:Bool) (m0 m1 c:Nat):Int :=
  qb (qu c m0) fun pm0 =>
  qb (qu c m1) fun pm1 =>
  let eVal:=jz ebForRi.1 ebForRi.2.1 ebForRi.2.2 ed pm0 pm1
  let cSum:=qr (fun x=>x.1*zP B x.2.1 x.2.2.1 x.2.2.2 ed pm0 pm1) cutsForRi 0
  let sSum:=qr (fun b=>8500800*jF b.2.2 b.2.1 pm0 pm1 b.1 0 0) sosForRi 0
  eVal+cSum+sSum
def jM (zm:FpTree) (r6Graph jf:Nat→ Nat)
    (zF:Nat→ Bool→ Nat→ Nat→ Int) (g:Nat)
    (t:Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8):Option Int :=
  let (s0,s1,s2,s3,s4,s5,u,v):=t
  let a0:=s0.val;let a1:=s1.val;let a2:=s2.val;let a3:=s3.val;let a4:=s4.val;let a5:=s5.val
  let p:=jD g a0 a1 a2 a3 a4 a5
  match zm.find p.1 with
  | none=>some 0
  | some ri =>
    qb (r6Graph ri) fun R =>
    match vu g R (jf ri) a0 a1 a2 a3 a4 a5 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 with
    | none=>none
    | some code =>
      qb (qg code 0) fun e0=>qb (qg code 1) fun e1 =>
      qb (qg code 2) fun e2=>qb (qg code 3) fun e3 =>
      qb (qg code 4) fun e4=>qb (qg code 5) fun e5 =>
      qb (jE g e0 e1 e2 e3 e4 e5 u.val) fun m0 =>
      qb (jE g e0 e1 e2 e3 e4 e5 v.val) fun m1 =>
      some (zF ri (qc g u.val v.val) m0 m1)
def vz (zm:FpTree) (r6Graph jf:Nat→ Nat)
    (zF:Nat→ Bool→ Nat→ Nat→ Int) (g:Nat):Option Int :=
  z7 (jM zm r6Graph jf zF g) qX 0
lemma xd {R:Nat} (hsymR:qd 6 R=true) :
    zU (qa 6 R)=zG R [0,1,2,3,4,5]:=by
  unfold zG zU;rw[zA]
  have huniv:(Finset.univ:Finset (Fin 6)).val=↑(List.finRange 6):=by ext x;simp[List.count_finRange]
  rw[huniv,Multiset.map_coe,Multiset.coe_sort]
  congr 3
  have hdegR:∀ i:Fin 6,qj R [0,1,2,3,4,5] i.val=∑ j:Fin 6,if (qa 6 R).Adj i j then 1 else 0:=fun i=>by
    rw[zI];unfold qj
    simp only[List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,qi hsymR];rfl
  have hvcR:∀ i:Fin 6,qx R [0,1,2,3,4,5] i.val=jr (qa 6 R) i:=fun i=>by
    unfold qx jr;rw[hdegR i];congr 1
    rw[zI]
    simp only[List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,qi hsymR];rfl
  simp only[List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,←hvcR];rfl
lemma xD (B:Nat) {g R code c:Nat} (hsym:qd 8 g=true)
    (hsymR:qd 6 R=true) (hpc:qt 6 c=true)
    (rC:Fin 6↪Fin 8) (hrC_val:∀ i:Fin 6,(rC i).val=qg code i.val)
    {u v:Fin 8} (huv:u≠v)
    (hcompl:(Finset.univ.image rC)ᶜ={u,v})
    (ebForRi:Int×Int×Int) (cutsForRi:List (Int×Nat×Nat×Int)) (sosForRi:List (Nat×Nat×(Nat→ Nat→ Nat)))
    (heb_ok:ebForRi.2.2=vi R)
    (hrr_ok:∀ x∈ cutsForRi,x.2.2.2=vh R x.2.1)
    (hbd_ok:∀ x∈ cutsForRi,(∀ i:Fin 6,qC x.2.1 i.val≤8)∧(∀ m:Fin 6→ Bool,qC x.2.2.1 (qf m)≤8)) :
    let G:=qa 8 g
    let r:=(qn (s:=6) c).toEmbedding.trans rC
    ((∑ u'∈(univ.image r)ᶜ,∑ v'∈((univ.image r)ᶜ).erase u',
        (ebForRi.1*((if G.Adj u' v' then (342:ℤ) else 0) +
          (∑ i:Fin 6,if G.Adj (r i) u' then (38:ℤ) else 0) +
          (∑ i:Fin 6,∑ j:Fin 6,if (qa 6 R).Adj i j then (1:ℤ) else 0))+ebForRi.2.1)) +
     (cutsForRi.map fun x=>x.1*∑ u'∈(univ.image r)ᶜ,∑ v'∈((univ.image r)ᶜ).erase u',
      ((if G.Adj u' v' then 342*qm (qp x.2.2.1 (qf fun i=>decide (G.Adj u' (r i))))
          (qp x.2.2.1 (qf fun i=>decide (G.Adj v' (r i)))) else 0) +
       (∑ i:Fin 6,if G.Adj (r i) u' then
          38*qm (qp x.2.1 i.val) (qp x.2.2.1 (qf fun j=>decide (G.Adj u' (r j)))) else 0) +
       (∑ i:Fin 6,∑ j:Fin 6,if (qa 6 R).Adj i j then
          qm (qp x.2.1 i.val) (qp x.2.1 j.val) else 0)-64*(B:ℤ))).sum +
     (sosForRi.map fun b=>8500800*∑ k:Fin b.1,
      ∑ p∈(univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
        ql 1 (p.1∩p.2).card *
          (((b.2.2 k.val (zf G r p.1):Int)-(b.2.1:Int)) *
           ((b.2.2 k.val (zf G r p.2):Int)-(b.2.1:Int)))).sum) =
    q8 B ebForRi cutsForRi sosForRi (qc g u.val v.val)
      (jE g (qg code 0) (qg code 1) (qg code 2) (qg code 3) (qg code 4) (qg code 5) u.val)
      (jE g (qg code 0) (qg code 1) (qg code 2) (qg code 3) (qg code 4) (qg code 5) v.val) c:=by
  intro G r
  have himg_r:(Finset.univ.image r)ᶜ={u,v}:=by
    have h1:Finset.univ.image r=Finset.univ.image rC:=by
      ext x;simp only[mem_image,mem_univ,true_and,r,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
      exact ⟨fun ⟨i,hi⟩=>⟨qn c i,hi⟩,fun ⟨j,hj⟩=>⟨(qn c).symm j,by simpa using hj⟩⟩
    rw[h1];exact hcompl
  have hm_base:∀ w:Fin 8,zf G rC {w} =
      jE g (qg code 0) (qg code 1) (qg code 2) (qg code 3) (qg code 4) (qg code 5) w.val:=fun w=>by
    unfold zf jE;rw[sum_singleton,Fin.sum_univ_six]
    simp only[G,qi hsym,hrC_val 0,hrC_val 1,hrC_val 2,hrC_val 3,hrC_val 4,hrC_val 5];rfl
  have hm_perm:∀ w:Fin 8,qf (fun i=>decide (G.Adj w (r i))) =
      qu c (jE g (qg code 0) (qg code 1) (qg code 2) (qg code 3) (qg code 4) (qg code 5) w.val):=fun w=>by
    rw[← hm_base w,←j0 rC hpc w]
    unfold qf zf;rw[sum_singleton]
    refine sum_congr rfl fun i _=>by simp[G,r]
  have hbit6:∀ w:Fin 8,∀ i:Fin 6,
      ((qf (fun j=>decide (G.Adj w (r j)))/2^ i.val)%2==1)=decide (G.Adj (r i) w):=by
    intro w i;unfold qf
    rw[jc (fun j=>decide (G.Adj w (r j))) i]
    by_cases h:G.Adj (r i) w
    · have h':G.Adj w (r i):=(G.adj_comm _ _).1 h;simp[h,h']
    · have h':¬ G.Adj w (r i):=fun h2=>h ((G.adj_comm _ _).1 h2);simp[h,h']
  have hadj_uv:G.Adj u v↔qc g u.val v.val=true:=qi hsym _ _
  have hadj_vu:G.Adj v u↔qc g u.val v.val=true:=by rw[G.adj_comm];exact hadj_uv
  unfold q8;simp only[qk,qO,zero_add]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  · rw[himg_r,vb huv,←hm_perm u,←hm_perm v,heb_ok,kH hsymR]
    unfold jz
    have hpop:∀ w:Fin 8,(zZ (qf fun j=>decide (G.Adj w (r j))):Int) =
        ∑ i:Fin 6,if G.Adj (r i) w then (1:Int) else 0:=by
      intro w
      unfold zZ
      rw[Fin.sum_univ_six]
      have hbn:∀ i:Fin 6,(((qf (fun j=>decide (G.Adj w (r j)))/2^ i.val)%2:Nat):Int) =
          if G.Adj (r i) w then (1:Int) else 0:=by
        intro i;unfold qf
        rw[jc (fun j=>decide (G.Adj w (r j))) i]
        by_cases h:G.Adj (r i) w
        · have h':G.Adj w (r i):=(G.adj_comm _ _).1 h;simp[h,h']
        · have h':¬ G.Adj w (r i):=fun h2=>h ((G.adj_comm _ _).1 h2);simp[h,h']
      have h0:=hbn 0;have h1:=hbn 1;have h2:=hbn 2;have h3:=hbn 3;have h4:=hbn 4;have h5:=hbn 5
      simp only[Fin.val_zero,pow_zero,Nat.div_one] at h0
      simp only[Fin.val_one,pow_one] at h1
      change ((qf (fun j=>decide (G.Adj w (r j)))/4%2:Nat):Int)=_ at h2
      change ((qf (fun j=>decide (G.Adj w (r j)))/8%2:Nat):Int)=_ at h3
      change ((qf (fun j=>decide (G.Adj w (r j)))/16%2:Nat):Int)=_ at h4
      change ((qf (fun j=>decide (G.Adj w (r j)))/32%2:Nat):Int)=_ at h5
      simp only[Nat.cast_add,h0,h1,h2,h3,h4,h5]
    have hsum34:∀ w:Fin 8,(∑ i:Fin 6,if G.Adj (r i) w then (38:Int) else 0) =
        38*(zZ (qf fun j=>decide (G.Adj w (r j))):Int):=fun w=>by
      rw[hpop w,Finset.mul_sum];refine sum_congr rfl fun i _=>by split_ifs <;> ring
    rw[hsum34 u,hsum34 v,hadj_uv,hadj_vu]
    by_cases hab0:ebForRi.1=0∧ebForRi.2.1=0
    · obtain ⟨ha0,hb0⟩:=hab0;simp[ha0,hb0]
    · have hcond:(ebForRi.1==0&&ebForRi.2.1==0)=false:=by
        rw[Bool.and_eq_false_iff];by_cases ha0:ebForRi.1=0
        · right;exact beq_false_of_ne (fun hb0=>hab0 ⟨ha0,hb0⟩)
        · left;exact beq_false_of_ne ha0
      simp only[hcond,Bool.false_eq_true,↓reduceIte]
      by_cases hed:qc g u.val v.val=true <;> simp[hed] <;> ring
  · apply congrArg List.sum;refine List.map_congr_left fun x hx=>?_
    apply congrArg (x.1*·)
    rw[himg_r,vb huv]
    unfold zP;simp only[qk,Int.ofNat_eq_natCast]
    rw[← hm_perm u,←hm_perm v,hrr_ok x hx,kG hsymR]
    obtain ⟨hbd_p,hbd_po⟩:=hbd_ok x hx
    have hpu:qC x.2.2.1 (qf fun i=>decide (G.Adj u (r i)))≤8:=hbd_po _
    have hpv:qC x.2.2.1 (qf fun i=>decide (G.Adj v (r i)))≤8:=hbd_po _
    have hwp_uv:(zi (qC x.2.2.1 (qf fun i=>decide (G.Adj u (r i))))
        (qC x.2.2.1 (qf fun i=>decide (G.Adj v (r i)))):Int) =
        qm (qp x.2.2.1 (qf fun i=>decide (G.Adj u (r i))))
          (qp x.2.2.1 (qf fun i=>decide (G.Adj v (r i)))):=yj hpu hpv
    have hwp_i:∀ (i:Nat) (hi:i<6) (w:Fin 8),
        (zi (qC x.2.1 i) (qC x.2.2.1 (qf fun j=>decide (G.Adj w (r j)))):Int) =
        qm (qp x.2.1 i) (qp x.2.2.1 (qf fun j=>decide (G.Adj w (r j)))):=fun i hi w =>
      yj (hbd_p ⟨i,hi⟩) (hbd_po _)
    have hcast_ite:∀ (b:Bool) (c:Nat) (v:Nat),
        ((if b=true then c*v else 0:Nat):Int)=if b=true then (c:Int)*(v:Int) else 0:=by
      intro b c v;cases b <;> simp
    simp only[Nat.cast_add,hcast_ite,hwp_uv,
      hwp_i 0 (by decide),hwp_i 1 (by decide),hwp_i 2 (by decide),
      hwp_i 3 (by decide),hwp_i 4 (by decide),hwp_i 5 (by decide)]
    simp only[Nat.cast_ofNat]
    have hsum_u:∀ w:Fin 8,
        (∑ i:Fin 6,if G.Adj (r i) w then 38*qm (qp x.2.1 i.val) (qp x.2.2.1 (qf fun j=>decide (G.Adj w (r j)))) else 0) =
        (if qf (fun j=>decide (G.Adj w (r j)))%2==1 then 38*qm (qp x.2.1 0) (qp x.2.2.1 (qf fun j=>decide (G.Adj w (r j)))) else 0) +
        (if qf (fun j=>decide (G.Adj w (r j)))/2%2==1 then 38*qm (qp x.2.1 1) (qp x.2.2.1 (qf fun j=>decide (G.Adj w (r j)))) else 0) +
        (if qf (fun j=>decide (G.Adj w (r j)))/4%2==1 then 38*qm (qp x.2.1 2) (qp x.2.2.1 (qf fun j=>decide (G.Adj w (r j)))) else 0) +
        (if qf (fun j=>decide (G.Adj w (r j)))/8%2==1 then 38*qm (qp x.2.1 3) (qp x.2.2.1 (qf fun j=>decide (G.Adj w (r j)))) else 0) +
        (if qf (fun j=>decide (G.Adj w (r j)))/16%2==1 then 38*qm (qp x.2.1 4) (qp x.2.2.1 (qf fun j=>decide (G.Adj w (r j)))) else 0) +
        (if qf (fun j=>decide (G.Adj w (r j)))/32%2==1 then 38*qm (qp x.2.1 5) (qp x.2.2.1 (qf fun j=>decide (G.Adj w (r j)))) else 0):=by
      intro w;rw[Fin.sum_univ_six]
      have h0:=hbit6 w 0;have h1:=hbit6 w 1;have h2:=hbit6 w 2
      have h3:=hbit6 w 3;have h4:=hbit6 w 4;have h5:=hbit6 w 5
      simp only[Fin.val_zero,pow_zero,Nat.div_one] at h0
      simp only[Fin.val_one,pow_one] at h1
      change (qf (fun j=>decide (G.Adj w (r j)))/4%2==1)=decide (G.Adj (r 2) w) at h2
      change (qf (fun j=>decide (G.Adj w (r j)))/8%2==1)=decide (G.Adj (r 3) w) at h3
      change (qf (fun j=>decide (G.Adj w (r j)))/16%2==1)=decide (G.Adj (r 4) w) at h4
      change (qf (fun j=>decide (G.Adj w (r j)))/32%2==1)=decide (G.Adj (r 5) w) at h5
      simp only[h0,h1,h2,h3,h4,h5,decide_eq_true_eq];rfl
    rw[hsum_u u,hsum_u v,hadj_uv,hadj_vu]
    by_cases hed:qc g u.val v.val=true
    · simp only[hed,↓reduceIte,jB];ring
    · simp only[hed,Bool.false_eq_true,↓reduceIte];ring
  · apply congrArg List.sum;refine List.map_congr_left fun b _=>?_
    apply congrArg (8500800*·)
    rw[vW,Int.natCast_zero,sub_self,zero_add,←Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _=>?_
    have hp1:({u,v}:Finset (Fin 8)).powersetCard 1={{u},{v}}:=by
      ext A;simp only[mem_powersetCard,mem_insert,mem_singleton,Finset.card_eq_one]
      constructor
      · rintro ⟨hsub,⟨w,rfl⟩⟩
        have hw:w∈({u,v}:Finset (Fin 8)):=hsub (mem_singleton_self w)
        simp only[mem_insert,mem_singleton] at hw
        rcases hw with rfl | rfl;exact Or.inl rfl;exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨by simp,⟨u,rfl⟩⟩
        · exact ⟨by simp,⟨v,rfl⟩⟩
    rw[himg_r,hp1,Finset.sum_product]
    have hne_s:({u}:Finset (Fin 8))≠{v}:=fun h=>huv (Finset.singleton_injective h)
    rw[sum_pair hne_s,sum_pair hne_s,sum_pair hne_s]
    have hdisj:(({u}:Finset (Fin 8))∩{v}).card=0:=by
      rw[card_eq_zero,Finset.eq_empty_iff_forall_notMem]
      intro x hx;rcases mem_inter.1 hx with ⟨h1,h2⟩
      exact huv ((mem_singleton.1 h1).symm.trans (mem_singleton.1 h2))
    have hdisj':(({v}:Finset (Fin 8))∩{u}).card=0:=by rw[Finset.inter_comm];exact hdisj
    have hself1:(({u}:Finset (Fin 8))∩{u}).card=1:=by simp
    have hself2:(({v}:Finset (Fin 8))∩{v}).card=1:=by simp
    have hw10:ql 1 0=18:=by decide
    have hw11:ql 1 1=1:=by decide
    rw[hself1,hself2,hdisj,hdisj',hw10,hw11]
    rw[← hm_base u,←hm_base v,←j0 rC hpc u,←j0 rC hpc v]
    ring
def jd:List Nat :=
  ([0,1,2,3,4,5]:List Nat).permutations'.map qq
lemma j3 (l:List Nat) (hlt:∀ x∈ l,x<8) :
    qq l<2^(3*l.length):=by
  induction l with
  | nil=>simp[qq]
  | cons x xs ih =>
    have hx:x<8:=hlt x (List.mem_cons_self ..)
    have hxs:=ih (fun y hy=>hlt y (List.mem_cons_of_mem _ hy))
    have hp:2^(3*(xs.length+1))=8*2^(3*xs.length):=by ring
    simp only[qq,List.length_cons,hp];omega
lemma vH:∀ c∈ jd,qt 6 c=true:=by
  intro c hc
  unfold jd at hc
  rcases List.mem_map.1 hc with ⟨L,hL,rfl⟩
  have hperm:L.Perm [0,1,2,3,4,5]:=List.mem_permutations'.1 hL
  have hlen:L.length=6:=hperm.length_eq
  have hnd:L.Nodup:=hperm.nodup_iff.2 (by decide)
  have hlt6:∀ x∈ L,x<6:=fun x hx=>by
    have:=hperm.subset hx;simp at this;omega
  have hlt8:∀ x∈ L,x<8:=fun x hx=>by have:=hlt6 x hx;omega
  unfold qt
  simp only[qk,Bool.and_eq_true,List.all_eq_true,List.mem_range,bne_iff_ne,decide_eq_true_eq]
  refine ⟨by simpa [hlen] using j3 L hlt8,fun i hi=>?_⟩
  have hdi:qg (qq L) i=L[i]!:=q9 L hlt8 i (by omega)
  rw[hdi,getElem!_pos L i (by omega)]
  refine ⟨hlt6 _ (List.getElem_mem (by omega)),fun j hj=>?_⟩
  have hdj:qg (qq L) j=L[j]!:=q9 L hlt8 j (by omega)
  rw[hdj,getElem!_pos L j (by omega)]
  intro heq
  have:=(List.nodup_iff_injective_getElem.1 hnd) (a₁:=⟨i,by omega⟩) (a₂:=⟨j,by omega⟩) heq
  have:i=j:=congrArg Fin.val this
  omega
lemma xW:jd.Nodup:=by
  unfold jd
  have hnd_p:([0,1,2,3,4,5]:List Nat).permutations'.Nodup :=
    (List.permutations_perm_permutations' _).nodup_iff.1 (List.nodup_permutations _ (by decide))
  refine hnd_p.map_on ?_
  intro L1 hL1 L2 hL2 heq
  have hp1:L1.Perm [0,1,2,3,4,5]:=List.mem_permutations'.1 hL1
  have hp2:L2.Perm [0,1,2,3,4,5]:=List.mem_permutations'.1 hL2
  have hlen1:L1.length=6:=hp1.length_eq
  have hlen2:L2.length=6:=hp2.length_eq
  have hlt1:∀ x∈ L1,x<8:=fun x hx=>by have:=hp1.subset hx;simp at this;omega
  have hlt2:∀ x∈ L2,x<8:=fun x hx=>by have:=hp2.subset hx;simp at this;omega
  refine List.ext_getElem (by omega) fun i hi1 hi2=>?_
  have h1:=q9 L1 hlt1 i hi1
  have h2:=q9 L2 hlt2 i hi2
  rw[heq] at h1;rw[getElem!_pos L1 i hi1] at h1;rw[getElem!_pos L2 i hi2] at h2
  exact h1.symm.trans h2
lemma xr (f:Equiv.Perm (Fin 6)→ ℤ) :
    (∑ τ∈(univ:Finset (Equiv.Perm (Fin 6))).filter (qz (qa 6 0)),f τ) =
      (jd.map fun c=>f (qn (s:=6) c)).sum:=by
  rw[← List.sum_toFinset _ xW]
  let enc:Equiv.Perm (Fin 6)→ ℕ:=fun τ =>
    qq ((List.finRange 6).map fun i=>(τ i).val)
  have hinv_enc:∀ τ:Equiv.Perm (Fin 6),qn (s:=6) (enc τ)=τ:=by
    intro τ;ext i
    have hlt:∀ x∈(List.finRange 6).map (fun j:Fin 6=>(τ j).val),x<8:=by
      intro x hx;rcases List.mem_map.1 hx with ⟨j,_,rfl⟩;have:=(τ j).isLt;omega
    have hlen:((List.finRange 6).map (fun j:Fin 6=>(τ j).val)).length=6:=by simp
    have hdec:∀ (k:ℕ) (hk:k<6),qg (enc τ) k=(τ ⟨k,hk⟩).val:=by
      intro k hk
      have:=q9 _ hlt k (by rw[hlen];exact hk)
      simpa [enc,hk] using this
    have hpk:qt 6 (enc τ)=true:=by
      unfold qt
      simp only[qk,Bool.and_eq_true,List.all_eq_true,List.mem_range,bne_iff_ne,decide_eq_true_eq]
      refine ⟨by simpa [enc,hlen] using j3 _ hlt,fun a ha=>⟨by rw[hdec a ha];exact (τ ⟨a,ha⟩).isLt,fun b hb=>?_⟩⟩
      rw[hdec a ha,hdec b (by omega)]
      intro heq;have:=congrArg Fin.val (τ.injective (Fin.ext heq));simp at this;omega
    rw[qF hpk,hdec i.val i.isLt]
  refine Finset.sum_nbij' enc qn ?_ ?_ ?_ ?_ ?_
  · intro τ _
    rw[List.mem_toFinset];unfold jd;refine List.mem_map.2 ⟨_,List.mem_permutations'.2 ?_,rfl⟩
    have hnd1:((List.finRange 6).map fun i:Fin 6=>(τ i).val).Nodup :=
      (List.nodup_finRange 6).map fun a b h=>τ.injective (Fin.ext h)
    refine (List.perm_ext_iff_of_nodup hnd1 (by decide)).2 fun x=>?_
    simp only[List.mem_map,List.mem_finRange,true_and,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨i,rfl⟩;have:=(τ i).isLt;omega
    · intro hx;have hlt:x<6:=by omega
      exact ⟨τ.symm ⟨x,hlt⟩,by simp⟩
  · intro c _
    refine mem_filter.2 ⟨mem_univ _,fun i j=>?_⟩
    simp[qa,qc]
  · intro τ _;exact hinv_enc τ
  · intro c hc
    have hpc:=vH c (List.mem_toFinset.1 hc)
    have hbd:c<2^(3*6):=by
      unfold qt at hpc;simp only[Bool.and_eq_true,decide_eq_true_eq] at hpc;exact hpc.1
    dsimp only[enc]
    have hmap:((List.finRange 6).map fun i:Fin 6=>(qn (s:=6) c i).val) =
        (List.range 6).map (qg c):=by
      refine List.ext_getElem (by simp) fun i h1 _=>?_
      have hi:i<6:=by simpa using h1
      simp only[List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.cast_mk,qF hpc]
    rw[hmap,jj 6 c hbd]
  · intro τ _;rw[hinv_enc τ]
lemma x7 (B:Nat) (r6List:List Nat) (zm:FpTree) (r6Graph jf:Nat→ Nat)
    (r6Auts:Nat→ List Nat) (r6Fp:Nat→ Nat)
    (ebByRi:Nat→ Int×Int×Int)
    (cutsByRi:Nat→ List (Int×Nat×Nat×Int)) (sosByRi:Nat→ List (Nat×Nat×(Nat→ Nat→ Nat)))
    (zF:Nat→ Bool→ Nat→ Nat→ Int)
    (htree_ok:zm.bstOk 0 (2^49)=true)
    (htree_mem:∀ p∈ zm.toList,p.2∈ r6List∧p.1=r6Fp p.2)
    (htree_cov:∀ ri∈ r6List,(r6Fp ri,ri)∈ zm.toList)
    (hr6_sym:∀ ri∈ r6List,qd 6 (r6Graph ri)=true)
    (hr6_aut_perm:∀ ri∈ r6List,∀ c∈ r6Auts ri,qt 6 c=true)
    (hr6_aut_sum:∀ ri∈ r6List,∀ (f:Equiv.Perm (Fin 6)→ ℤ),
      (∑ τ∈(univ:Finset (Equiv.Perm (Fin 6))).filter (qz (qa 6 (r6Graph ri))),f τ) =
        ((r6Auts ri).map fun c=>f (qn (s:=6) c)).sum)
    (hr6_fp:∀ ri∈ r6List,r6Fp ri=zG (r6Graph ri) [0,1,2,3,4,5])
    (hr6_nodup:(r6List.map r6Fp).Nodup)
    (heb_ok:∀ ri∈ r6List,(ebByRi ri).2.2=vi (r6Graph ri))
    (hrr_ok:∀ ri∈ r6List,∀ x∈ cutsByRi ri,x.2.2.2=vh (r6Graph ri) x.2.1)
    (hbd_ok:∀ ri∈ r6List,∀ x∈ cutsByRi ri,(∀ i:Fin 6,qC x.2.1 i.val≤8)∧(∀ m:Fin 6→ Bool,qC x.2.2.1 (qf m)≤8))
    (hscore_ok:∀ ri∈ r6List,∀ ed m0 m1,m0<64→ m1<64 →
      zF ri ed m0 m1=qr (q8 B (ebByRi ri) (cutsByRi ri) (sosByRi ri) ed m0 m1) (r6Auts ri) 0)
    {g:Nat} (hsym:qd 8 g=true) {score:Int}
    (heval:vz zm r6Graph jf zF g=some score) :
    (r6List.map fun ri =>
      (∑ π:Equiv.Perm (Fin 8),
        qT (qa 6 (r6Graph ri)) (ebByRi ri).1 (ebByRi ri).2.1 ((qa 8 g).comap π)) +
      ((cutsByRi ri).map fun x=>x.1*∑ π:Equiv.Perm (Fin 8),
        ze B (qa 6 (r6Graph ri)) (fun i=>qp x.2.1 i.val)
          (fun m=>qp x.2.2.1 (qf m)) ((qa 8 g).comap π)).sum +
      ((sosByRi ri).map fun b=>8500800*∑ k:Fin b.1,∑ π:Equiv.Perm (Fin 8),
        qv (s:=6) (d:=1) rfl (qa 6 (r6Graph ri))
          (fun G S=>(b.2.2 k.val (zf G (Fin.castLEEmb (by decide)) S):Int)-(b.2.1:Int)) ((qa 8 g).comap π)).sum).sum =
      score:=by
  set G:=qa 8 g
  have hsub6:=kD
  let embOfSub6:Nat→ Finset (Fin 8)→ Option (Fin 6↪Fin 8):=fun ri S =>
    if h:∃ r:Fin 6↪Fin 8,Finset.univ.image r=S ∧
        ∀ i j:Fin 6,G.Adj (r i) (r j)↔(qa 6 (r6Graph ri)).Adj i j
    then some h.choose else none
  have h_some6:∀ ri,∀ S∈(univ:Finset (Fin 8)).powersetCard 6,∀ r0:Fin 6↪Fin 8,
      embOfSub6 ri S=some r0→ Finset.univ.image r0=S ∧
        ∀ i j:Fin 6,G.Adj (r0 i) (r0 j)↔(qa 6 (r6Graph ri)).Adj i j:=by
    intro ri S _ r0 hr0
    by_cases h:∃ r:Fin 6↪Fin 8,Finset.univ.image r=S ∧
        ∀ i j:Fin 6,G.Adj (r i) (r j)↔(qa 6 (r6Graph ri)).Adj i j
    · simp only[embOfSub6,h,↓reduceDIte,Option.some.injEq] at hr0;subst hr0;exact h.choose_spec
    · simp[embOfSub6,h] at hr0
  have h_none6:∀ ri,∀ S∈(univ:Finset (Fin 8)).powersetCard 6,embOfSub6 ri S=none →
      ¬ ∃ r:Fin 6↪Fin 8,Finset.univ.image r=S ∧
        ∀ i j:Fin 6,G.Adj (r i) (r j)↔(qa 6 (r6Graph ri)).Adj i j:=by
    intro ri S _ hno h;unfold embOfSub6 at hno;simp[h] at hno
  let riSubVal (ri:Nat) (t:Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8×Fin 8):Int :=
    match embOfSub6 ri {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1} with
    | none=>0
    | some r0 =>
      ∑ τ∈(univ:Finset (Equiv.Perm (Fin 6))).filter (qz (qa 6 (r6Graph ri))),
        let r:=τ.toEmbedding.trans r0
        ((∑ u∈(univ.image r)ᶜ,∑ v∈((univ.image r)ᶜ).erase u,
            ((ebByRi ri).1*((if G.Adj u v then (342:ℤ) else 0) +
              (∑ i:Fin 6,if G.Adj (r i) u then (38:ℤ) else 0) +
              (∑ i:Fin 6,∑ j:Fin 6,if (qa 6 (r6Graph ri)).Adj i j then (1:ℤ) else 0))+(ebByRi ri).2.1)) +
         ((cutsByRi ri).map fun x=>x.1 *
          ∑ u∈(univ.image r)ᶜ,∑ v∈((univ.image r)ᶜ).erase u,
            ((if G.Adj u v then 342*qm (qp x.2.2.1 (qf fun i=>decide (G.Adj u (r i))))
                (qp x.2.2.1 (qf fun i=>decide (G.Adj v (r i)))) else 0) +
             (∑ i:Fin 6,if G.Adj (r i) u then
                38*qm (qp x.2.1 i.val) (qp x.2.2.1 (qf fun j=>decide (G.Adj u (r j)))) else 0) +
             (∑ i:Fin 6,∑ j:Fin 6,if (qa 6 (r6Graph ri)).Adj i j then
                qm (qp x.2.1 i.val) (qp x.2.1 j.val) else 0)-64*(B:ℤ))).sum +
         ((sosByRi ri).map fun b=>8500800*∑ k:Fin b.1,
          ∑ p∈(univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
            ql 1 (p.1∩p.2).card *
              (((b.2.2 k.val (zf G r p.1):Int)-(b.2.1:Int)) *
               ((b.2.2 k.val (zf G r p.2):Int)-(b.2.1:Int)))).sum)
  have hri_eq:∀ ri∈ r6List,
      ((∑ π:Equiv.Perm (Fin 8),
        qT (qa 6 (r6Graph ri)) (ebByRi ri).1 (ebByRi ri).2.1 (G.comap π)) +
       ((cutsByRi ri).map fun x=>x.1*∑ π:Equiv.Perm (Fin 8),
        ze B (qa 6 (r6Graph ri)) (fun i=>qp x.2.1 i.val)
          (fun m=>qp x.2.2.1 (qf m)) (G.comap π)).sum +
       ((sosByRi ri).map fun b=>8500800*∑ k:Fin b.1,∑ π:Equiv.Perm (Fin 8),
        qv (s:=6) (d:=1) rfl (qa 6 (r6Graph ri))
          (fun G' S=>(b.2.2 k.val (zf G' (Fin.castLEEmb (by decide)) S):Int)-(b.2.1:Int)) (G.comap π)).sum) =
      (qX.map (riSubVal ri)).sum:=by
    intro ri _
    have heb_rw:(∑ π:Equiv.Perm (Fin 8),
        qT (qa 6 (r6Graph ri)) (ebByRi ri).1 (ebByRi ri).2.1 (G.comap π)) =
        (qX.map fun t=>match embOfSub6 ri {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1} with
          | none=>0
          | some r0=>∑ τ∈(univ:Finset (Equiv.Perm (Fin 6))).filter (qz (qa 6 (r6Graph ri))),
              let r:=τ.toEmbedding.trans r0
              ∑ u∈(univ.image r)ᶜ,∑ v∈((univ.image r)ᶜ).erase u,
                ((ebByRi ri).1*((if G.Adj u v then (342:ℤ) else 0) +
                  (∑ i:Fin 6,if G.Adj (r i) u then (38:ℤ) else 0) +
                  (∑ i:Fin 6,∑ j:Fin 6,if (qa 6 (r6Graph ri)).Adj i j then (1:ℤ) else 0))+(ebByRi ri).2.1)).sum:=by
      rw[yp,zh G (qa 6 (r6Graph ri)) _ (embOfSub6 ri) (h_some6 ri) (h_none6 ri)]
      rw[qs qX (fun t=>({t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1}:Finset (Fin 8)))
        _ _ hsub6.1 hsub6.2.1]
      congr 1;refine List.map_congr_left fun t _=>?_
      cases embOfSub6 ri {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1} <;> rfl
    have hcut_rw:∀ x:Int×Nat×Nat×Int,
        x.1*(∑ π:Equiv.Perm (Fin 8),ze B (qa 6 (r6Graph ri)) (fun i=>qp x.2.1 i.val)
          (fun m=>qp x.2.2.1 (qf m)) (G.comap π)) =
        (qX.map fun t=>match embOfSub6 ri {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1} with
          | none=>0
          | some r0=>∑ τ∈(univ:Finset (Equiv.Perm (Fin 6))).filter (qz (qa 6 (r6Graph ri))),
              let r:=τ.toEmbedding.trans r0
              x.1*∑ u∈(univ.image r)ᶜ,∑ v∈((univ.image r)ᶜ).erase u,
                ((if G.Adj u v then 342*qm (qp x.2.2.1 (qf fun i=>decide (G.Adj u (r i))))
                    (qp x.2.2.1 (qf fun i=>decide (G.Adj v (r i)))) else 0) +
                 (∑ i:Fin 6,if G.Adj (r i) u then
                    38*qm (qp x.2.1 i.val) (qp x.2.2.1 (qf fun j=>decide (G.Adj u (r j)))) else 0) +
                 (∑ i:Fin 6,∑ j:Fin 6,if (qa 6 (r6Graph ri)).Adj i j then
                    qm (qp x.2.1 i.val) (qp x.2.1 j.val) else 0)-64*(B:ℤ))).sum:=by
      intro x
      rw[yL,mul_sum,zh G (qa 6 (r6Graph ri)) _ (embOfSub6 ri) (h_some6 ri) (h_none6 ri)]
      rw[qs qX (fun t=>({t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1}:Finset (Fin 8)))
        _ _ hsub6.1 hsub6.2.1]
      congr 1;refine List.map_congr_left fun t _=>?_
      cases embOfSub6 ri {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1} <;> rfl
    have hsos_rw:∀ b:Nat×Nat×(Nat→ Nat→ Nat),
        8500800*(∑ k:Fin b.1,∑ π:Equiv.Perm (Fin 8),
          qv (s:=6) (d:=1) rfl (qa 6 (r6Graph ri))
            (fun G' S=>(b.2.2 k.val (zf G' (Fin.castLEEmb (by decide)) S):Int)-(b.2.1:Int)) (G.comap π)) =
        (qX.map fun t=>match embOfSub6 ri {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1} with
          | none=>0
          | some r0=>∑ τ∈(univ:Finset (Equiv.Perm (Fin 6))).filter (qz (qa 6 (r6Graph ri))),
              let r:=τ.toEmbedding.trans r0
              8500800*∑ k:Fin b.1,
                ∑ p∈(univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
                  ql 1 (p.1∩p.2).card *
                    (((b.2.2 k.val (zf G r p.1):Int)-(b.2.1:Int)) *
                     ((b.2.2 k.val (zf G r p.2):Int)-(b.2.1:Int)))).sum:=by
      intro b
      have hk:∀ k:Fin b.1,
          (∑ π:Equiv.Perm (Fin 8),qv (s:=6) (d:=1) rfl (qa 6 (r6Graph ri))
            (fun G' S=>(b.2.2 k.val (zf G' (Fin.castLEEmb (by decide)) S):Int)-(b.2.1:Int)) (G.comap π)) =
          ∑ r∈(univ:Finset (Fin 6↪Fin 8)).filter (fun r=>∀ i j:Fin 6,G.Adj (r i) (r j)↔(qa 6 (r6Graph ri)).Adj i j),
            ∑ p∈(univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
              ql 1 (p.1∩p.2).card *
                (((b.2.2 k.val (zf G r p.1):Int)-(b.2.1:Int)) *
                 ((b.2.2 k.val (zf G r p.2):Int)-(b.2.1:Int))):=fun k =>
        jC (s:=6) (d:=1) rfl G (qa 6 (r6Graph ri))
          (fun G' S=>(b.2.2 k.val (zf G' (Fin.castLEEmb (by decide)) S):Int)-(b.2.1:Int))
          (fun r S=>(b.2.2 k.val (zf G r S):Int)-(b.2.1:Int)) (fun g' S _=>by rw[xS])
      simp_rw[hk];rw[Finset.sum_comm,mul_sum,
        zh G (qa 6 (r6Graph ri)) _ (embOfSub6 ri) (h_some6 ri) (h_none6 ri)]
      rw[qs qX (fun t=>({t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1}:Finset (Fin 8)))
        _ _ hsub6.1 hsub6.2.1]
      congr 1;refine List.map_congr_left fun t _=>?_
      cases embOfSub6 ri {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1} <;> rfl
    rw[heb_rw];simp_rw[hcut_rw,hsos_rw]
    rw[js (cutsByRi ri) qX,js (sosByRi ri) qX]
    have hadd_list:∀ {α:Type} (L:List α) (f1 f2:α→ Int),(L.map f1).sum+(L.map f2).sum=(L.map fun x=>f1 x+f2 x).sum:=by
      intro α L f1 f2;induction L with | nil=>simp | cons a as ih=>simp only[List.map_cons,List.sum_cons];linarith
    rw[hadd_list qX,hadd_list qX]
    congr 1;refine List.map_congr_left fun t _=>?_
    unfold riSubVal
    cases embOfSub6 ri {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1} with
    | none=>simp
    | some r0 =>
      dsimp only
      have hswap_fin:∀ {α:Type} (L:List α) (T:Finset (Equiv.Perm (Fin 6))) (F:α→ Equiv.Perm (Fin 6)→ Int),
          (L.map fun a=>∑ τ∈ T,F a τ).sum=∑ τ∈ T,(L.map fun a=>F a τ).sum:=by
        intro α L T F;induction L with | nil=>simp | cons a as ih=>simp only[List.map_cons,List.sum_cons,ih,Finset.sum_add_distrib]
      rw[hswap_fin (cutsByRi ri),hswap_fin (sosByRi ri),←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  have hmap_ri:=List.map_congr_left fun ri hri=>hri_eq ri hri
  rw[hmap_ri,js r6List qX,←zero_add (List.map _ qX).sum]
  refine jK (jM zm r6Graph jf zF g)
    (fun t=>(r6List.map fun ri=>riSubVal ri t).sum) qX 0 score ?_ heval
  · intro t ht val hval
    have hok_t:=List.all_eq_true.1 hsub6.2.2 t ht
    simp only[Bool.and_eq_true,beq_iff_eq] at hok_t
    obtain ⟨hcompl_t,hnd_t⟩:=hok_t
    have hnd8:([t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.1.val,t.2.2.2.2.1.val,t.2.2.2.2.2.1.val,
        t.2.2.2.2.2.2.1.val,t.2.2.2.2.2.2.2.val]:List Nat).Nodup:=of_decide_eq_true hnd_t
    let Slist:=[t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.1.val,t.2.2.2.2.1.val,t.2.2.2.2.2.1.val]
    let Sset:Finset (Fin 8):={t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1}
    have hnd6:Slist.Nodup:=by
      simp only[Slist,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,not_false_eq_true,and_true] at hnd8 ⊢
      exact ⟨⟨hnd8.1.1,hnd8.1.2.1,hnd8.1.2.2.1,hnd8.1.2.2.2.1,hnd8.1.2.2.2.2.1⟩,
        ⟨hnd8.2.1.1,hnd8.2.1.2.1,hnd8.2.1.2.2.1,hnd8.2.1.2.2.2.1⟩,
        ⟨hnd8.2.2.1.1,hnd8.2.2.1.2.1,hnd8.2.2.1.2.2.1⟩,
        ⟨hnd8.2.2.2.1.1,hnd8.2.2.2.1.2.1⟩,hnd8.2.2.2.2.1.1⟩
    have huv:t.2.2.2.2.2.2.1≠t.2.2.2.2.2.2.2:=by
      simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,not_false_eq_true,and_true] at hnd8
      exact fun h=>hnd8.2.2.2.2.2.2 (congrArg Fin.val h)
    let enumS:Fin 6↪Fin 8:=⟨x2 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1,yR hnd6⟩
    have henum_img:Finset.univ.image enumS=Sset:=by
      ext x;simp only[mem_image,mem_univ,true_and,mem_insert,mem_singleton,Sset]
      constructor
      · rintro ⟨i,rfl⟩;fin_cases i <;> simp[enumS,x2]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
          first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩
    have hfpS:zU (G.comap enumS)=zG g Slist:=(xl hsym enumS).symm
    have hfp6:x4 g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.1.val=zG g Slist :=
      xq hsym t.1.isLt t.2.1.isLt t.2.2.1.isLt t.2.2.2.1.isLt t.2.2.2.2.1.isLt t.2.2.2.2.2.1.isLt
    have hzero_of_ne:∀ ri∈ r6List,r6Fp ri≠zG g Slist→ riSubVal ri t=0:=by
      intro ri hri hne
      have hfpR:zU (qa 6 (r6Graph ri))=r6Fp ri:=by
        rw[hr6_fp ri hri];exact xd (hr6_sym ri hri)
      have hno:=xk G (qa 6 (r6Graph ri)) Sset enumS henum_img
        (by rw[hfpS,hfpR];exact hne.symm)
      have hn:embOfSub6 ri Sset=none:=by unfold embOfSub6;simp[hno]
      dsimp only[riSubVal]
      rw[show ({t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1}:Finset (Fin 8))=Sset from rfl,hn]
    unfold jM at hval;dsimp only at hval
    rw[show (jD g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.1.val).1=zG g Slist from hfp6] at hval
    obtain ⟨hfind_some,hfind_none⟩:=FpTree.find_sound htree_ok (zG g Slist)
    cases hfind:zm.find (zG g Slist) with
    | none =>
      simp only[hfind,Option.some.injEq] at hval;subst hval
      have hne_all:=hfind_none hfind
      have hz:∀ r'∈ r6List,riSubVal r' t=0:=fun r' hr' =>
        hzero_of_ne r' hr' (hne_all (r6Fp r',r') (htree_cov r' hr'))
      have hmap0:r6List.map (fun r'=>riSubVal r' t)=r6List.map (fun _=>(0:Int)):=List.map_congr_left hz
      rw[hmap0];induction r6List <;> simp[*]
    | some ri =>
      obtain ⟨hri_mem,hri_fp_eq⟩:=htree_mem _ (hfind_some ri hfind)
      have hri_fp:r6Fp ri=zG g Slist:=hri_fp_eq.symm
      simp only[hfind,qk] at hval
      let fd:=jD g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.1.val
      cases hfe:vu g (r6Graph ri) (jf ri) t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.1.val
          fd.2.1 fd.2.2.1 fd.2.2.2.1 fd.2.2.2.2.1 fd.2.2.2.2.2.1 fd.2.2.2.2.2.2 with
      | none=>dsimp only[fd] at hfe;simp[hfe] at hval
      | some code =>
        dsimp only[fd] at hfe
        simp only[hfe,Option.some.injEq] at hval
        have hunique:(r6List.map fun r'=>riSubVal r' t).sum=riSubVal ri t:=by
          have hnodup_r6:r6List.Nodup:=List.Nodup.of_map r6Fp hr6_nodup
          have hne_other:∀ r'∈ r6List,r'≠ri→ riSubVal r' t=0:=by
            intro r' hr' hne'
            apply hzero_of_ne r' hr';intro heq_fp;rw[← hri_fp] at heq_fp
            exact hne' ((List.nodup_map_iff_inj_on hnodup_r6).1 hr6_nodup r' hr' ri hri_mem heq_fp)
          rw[← List.sum_toFinset _ hnodup_r6,Finset.sum_eq_single ri]
          · intro r' hr' hne';exact hne_other r' (List.mem_toFinset.1 hr') hne'
          · intro hnot;exact absurd (List.mem_toFinset.2 hri_mem) hnot
        rw[hunique]
        have hlt6:∀ x∈ Slist,x<8:=by
          intro x hx;simp only[Slist,List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Fin.isLt _
        obtain ⟨rC,hrC_val,hrC_img,hrC_adj⟩:=xV hsym (hr6_sym ri hri_mem) hnd6 hlt6 hfe
        have hrC_img':Finset.univ.image rC=Sset:=by rw[hrC_img];ext x;simp[Slist,Sset,Fin.ext_iff]
        have hex_r:∃ r:Fin 6↪Fin 8,Finset.univ.image r=Sset ∧
            ∀ i j:Fin 6,G.Adj (r i) (r j)↔(qa 6 (r6Graph ri)).Adj i j:=⟨rC,hrC_img',hrC_adj⟩
        have hsome_r:∃ r0,embOfSub6 ri Sset=some r0:=by unfold embOfSub6;simp only[hex_r,↓reduceDIte];exact ⟨_,rfl⟩
        obtain ⟨r0,hr0⟩:=hsome_r
        obtain ⟨hr0S,hr0Adj⟩:=h_some6 ri Sset (by rw[← hsub6.2.1];exact List.mem_toFinset.2 (List.mem_map.2 ⟨t,ht,rfl⟩)) r0 hr0
        have hmem_c:∀ i:Fin 6,∃ j:Fin 6,rC j=r0 i:=by
          intro i;rcases mem_image.1 (hrC_img'.symm ▸ hr0S ▸ mem_image_of_mem r0 (mem_univ i)) with ⟨j,_,hj⟩;exact ⟨j,hj⟩
        let ρ:Equiv.Perm (Fin 6):=Equiv.ofBijective (fun i=>(hmem_c i).choose)
          (Finite.injective_iff_bijective.1 fun a b hab =>
            r0.injective ((hmem_c a).choose_spec.symm.trans ((congrArg rC hab).trans (hmem_c b).choose_spec)))
        have hρ_eq:ρ.toEmbedding.trans rC=r0:=by
          apply DFunLike.ext;intro i
          simp only[Function.Embedding.trans_apply,Equiv.coe_toEmbedding,ρ,Equiv.ofBijective_apply]
          exact (hmem_c i).choose_spec
        have hρ_aut:qz (qa 6 (r6Graph ri)) ρ:=by
          intro i j;rw[← hrC_adj,←hr0Adj];simp only[← hρ_eq,Function.Embedding.trans_apply,Equiv.coe_toEmbedding];rfl
        unfold riSubVal;simp only[show {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1}=Sset from rfl,hr0]
        have hreidx:(∑ τ∈(univ:Finset (Equiv.Perm (Fin 6))).filter (qz (qa 6 (r6Graph ri))),
            let r:=τ.toEmbedding.trans r0
            ((∑ u∈(univ.image r)ᶜ,∑ v∈((univ.image r)ᶜ).erase u,
                ((ebByRi ri).1*((if G.Adj u v then (342:ℤ) else 0) +
                  (∑ i:Fin 6,if G.Adj (r i) u then (38:ℤ) else 0) +
                  (∑ i:Fin 6,∑ j:Fin 6,if (qa 6 (r6Graph ri)).Adj i j then (1:ℤ) else 0))+(ebByRi ri).2.1)) +
             ((cutsByRi ri).map fun x=>x.1*∑ u∈(univ.image r)ᶜ,∑ v∈((univ.image r)ᶜ).erase u,
              ((if G.Adj u v then 342*qm (qp x.2.2.1 (qf fun i=>decide (G.Adj u (r i))))
                  (qp x.2.2.1 (qf fun i=>decide (G.Adj v (r i)))) else 0) +
               (∑ i:Fin 6,if G.Adj (r i) u then
                  38*qm (qp x.2.1 i.val) (qp x.2.2.1 (qf fun j=>decide (G.Adj u (r j)))) else 0) +
               (∑ i:Fin 6,∑ j:Fin 6,if (qa 6 (r6Graph ri)).Adj i j then
                  qm (qp x.2.1 i.val) (qp x.2.1 j.val) else 0)-64*(B:ℤ))).sum +
             ((sosByRi ri).map fun b=>8500800*∑ k:Fin b.1,
              ∑ p∈(univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
                ql 1 (p.1∩p.2).card *
                  (((b.2.2 k.val (zf G r p.1):Int)-(b.2.1:Int)) *
                   ((b.2.2 k.val (zf G r p.2):Int)-(b.2.1:Int)))).sum)) =
          ∑ τ∈(univ:Finset (Equiv.Perm (Fin 6))).filter (qz (qa 6 (r6Graph ri))),
            let r:=τ.toEmbedding.trans rC
            ((∑ u∈(univ.image r)ᶜ,∑ v∈((univ.image r)ᶜ).erase u,
                ((ebByRi ri).1*((if G.Adj u v then (342:ℤ) else 0) +
                  (∑ i:Fin 6,if G.Adj (r i) u then (38:ℤ) else 0) +
                  (∑ i:Fin 6,∑ j:Fin 6,if (qa 6 (r6Graph ri)).Adj i j then (1:ℤ) else 0))+(ebByRi ri).2.1)) +
             ((cutsByRi ri).map fun x=>x.1*∑ u∈(univ.image r)ᶜ,∑ v∈((univ.image r)ᶜ).erase u,
              ((if G.Adj u v then 342*qm (qp x.2.2.1 (qf fun i=>decide (G.Adj u (r i))))
                  (qp x.2.2.1 (qf fun i=>decide (G.Adj v (r i)))) else 0) +
               (∑ i:Fin 6,if G.Adj (r i) u then
                  38*qm (qp x.2.1 i.val) (qp x.2.2.1 (qf fun j=>decide (G.Adj u (r j)))) else 0) +
               (∑ i:Fin 6,∑ j:Fin 6,if (qa 6 (r6Graph ri)).Adj i j then
                  qm (qp x.2.1 i.val) (qp x.2.1 j.val) else 0)-64*(B:ℤ))).sum +
             ((sosByRi ri).map fun b=>8500800*∑ k:Fin b.1,
              ∑ p∈(univ.image r)ᶜ.powersetCard 1 ×ˢ (univ.image r)ᶜ.powersetCard 1,
                ql 1 (p.1∩p.2).card *
                  (((b.2.2 k.val (zf G r p.1):Int)-(b.2.1:Int)) *
                   ((b.2.2 k.val (zf G r p.2):Int)-(b.2.1:Int)))).sum):=by
          refine Finset.sum_nbij' (fun τ=>ρ*τ) (fun τ=>ρ⁻¹*τ) ?_ ?_ ?_ ?_ ?_
          · intro τ hτ;exact mem_filter.2 ⟨mem_univ _,zL hρ_aut (mem_filter.1 hτ).2⟩
          · intro τ hτ;exact mem_filter.2 ⟨mem_univ _,zL (vn hρ_aut) (mem_filter.1 hτ).2⟩
          · intro τ _;simp
          · intro τ _;simp
          · intro τ _;have hc:(ρ*τ).toEmbedding.trans rC=τ.toEmbedding.trans r0:=by
              ext i;simp only[Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.Perm.mul_apply,←hρ_eq]
            rw[hc]
        rw[hreidx,hr6_aut_sum ri hri_mem]
        rw[← hval,hscore_ok ri hri_mem _ _ _ (yk ..) (yk ..),qO,zero_add]
        exact congrArg List.sum (List.map_congr_left fun c hc=>by
          have hpc:qt 6 c=true:=hr6_aut_perm ri hri_mem c hc
          exact xD B hsym (hr6_sym ri hri_mem) hpc rC hrC_val huv
            (hrC_img'.symm ▸ hcompl_t) (ebByRi ri) (cutsByRi ri) (sosByRi ri)
            (heb_ok ri hri_mem) (hrr_ok ri hri_mem) (hbd_ok ri hri_mem))
lemma xu {k:ℕ} (hk:0< k) (f:Fin k→ Bool) :
    (∑ i:Fin k,if f i then 2^ i.val else 0)<2^ k:=by
  calc _≤ ∑ i:Fin k,2^ i.val:=sum_le_sum fun i _=>by split_ifs <;> simp
    _=∑ m∈ Finset.range k,2^ m:=by
        refine Finset.sum_nbij' (fun i=>i.val) (fun m=>if h:m< k then ⟨m,h⟩ else ⟨0,hk⟩) ?_ ?_ ?_ ?_ ?_
        · intro i _;exact mem_range.2 i.isLt
        · intro _ _;exact mem_univ _
        · intro i _;simp[i.isLt]
        · intro m hm;simp[mem_range.1 hm]
        · intro _ _;rfl
    _<2^ k:=by
        have h1:=Nat.geomSum_eq (by decide:2≤2) k;simp at h1
        have h2:1≤2^ k:=Nat.one_le_two_pow;omega
def jX (g k mask:Nat):Bool :=
  (List.range k).all fun u =>
    if (mask/ Nat.pow 2 u)%2==1 then
      (List.range u).all fun v=>!(((mask/ Nat.pow 2 v)%2==1)&&qc g u v)
    else true
def je (g k mask i j:Nat):Bool :=
  if i==k then (if j< k then (mask/ Nat.pow 2 j)%2==1 else false)
  else if j==k then (if i< k then (mask/ Nat.pow 2 i)%2==1 else false)
  else qc g i j
def jG (code i:Nat):Nat:=(code/(512*Nat.pow 2 (3*i)))%8
def vP (gPrev k mask gDst code:Nat):Bool :=
  let n:=k+1
  let rng:=List.range n
  let inj:=rng.all fun i =>
    qb (jG code i) fun pi=>(pi< n) &&
      (List.range i).all fun j=>pi != jG code j
  let adjOk:=rng.all fun i =>
    qb (jG code i) fun pi =>
      (List.range i).all fun j=>je gPrev k mask pi (jG code j)==qc gDst i j
  inj&&adjOk
lemma x8 {gPrev k mask gDst code:Nat}
    (hPrev:qd k gPrev=true) (hDst:qd (k+1) gDst=true)
    (hchk:vP gPrev k mask gDst code=true) :
    ∃ p:Equiv.Perm (Fin (k+1)),∀ i j:Fin (k+1),
      (p i≠p j∧je gPrev k mask (p i).val (p j).val=true) ↔
        (qa (k+1) gDst).Adj i j:=by
  unfold vP at hchk
  simp only[qk,Bool.and_eq_true,List.all_eq_true,List.mem_range,bne_iff_ne,
    decide_eq_true_eq,beq_iff_eq] at hchk
  obtain ⟨hinj,hadj⟩:=hchk
  have hlt:∀ i:Fin (k+1),jG code i.val< k+1:=fun i=>(hinj i.val i.isLt).1
  let fn:Fin (k+1)→ Fin (k+1):=fun i=>⟨jG code i.val,hlt i⟩
  have hfn_inj:Function.Injective fn:=by
    intro a b hab
    have hval:jG code a.val=jG code b.val:=congrArg Fin.val hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact absurd hval.symm ((hinj b.val b.isLt).2 a.val h)
    · exact Fin.ext h
    · exact absurd hval ((hinj a.val a.isLt).2 b.val h)
  refine ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.1 hfn_inj),fun i j=>?_⟩
  rw[qi hDst]
  have hsymP:∀ a b:Nat,a< k→ b< k→ qc gPrev a b=qc gPrev b a:=by
    unfold qd at hPrev
    simp only[qk,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at hPrev
    intro a b ha hb;exact (hPrev a ha).2 b hb
  have hsymD:∀ a b:Nat,a< k+1→ b< k+1→ qc gDst a b=qc gDst b a:=by
    unfold qd at hDst
    simp only[qk,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at hDst
    intro a b ha hb;exact (hDst a ha).2 b hb
  have hlooD:∀ a:Nat,a< k+1→ qc gDst a a=false:=by
    unfold qd at hDst
    simp only[qk,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.not_eq_true'] at hDst
    intro a ha;exact (hDst a ha).1
  have hext_sym:∀ a b:Nat,a< k+1→ b< k+1→ je gPrev k mask a b=je gPrev k mask b a:=by
    intro a b ha hb;unfold je
    by_cases hak:a=k <;> by_cases hbk:b=k
    · simp[hak,hbk]
    · have hbl:b< k:=by omega
      simp[hak,hbk,hbl]
    · have hal:a< k:=by omega
      simp[hak,hbk,hal]
    · have hal:a< k:=by omega
      have hbl:b< k:=by omega
      simp only[beq_iff_eq,hak,hbk,↓reduceIte];exact hsymP a b hal hbl
  simp only[Equiv.ofBijective_apply,fn]
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · have hne:(⟨jG code i.val,hlt i⟩:Fin (k+1))≠⟨jG code j.val,hlt j⟩:=fun h =>
      absurd (congrArg Fin.val h).symm ((hinj j.val j.isLt).2 i.val hij)
    have heq:=hadj j.val j.isLt i.val hij
    rw[hext_sym (jG code i.val) (jG code j.val) (hlt i) (hlt j),heq,hsymD j.val i.val j.isLt i.isLt]
    simp[hne]
  · have heq:i=j:=Fin.ext hij;subst heq;simp[hlooD i.val i.isLt]
  · have hne:(⟨jG code i.val,hlt i⟩:Fin (k+1))≠⟨jG code j.val,hlt j⟩:=fun h =>
      absurd (congrArg Fin.val h) ((hinj i.val i.isLt).2 j.val hij)
    have heq:=hadj i.val i.isLt j.val hij
    rw[heq];simp[hne]
def jH (gNextGet:Nat→ Nat) (nNext gPrev k:Nat) (codeAt:Nat→ Nat) :
    Nat→ Nat→ Nat→ Bool
  | 0,_,_=>true
  | fuel'+1,mask,idx =>
    if jX gPrev k mask then
      qb (codeAt idx) fun code =>
      qb (code%512) fun dst =>
      (dst< nNext) &&
      (qb (gNextGet dst) fun gDst=>vP gPrev k mask gDst code) &&
      qb (mask+1) fun mask' =>
      qb (idx+1) fun idx' =>
        jH gNextGet nNext gPrev k codeAt fuel' mask' idx'
    else qb (mask+1) fun mask'=>jH gNextGet nNext gPrev k codeAt fuel' mask' idx
def qM (gNextGet:Nat→ Nat) (nNext gPrev k:Nat) (codeAt:Nat→ Nat) (startIdx:Nat):Bool :=
  qb gPrev fun gPrev=>qb startIdx fun startIdx =>
    jH gNextGet nNext gPrev k codeAt (Nat.pow 2 k) 0 startIdx
lemma xE (gNextGet:Nat→ Nat) (nNext gPrev k:Nat) (codeAt:Nat→ Nat) :
    ∀ (fuel start idx:Nat),
      jH gNextGet nNext gPrev k codeAt fuel start idx=true →
      ∀ mask:Nat,start≤ mask→ mask< start+fuel→ jX gPrev k mask=true →
      ∃ code:Nat,code%512< nNext∧vP gPrev k mask (gNextGet (code%512)) code=true:=by
  intro fuel;induction fuel with
  | zero=>intro start idx _ mask h1 h2 _;omega
  | succ fuel' ih =>
    intro start idx hgo mask h1 h2 hind
    unfold jH at hgo
    by_cases hstart:jX gPrev k start=true
    · simp only[hstart,↓reduceIte,qk,Bool.and_eq_true,decide_eq_true_eq] at hgo
      by_cases hm:mask=start
      · subst hm;exact ⟨codeAt idx,hgo.1.1,hgo.1.2⟩
      · exact ih (start+1) (idx+1) hgo.2 mask (by omega) (by omega) hind
    · simp only[hstart,Bool.false_eq_true,↓reduceIte,qk] at hgo
      have hm:mask≠start:=fun h=>hstart (h ▸ hind)
      exact ih (start+1) idx hgo mask (by omega) (by omega) hind
lemma z6 {k nNext:Nat} (hk:0< k) (gNextGet:Nat→ Nat) (gPrev:Nat)
    (codeAt:Nat→ Nat) (startIdx:Nat)
    (hPrevSym:qd k gPrev=true)
    (hNextSym:∀ j< nNext,qd (k+1) (gNextGet j)=true)
    (hrow:qM gNextGet nNext gPrev k codeAt startIdx=true)
    (G:SimpleGraph (Fin (k+1))) (hG:G.CliqueFree 3)
    (π:Equiv.Perm (Fin k)) (hπ:G.comap Fin.castSuccEmb=(qa k gPrev).comap π) :
    ∃ j:Fin nNext,∃ π':Equiv.Perm (Fin (k+1)),G=(qa (k+1) (gNextGet j.val)).comap π':=by
  let f:Fin k→ Bool:=fun u=>decide (G.Adj (π.symm u).castSucc (Fin.last k))
  let mask:Nat:=∑ u:Fin k,if f u then 2^ u.val else 0
  have hmlt:mask<2^ k:=xu hk f
  have hbit:∀ u:Fin k,((mask/2^ u.val)%2==1)=f u:=by
    intro u;rw[jc f u];cases f u <;> decide
  have hind:jX gPrev k mask=true:=by
    unfold jX;simp only[zD,List.all_eq_true,List.mem_range];intro u hu
    by_cases hbu:((mask/2^ u)%2==1)=true
    · simp only[hbu,↓reduceIte,List.all_eq_true,List.mem_range,Bool.not_eq_true',Bool.and_eq_false_iff]
      intro v hv
      by_cases hbv:((mask/2^ v)%2==1)=true
      · right;by_contra hadj
        have hadj':qc gPrev u v=true:=by cases h:qc gPrev u v <;> simp_all
        have hfu:G.Adj (π.symm ⟨u,hu⟩).castSucc (Fin.last k):=by
          have:=hbit ⟨u,hu⟩;rw[hbu] at this;exact of_decide_eq_true this.symm
        have hfv:G.Adj (π.symm ⟨v,by omega⟩).castSucc (Fin.last k):=by
          have:=hbit ⟨v,by omega⟩;rw[hbv] at this;exact of_decide_eq_true this.symm
        have huv:G.Adj (π.symm ⟨u,hu⟩).castSucc (π.symm ⟨v,by omega⟩).castSucc:=by
          have h1:(G.comap Fin.castSuccEmb).Adj (π.symm ⟨u,hu⟩) (π.symm ⟨v,by omega⟩):=by
            rw[hπ];simp only[comap_adj,Equiv.apply_symm_apply]
            exact (qi hPrevSym ⟨u,hu⟩ ⟨v,by omega⟩).2 hadj'
          exact h1
        exact hG {(π.symm ⟨u,hu⟩).castSucc,(π.symm ⟨v,by omega⟩).castSucc,Fin.last k}
          (is3Clique_triple_iff.2 ⟨huv,hfu,hfv⟩)
      · left;exact Bool.eq_false_iff.2 hbv
    · simp[hbu]
  unfold qM at hrow;rw[qk,qk,zD] at hrow
  obtain ⟨code,hdst,hiso⟩:=xE gNextGet nNext gPrev k codeAt (2^ k) 0 startIdx hrow mask (Nat.zero_le _) (by omega) hind
  obtain ⟨p,hp⟩:=x8 hPrevSym (hNextSym (code%512) hdst) hiso
  let π_ext:Equiv.Perm (Fin (k+1)) :=
    { toFun:=fun i=>if h:i.val< k then (π ⟨i.val,h⟩).castSucc else Fin.last k
      invFun:=fun i=>if h:i.val< k then (π.symm ⟨i.val,h⟩).castSucc else Fin.last k
      left_inv:=fun i=>by
        by_cases h:i.val< k
        · simp only[h,↓reduceDIte,Fin.val_castSucc,Fin.isLt,Fin.eta,Equiv.symm_apply_apply];exact Fin.ext rfl
        · simp only[h,↓reduceDIte,Fin.val_last,lt_irrefl];exact Fin.ext (by have:=i.isLt;simp;omega)
      right_inv:=fun i=>by
        by_cases h:i.val< k
        · simp only[h,↓reduceDIte,Fin.val_castSucc,Fin.isLt,Fin.eta,Equiv.apply_symm_apply];exact Fin.ext rfl
        · simp only[h,↓reduceDIte,Fin.val_last,lt_irrefl];exact Fin.ext (by have:=i.isLt;simp;omega) }
  refine ⟨⟨code%512,hdst⟩,π_ext.trans p.symm,?_⟩
  ext a b;simp only[comap_adj,Equiv.trans_apply]
  rw[← hp (p.symm (π_ext a)) (p.symm (π_ext b)),Equiv.apply_symm_apply,Equiv.apply_symm_apply,π_ext.injective.ne_iff]
  by_cases ha:a.val< k <;> by_cases hb:b.val< k
  · have hpa:(π_ext a).val=(π ⟨a.val,ha⟩).val:=by simp[π_ext,ha]
    have hpb:(π_ext b).val=(π ⟨b.val,hb⟩).val:=by simp[π_ext,hb]
    have h1:(π ⟨a.val,ha⟩).val≠k:=by have:=(π ⟨a.val,ha⟩).isLt;omega
    have h2:(π ⟨b.val,hb⟩).val≠k:=by have:=(π ⟨b.val,hb⟩).isLt;omega
    have hext:je gPrev k mask (π_ext a).val (π_ext b).val=qc gPrev (π ⟨a.val,ha⟩).val (π ⟨b.val,hb⟩).val:=by
      rw[hpa,hpb];unfold je;simp[h1,h2]
    rw[hext,←qi hPrevSym]
    have hGeq:G.Adj a b↔(G.comap Fin.castSuccEmb).Adj ⟨a.val,ha⟩ ⟨b.val,hb⟩:=by
      have ha':(⟨a.val,ha⟩:Fin k).castSucc=a:=Fin.ext rfl
      have hb':(⟨b.val,hb⟩:Fin k).castSucc=b:=Fin.ext rfl
      simp only[comap_adj,Fin.castSuccEmb_apply,ha',hb']
    rw[hGeq,hπ];simp only[comap_adj]
    exact ⟨fun h=>⟨fun heq=>G.loopless.irrefl a (heq ▸ hGeq.2 (by rw[hπ];exact h)),h⟩,fun h=>h.2⟩
  · have hbl:b=Fin.last k:=Fin.ext (by have:=b.isLt;simp;omega)
    have hpa:(π_ext a).val=(π ⟨a.val,ha⟩).val:=by simp[π_ext,ha]
    have hpb:(π_ext b).val=k:=by simp[π_ext,hb]
    have hlt1:(π ⟨a.val,ha⟩).val< k:=(π ⟨a.val,ha⟩).isLt
    have hext:je gPrev k mask (π_ext a).val (π_ext b).val=f (π ⟨a.val,ha⟩):=by
      rw[hpa,hpb];unfold je
      have hne1:(π ⟨a.val,ha⟩).val≠k:=by omega
      simp only[zD,beq_iff_eq,hne1,↓reduceIte,hlt1];exact hbit (π ⟨a.val,ha⟩)
    rw[hext];simp only[f,Equiv.symm_apply_apply,decide_eq_true_eq]
    have haeq:(⟨a.val,ha⟩:Fin k).castSucc=a:=Fin.ext rfl
    rw[haeq,←hbl];exact ⟨fun h=>⟨G.ne_of_adj h,h⟩,fun h=>h.2⟩
  · have hal:a=Fin.last k:=Fin.ext (by have:=a.isLt;simp;omega)
    have hpa:(π_ext a).val=k:=by simp[π_ext,ha]
    have hpb:(π_ext b).val=(π ⟨b.val,hb⟩).val:=by simp[π_ext,hb]
    have hlt2:(π ⟨b.val,hb⟩).val< k:=(π ⟨b.val,hb⟩).isLt
    have hext:je gPrev k mask (π_ext a).val (π_ext b).val=f (π ⟨b.val,hb⟩):=by
      rw[hpa,hpb];unfold je;simp only[zD,beq_self_eq_true,↓reduceIte,hlt2];exact hbit (π ⟨b.val,hb⟩)
    rw[hext];simp only[f,Equiv.symm_apply_apply,decide_eq_true_eq]
    have hbeq:(⟨b.val,hb⟩:Fin k).castSucc=b:=Fin.ext rfl
    rw[hbeq,←hal,G.adj_comm];exact ⟨fun h=>⟨(G.ne_of_adj h).symm,h⟩,fun h=>h.2⟩
  · have hal:a=Fin.last k:=Fin.ext (by have:=a.isLt;simp;omega)
    have hbl:b=Fin.last k:=Fin.ext (by have:=b.isLt;simp;omega)
    rw[hal,hbl];simp
def xh (_i:Nat):Nat:=0x0
def jO (i:Nat):Nat:=qb i fun i=>(0x20400/ Nat.pow 2 ((9*i)))%512
def jP (i:Nat):Nat:=qb i fun i=>(0x30404400100000/ Nat.pow 2 ((18*i)))%262144
def jQ (i:Nat):Nat:=qb i fun i=>(0x1c202021800404301080c2000010c0c30310084020000000/ Nat.pow 2 ((27*i)))%134217728
def jR (i:Nat):Nat:=qb i fun i=>(0xf10101010700101010300001010701101018301001018100000010303031c1c103030c1c003030c0c30201181460311180c102010814002010804000000000/ Nat.pow 2 ((36*i)))%68719476736
def jS (i:Nat):Nat:=qb i fun i=>(0x3e4040404040f0020202020380001010104c800804a0906000000404040103230c1c780901010181c04008080c060200004061c23222118140838088081c4480080420902000000004030303033c3c1808181961e4c800c0cb0b06000606585810103030c3c080018186160c0c0804e0d38424646183942102210814000018186060c040804a0d0600040250496210221281418301889c1604180c4460b000c06223018601022128140808100841a0400080420900000402100820102012814e1191918e0e300c888460520400402100800000000000/ Nat.pow 2 ((45*i)))%35184372088832
def z31 (w:Nat):Nat:=qb w fun w=>(if w<1 then 0x3010003034c6c0c0c0c0805e1d13014003034c6c4c01000c0d313344141024108340c00000c0d31301010103030c7c0404000c0c31b01000003030c4c0c0c040805a1d030300020168643070858d8c307011c2123230c5c0070848c8c307304343020138344c0d000805a192c41064351182cd105000904209244100024108240000000c0c3032340060311584c0c0404080521d030100020148640c00000805211030201020168545059840984a05295621422128545819040985a0503102002014844d90504090520d36414002414824990400090520916014002414824580504090520d0303060311786c0c04180c4561b0300060311584c0404180c4461b0100060311184c0c18040885a152040060311180c0000180c446030603060351782c1804180d4560b2641060351582c1808040905a05060100024148243018050984a05010101020108740404000804219010000020108440000000804201060c03226158140408040804a15000201020128141008040904a051c1c6363631c1c0c708c8c8d717011c2323231c5c00708c8c8c707031c2123234c5c5859840985a051c0c4362611814f109050904a051c024142412814b10c190d44e0b030c032221585404300c8884615000c03222118143008050904a05140241024128146019050884a0501102002010844004080080420100000000000000 else 0xfd010101010101f0040404040403c00010101010131060020148441c0000010101033404003034c4ccd01000805211130040020148440c0000000101004010103430c3c1004000d0c30b1f0140404040603c04010101018070100004040600c040000010183c434042412824b10c010904a090416210261281404041c044041e000107011010384c050008052190401060351182c5809040905a051c064142612814c50100080421111004002010844040000000001003030303037c7c0c0c040c0db1f13034003036c6c0c0c000c0db1b03010103034c7c)
def jt (i:Nat):Nat:=qb i fun i=>(z31 (i/75)/ Nat.pow 2 ((54*(i%75))))%18014398509481984
def z32 (w:Nat):Nat:=qb w fun w=>(if w<3 then (if w<1 then 0x408c020142412814837884828482512902f109050904a05214e0120a120d40a003c4241424128148138048284825028007009050904a05008a01208120944a2c2cc306c3d1382c0658860c86a3715808b10c190d46e0b0016218321a89c1654830c8322a15854022c2cc204c2d1287004320e8a84615030e0621b170cc0a290c8601c26128942c38058285835029063008050904a2524c30601d130ac4a1c030c83a2a15854060618064443b1a80c04300c8886635018006019110cc4a01010c03222118d402001806444231280c3008050906a252040060191108c0a00000c0322211814420718064442b1a8043008050904a2500060100a120940a180c0281c241281406280482048351288806300c88866153140c6019110cc2a021402410241a8140028048204825028480442800806211018c0320a110d44a182641868351582c7059870d86a2705844b10e190d44e2b081621c321a89c1670838c83222158541028048304825028245009060904a25304e4120a120940a508c028142412814704d830d06a2b058186019050a86a05008c0320a110944a0018064142212814201805028482502942100a040904a0500808810010084620100102002010884000020400402100808044080080621131ce4e31b1b1ce4e231c8c43626198946019050284825028a05209060904a0520400810010084020000000000000000 else (if w<2 then 0x60c020142c1a8140c0c180645c3b0282404300e8884635030006019150cc0a08010c03a221185402020402040251a8040008040804a25000001008100940a48810c03a221185404020402040350a8247009070904a2506008601d1508c2a06030c0322a1d8540c021806454330a8187009050b06a05010201008120d40a0004020102412814383839c7c7c638388c0e708c8c8f7371180ce119191ce6e5c811ca3a3a31c5cb9003947474638387000728e8e8c70701818e119191ee6e03011c2323239cdc06003846464739388c0e70848c8f33700808e1191918e6e41801c2323231c9c020038464646393858585b840b87a0521408e119191ce2e02011c2323239c5cb90639474746b8b90200708c8c8c70700000e1191918e0e141616e102e1681406063842464799b8040c70848c8d33700018e109191a62e0416166102e168140c2c2cc205c3d0287070330f8b84605010b0b308130f40a00161661026168143838058385825028305859860b85a0530c64300a130944a40b043430201383487788482848351290e7009050906a251181c6019110ec6a23018c03222198d438001907454230290e3008050906a250b0a01608160d40a161806c142a1a814c32d2cc204c2d128a0b30c1b0d44e0b0a0a01608160940a21169661026168940258860c86a27158909b04180f4560b2e418641d150ac2a419c024142412894 else 0x1060106035158ac0c78848285835028041008040904a251b00c0c08140c43a16010181028188744c030200050310c8189904180f4760b018201008120d44a030303060311f8ec0606020c0623b1d8181804180f4760b018180030188ec6603010106031198ec0602000c062331980c0c18040887a350403008341a8ac16032040060311988c0600000c06233118040404180c4463b0080800301888c66010000060311188c060c04020483d1280c1804000907229020183008150b42a0c26410683d1582c104c820d06a2b058048100180c446231000400301888c06000000060311180c060c060c06a3f15808180c180d47e0b0183008301a8ec560c06010683d1582c000c060c06a2f058081804180d4760b0003008301a8ac16160102810281a8542c78858285835028401806180d4560b0193208301a8ec5601264106035158ac004c820c06a2b059261808060905a2504808100c100946a060002010281a8140c020000050310893204300e8a84615030081008140d42a46810c0322a198545239048384825128180440800a0621106060100e160940a060c060142e1a81408180c0285c25028003018050984a0502060100a160940a01010101020108f402020200040211c8040400000804231008000000100844209060c03a2615894180618074542b0a8201008060904a050000000001008402062c430643d1b82c)) else (if w<5 then (if w<4 then 0x2c0180068391184c5839048385825028804e0d000805a192a40864191508c2a7481808002810844a902010005021088d00606000a042192240800001408422448110200281084400000000060618194699060009052290b0300c00160e412230380060311d8cc4603000c062331988c0200180c46623098300c00120e45203010101020188f406020200040311c80c0400000806231018000000100c44246800c0322a1981406020402040351a80c0008040806a2506008e11d1d18e2e699696618261689428282dc205c25028105059840b84a05121360800160a412130310a00201c8c4936c82830482916926d90502090522924d320804120a45249960140824148a4932c02830482916858180a040b07a05130340800160e4121604028102c1a8143818050385825029823218050984a050b060340a170d40a160c028142c1a81487000402040351290e00300c88866250e0a0160c160940a619c824142412894a5180502848350280c0440800806231018008100100c4427681818102818874ed030300050310c95a040a040a06a153340c0800140c4325c810c83a2a11854ed030100050310895a0402000a062111b00c0c00140c43246810000028188448d02204005031089a61a08060905a250213208301e8ac1636018080028188442c020100050310895a0442800a062110b0088500140c4220406010603d1582c else 0x30303010303ecfc260607000607d9d80c0c0c000c0fb3b018180808181e67e030301000303ccec060606060403f1e80c4c05000c0f33b1981c0400181e666130300800303cccc6061878604027068f0f30b070b04a053a40c0c08140843a030300000303cccc06020202060719f80c0404000c0e33b018080000181c666030303010201e8f4060606000403d1c8300c70868e8d317098080c00181c6761301008003038ccc062606800403d1c84c0002000c0e323304b4b308130b40a2016966102616814c12706800402d0c8f0720b070b04a053a40c0c0014084323424c18002c10824c9030200050210c80c0000000c0e323008080808181867e0101010003030cec0202000006061998040000000c0c323018180808100e47a030301000201c8e406060000040391880c0c08040807a3506018e11d1d1ae2e0c0c1c21e3e30c1c42033842464619b8300470868e8c31706000e10d1d1860e01011c2123230cdc02003842464619384c4c0f000807a391a1a60e00160841200001c2123230c1c686d838005829048a00e0c1a0c45e1b244180834188ac3601304343020138b40060868604027069720c72868e8d31710864e10b1b1864e130301800201c8e42606010004039188505807040b0520d1b0b40e00160e4122616814002c1c824d903020d072230d9b206001a0e446132640800341c88c26708c868142612814) else (if w<6 then 0x43801020020188840600000000010100cc0602000c0e33302008e1091d1862e0401010103830c7c08020200070618d8100400000e0c3132254ab10a150942a1801018781101078086882800582104810d905000b052091f80c040404040601f010080808080c01e020001010101801c04000002020302154ab10a110d42a0416014002c1482406020000000101811204708c8e8c71702008e1191d18e2e04031c2123a34c5c28063942474698b96699060209052293e41c0404140a4225c830080828148444079868084825049320c40820a05211264180004140a4227483808002814844084c82000582904850d907000b052090a0b00e00160a41201010107011010f80200020e022021700000041c044040e31ce4621b130cc4a303cc3c0424128242002030e022020f04c0442800806231098080c00100c47213010080020188c4ad00050205035028100404180e4461b0200800301c88c2629018201820128d42c000502050350291a0008040a06a05040e0120e120940a043c424142c1281440190c0284c25028f01a06020b05209160340804160a412041c024142c1281408021806454230a94a100a040906a0538c040400100844231008080020108842200010004021108d0320a050b04a051880c04001008462708c82814241281452290483048251290600408008042210080000000000040030303030303fcfc else 0xff01010101010100fc02020202020200f800040404040400f00000080808080b9001907454230294e0042800806221098008500100c4420700000000808080e701010006071918cc0202000c0e323121b60a00160a412330380800201c8c46c0d0300058390498e0200180c4662339c040400100c44233008080020188842600010004031108f0320a070b04a051980c0400100c4623c1482c182c12814)))
def qQ (i:Nat):Nat:=qb i fun i=>(z32 (i/65)/ Nat.pow 2 ((63*(i%65))))%9223372036854775808
def wY:((List.range 1).all fun i=>qd 1 (xh i))=true:=by decide +kernel
def kL:((List.range 2).all fun i=>qd 2 (jO i))=true:=by decide +kernel
def kM:((List.range 3).all fun i=>qd 3 (jP i))=true:=by decide +kernel
def kN:((List.range 7).all fun i=>qd 4 (jQ i))=true:=by decide +kernel
def kO:((List.range 14).all fun i=>qd 5 (jR i))=true:=by decide +kernel
def kP:((List.range 38).all fun i=>qd 6 (jS i))=true:=by decide +kernel
def kQ:((List.range 107).all fun i=>qd 7 (jt i))=true:=by decide +kernel
def kR:((List.range 410).all fun i=>qd 8 (qQ i))=true:=by decide +kernel
def xF (i:Nat):Nat:=qb i fun i=>(0x2003000/ Nat.pow 2 ((13*i)))%8192
def x9 (_i:Nat):Nat:=0
def xG (i:Nat):Nat:=qb i fun i=>(0x280084404a00188014080620031000/ Nat.pow 2 ((17*i)))%131072
def ya (i:Nat):Nat:=qb i fun i=>(0x20/ Nat.pow 2 ((3*i)))%8
def xH (i:Nat):Nat:=qb i fun i=>(0x99006d1002982049900499005c14048b005d1004d10010b40599003d1006c2205ca005c8403d1005d0203d1003d1000/ Nat.pow 2 ((20*i)))%1048576
def yb (i:Nat):Nat:=qb i fun i=>(0xe80/ Nat.pow 2 ((4*i)))%16
def xI (i:Nat):Nat:=qb i fun i=>(0x71100d44460708c60628460670840a44460671020a71100a71100c68880a6a100c44380628460408c60430260251900571020971100971100b3026066a100a8d100306340451900671100406260a6a100981160a80a60981160968c00b8d100a4c88028ca00931a0018d100951900108c60b7110088434078426068434068d10078d02068d10068d100584340485300488860281a2048c14028d10048982028d10028d10018d100d81a20c85a00c84340b89900c88320b88b00b8886088d100c8c220b8ca00b8c84088d100b8d02088d10088d1000/ Nat.pow 2 ((24*i)))%16777216
def yc (i:Nat):Nat:=qb i fun i=>(0x3ed2c819400/ Nat.pow 2 ((6*i)))%64
def wn (w:Nat):Nat:=qb w fun w=>(if w<1 then 0x11d44076868c0fd05a81ea13303d422e076868c0f50ca81da1a303b1a34086c6880fb508a07b0b403ccc4281ac4c80f3508a06b11603a8d8c016c6880f2708a06b19403acd88016c6880eb5610050d1b0432b44066c68801951d0112e2a0232b44058c6a808bb11016563202d634406256810bcad101795a202b634404438a90e051d21c75420161d508304a5a0b5899020b1a2041634405dab080958d101495a2027610d059982a06230560cb1a202c5c5403038a9061754010b08682b610984ec21a09d8d1015b1a0427634404ec68807d8d101c9510c192b0503256881158d10024e52014558c021a941050762208b1a20252a6083a5688074ad100da888c174a7002eb44405522340bb014c15446882eb80a0558d100ba9c0415634402ac68804d85300ca8c60116344032c6880854e100895a2035614c022c298075853004b1a2010ab8406ac6880758d1004b1a200f2b4401ac21a115853022b110c35606888ac60a0d58d1022b130435634406ac68800d84340db0a601b622181ac0d106d8c1406b1a201b626081ac6880358d1005b1a204b446889298d0125223423aa32049508c88ea31811d444621ae22049588888eb31011d644421ad420475a10886b46010d688819b1a2049606888ec2d011d843421b132047620c886c45810d888619b1a20476308886c65010d8c8419b1a20436340866c6880cd8d1000 else 0x95a204ad116061846c0bb28581721ab028d11605d066c0a22c58149510c3e991605d846c0a3285814959083ed11605256810fcad101f95a20491a2287e3a88122644a17458b0248336049162c0710d5812298b01c13360391a1c03a6458150d1b0265a1604e56420f264581395a043d2b4407a5688119a1a81b8d1143d132287a354811b444a142c2941c1952839942c023444a13298b01a1336034aa1c032644a132d0b01a1a36034ba1403356100f95a043b2b44076568810a3438148ea203e991602cd09c052a0b80a0a9701c1a3605a264506176202086b40449d840822ac81158d101b8ea203c88ae080aa1c09c29d0228d5203ca322829942c042b1900908d8c1a9ca4080b52804068d82286b4034d58404e2ac80682ab81e)
def xJ (i:Nat):Nat:=qb i fun i=>(wn (i/151)/ Nat.pow 2 ((27*(i%151))))%134217728
def yd (i:Nat):Nat:=qb i fun i=>(0xdac8b4a6967e7367594c41322000/ Nat.pow 2 ((8*i)))%256
def wo (w:Nat):Nat:=qb w fun w=>(if w<4 then (if w<2 then (if w<1 then 0xd634401354e101dd538404f58d1005d2a608774a98213d634407758d1013d63440cb4a98215d634405758d1014d290d04b08d5211c635404718d0a10d634404b2a44611ce9110473a42810d290d0474a42610d290d04358d1011d634084358d1010d634403f14e5016d290d03306a5208c53940231518a07d6344033222c608cc1b1023314a807d290d0235898216d282981f58d1016d290d01f58d1008d626081f58d1007d634401b4a43467d294c19f210d62ed286899f330542ed2b4419f211d22eccc540bb32a0a02d610d19f5853067c85318bb581a267ccd110bb58d1067c85708bb335402eccaa200b584342ed614c0bb5888602d60688bb58c1402d63440bb5898202d634400b58d1001d63441ab0b1a269c6c681a71163468cac641a72163268c8d8c1a3222c666cec441a73162268ccd881a3322c466cd5841a3342c266cd1b019b3445862d2b441a7415a268d0d681a3422b466d15641a3442b266d11ac19b4445662d1d441a3462a266d19a819b4645462d1aa419b4685262d1a3418b4688a50d63441a7511a268d4c681a35223466d54641a35423266d518c19b5444662d5c441a35622266d598819b5644462d5a8419b5684262d5a3018b5688850d63441a3581a266d616819b5843462d626419b5883262d622c18b5888650d634419b58c2262d632818b58c8450d634418b58d0250d634414358d1000 else 0xd5a220935223426d6029893511a226d5c0509358d1026d538089358d1024d63440872728253c9ca086f272822fb322182accd1029b33440ab58d1053d634400f58d102f4f506029ca32207598b081758d101b9714c01ee8530054f4a08a53d2822ad634408ee8d101d59ca0876ccd101cd614c0b72a63029d63440b758d1046cab840a454e1c39d294c0a6c2b061dd2b440a458d1c39b1ac087444f1a52d614c0a652b061dd63440a44ad1c3995ac087454f185254cc18775853035ba14c055573021d163c514b58d1035ba34405758d101ab3344067585302cca1ac0ab58d102cd63440e728e902aacc580bb585302bca1ac07358d102bd63440e328e901cb3344147585302ad614c15a52b0613d63440a9332e02ed634415a56b02131538714ae8d1002d614c07358530349a94c05358d101c533a414758d10349ab4405358d1019ba3440635843464d614c1935888652d606899358c1452d63441935898252d634414ab2a0c02d290d18f4a53063d2a219474a1a263d2b051474ad1063d2a609474ad10519ab440075843463d614c18f5888651d606898f58c1451d634418f5898251d6344146e8d1001d610d0cf5853033d6221863581a233d630506358d1033d626086358d1018d634405f58d100bcac6082b395100acd5840174a9820ad2a609534a98204ce54401746a821dd1aa084f58d100ad538401758d1054) else (if w<3 then 0x465198af4ad10472e5580ac395622b2e6540e3584344766c190ad1b0662bd634411cbb1602b0ec588acbb94038d610d1175842642d610d10b58d1045d634090b58d1042d63440dee853030b0ac18be5cc143157306166a33062fb32219525cc1459b334415a14ee0085ab8401e357021f0e54702ae4e10230d6b08aa6ad100789dc4096cc8861dba34408c39aa22ad6344106e8d1032ba3440d6ccd1034d634416e52b0659943c5166ccd1067d634416ae88862bba3050aeccd10638556301e2771055313b8016357025511ab881758d103b29cb80a8352e22aba3440ba6ad100651dc4090a9ab01c715c089039aa21cd6344102e898234ba3440d2e8d1033d63440c2e85300bba3440b6ccd102c81dc50eae463053d634403758d1031b93840bf54e1059ba14c14e3475008ba14c02ae8d102fd634416635a821fba344152e8d1029b33440af54e02092f2b007b58d1009ba0298e83d2a21eba3440d8dc9c01ed5380882e68881f17468879e951036d6344082e70141fd63440a2e4e0227ba34409ee8d1026d4a700796760216d63440e9ac44a53d63440793d01a53766050593d01a1bd4a7007f529c02746e7008c53a3436d4a7015758d101fd634415758d102772e4408f58d1025ba3440935444636d4a700d8aae0c1bd488d0d88b1ac1bd44688d84ad1c1bd63440da3a88c1b4ec0706f58d1022d511189b529c026 else 0xba34411e1ad0c10acc19036a30660d74c190c66ad100f855780f6175603db334411da306a0dacc190c6a306631d6344134d71602d15c588b4d79404686b580f5cd510475356411f58d104cba34092ae8d104aba344116b38443f6298b0c10a63c30ae2c0880571620b9ab440f8395625b0a57896dcca90270e6548b2e8d103e0ec5896c2b1e25b7728409c3b9422c1662d1975899061d634418758d104b6ae8410758d1044b334410e0ad1c3e74c190bd530662f7152307c475620a9ab440f4395625a0a578969cca90260e6548acb52e03cacc19166a306659d6344120d7160290ec588b03b9423912e2d11f5899060d634418358d104a6a6a410358d1043ba3441091760c0eb3221836ccc140dd63440f2cc4340cb32218beccc142fb33440ee5c4340c972218be5cc142f973440eee8d1008a9cc409caba3029ad4c089c3ba2229d6344126cc98241b3344106ccd1040873540461cd0a0eccd110ff08d1a3e3350d044cd4260e3350d03abca1009a1e5083758d103fc8d118fb334443ed6344039ab8180dd63440fb58d103d9a90d0c6999300a9ab050c6b99100aba34411accd1039ba14c0c61b8340aba3440c66ac14468ee0502a5cc143946e0e0281993a0aba14c0113b8180a573060e43991a0aba3440104cd1a39b33440e3584346574c191515306654d6344194d71605415c58950d716004d290d11d994642b)) else (if w<6 then (if w<5 then 0x15a3a19654c8c5435e88186539a05655e841865599056d634416358d1057991ac16698b062a993a4166e8c1439ae2c08aae8d105288dc186d6843a59856ac016277021b6755008968c1a598d6a401464e9839ace500b94235605054d58aa646b013518d4814333542e0d4d48aa64e90131938694ae8d1051c234697f031aa5ec146697b0463a5dc1c4697b0662a5dc1a86977068ca5cc234697b085aa5dc2266977088ba5cc234697708caa5cc2346972c68e062d634417e3548c1ad4c6817a3350c19d546417a3548c19d518c1762358c18d5c4417a2748c19d59881763350c18d5a841763548c18d5a30171a3ac017d6344179a948c19d6168175c350c18d6264175c548c18d622c17223ab017d63441754748c18d632817233aa017d634417235a901711a3a98ae8d1050b310d0496b190117ac44045dc4283f9ab440465c4263f9710d0feccd104dba344046cc4263fb310d0fe5cd104daf1110fddd1104d5746413758d104fb334093accd104eb33441321ad60115a564039e95100ea1e508c26ad1010855780fa175603eb3344122e8d100e62e508c10b9c230af2840a0579422d86b580f9cd510485356412358d104ead684126e8d104bb334412a3c42a108f10a8fa2c43a3eba344194b8ae0092b5700e8bd5403a7a10a8fe9716030a1c588c1d38443121c57035113563c644d50f2e8d104dba340922e8d1048 else 0x131ad0da179503e4ec230bc299d25b88e15966b38443e0656b0bd0b8c65b573840da87942591662d12019ab43b9a90d1854b990484ee840eee8d1061b3344181a384a44b334417da846a286621a89da846a27470728953846a2767052895ac0ca250d6328d4388ea4dad4230b418d6a48acc430b028cea48ad4230b222c6a61a8e8c190388ea48a9c230b23286a61ace881923446a61ad684191a074a58b3344179a234a6145e1290ea2e6064b1e441793065c2750b1a88cc4c6a23099970753846a262f0528913c0ca2409e328d0388dc48ad4230a428cea3bacc430a818d6a3bad4230a828cea56a8e8c148388ea47a9c230acc7aa060ace8818d47a9060ad68418deb11057b3344174b528c61650d29811634a602d61290ab310c56a8b9818eb2a6063b1ac4175ab08c258ca1a875ab08c248531a8713b08c2485a1a871ad610210d1d60ce3445c612e2b80743855c562e2b804dc571060313b807028cea63a8e8c145477106031ab8070388ea63ace8814635a9042ad6840cc16b4a5db334417117a0a0e970688c25c53030b334416c33aa80eb32218c2ccc14309710d16ee8d100ca8e8c07a95a302fac68887a87a222f9a90d03231a942f88ea18beccd105a88d78195a38586154b98082968681fa991a07c2a5cc544cd9807cb5660554cd98154278d856a8e0e187206b85854b9807cd4e605554b981542b8b856) else (if w<7 then 0xba3441a6c688c5fb33441a5a845c4e68c1a925a10ea4968c1a9059116a496541a905850ea4168c1a8d5111ea4945c1a905070ea414cc1a8d48716a412d41a8d4350ea3568e12869a846a4c6223a9299886a4a2235a90da846a4a4233a90d18c6a43ba2219793846a4a6223a90d9886a43ba321179a846a43ba34097ae8d105eba3441a11c23a58b1a2317ab888c5eb1e441a14645c4b46077105085dc4150b1a8c8889dc413131a8c844cea3250b1a8554645c4a45c1a901070ea4045c1a8d08716a4029c1a8d0270ea3445e128653845c4a4631a90108cea404631a8d088d6a402a31a8d028cea344660e8654646a4511a3a908c686a42ba3211754646a42ba340976e8d105dba34419ae84345bba2218b2e8c142cba34419214ee01609c3a8da15ab01b2d41a8da07aa21b9ab440f1d888c5956307166e8d10678c62a81e23ab055ba2218aa31aa255ba3050aae8d103bba26095ae8d1056ba34418e3a88c584708e95d9c22a57b1a231761c1aa57ae223176a8c8c5db1ac419a3445c44318570d44655c35858570563445c43310770d0445dc3450b1a8522645c43318570d04655c3470a1a8523445c422d41a8cc350ea332d612861a845c432e0570d03855c348ca1a851c445c423131a8cc44cea333160e8614645c4231a1a8cc468ea3331e0a86235a9037ba340972e8d105cba344189994641e2ec580785716253 else 0xba3441aa3446a4f8c23a93a3286a4e8435a92e3446a4e8833a92e22c6a4b4447a9122646a4e8c23a92e3286a4b6445a9123446a4b6843a911a306a44b9a2217da846a4e7023a92dc286a4b8435a911c446a4b8833a91222c6a44ba22197d4646a4b8c23a9123286a44ba32117e3446a44ba34097ee8d105f)))
def xK (i:Nat):Nat:=qb i fun i=>(wo (i/136)/ Nat.pow 2 ((30*(i%136))))%1073741824
def ye (i:Nat):Nat:=qb i fun i=>(0xedf95dc75bccf1fc16e9b26b8a8288962458c61f825f376dc66d9a16156e551414c11d41cf235cb92547c1b45b10000/ Nat.pow 2 ((10*i)))%1024
def wp (w:Nat):Nat:=qb w fun w=>(if w<17 then (if w<8 then (if w<4 then (if w<2 then (if w<1 then 0xeb58c8cc74358ce5fa3ac632fd11ac796ef5888cc763588e5fb3ac432fd91ac596ed6b08cbf686b0e5bb475832dda235992f35688cc783568e5fc3ab432fe11ab596f16ac8cbf886ace5bc475632de2235792f1ea88cbf8c6a8e5bc675432de3235592f1ad48cb78d0d4e4bc68ea325e3446b84f74688cc7a3468e5fd3a3432fe91a3596f568c8cbfa868ce5bd474632dea234792f5e888cbfac688e5bd674432deb234592f5ad08cb7ad0d0e4bd68e8325eb446984f66688cbfb0668e5bd873432dec233592f62cc8cb7b10cce4bd88e6325ec446784f63c88cb7b18c8e4bd8ce4325ec646584f63588c97b1a18e13d8d1c309ec688d46fac688cc7c2c68e5fe363432ff1163596f958c8cbfc858ce5be46c632df222c792f9d888cbfcc588e5be66c432df322c592f9ab08cb7cd0b0e4be68d8325f3445984fa5688cbfd0568e5be86b432df422b592fa2ac8cb7d10ace4be88d6325f4445784fa3a88cb7d18a8e4be8cd4325f4645584fa3548c97d1a14e13e8d1a309f4688b46fac688cbfd4468e5bea63432df5223592faa8c8cb7d508ce4bea8c6325f5444784fab888cb7d5888e4beacc4325f5644584fab508c97d5a10e13ead18309f5688946fac688cb7d6068e4beb0b4325f5843584fac4c8c97d620ce13eb116309f5888746fac688c97d6308e13eb194309f58c8546fac688c27d6340d1beb1a228df58d1000 else 0xeb50e124f6b116067e4e50493e11ab40ef9394107760e52837dc8c6093ee46300efac68824f60e5283bad438433d317180df08d5a0cfb918c067d8560c1bf58d100ef08d5a06fd6344067e4e5041bf58d100dfac688067d294c317a94e6189f4ad10c5f998a865752bc4313a666a121f58530c5eac398627d6344317e66a8195d58f10c4e99ba0487d614c32bab0e6121f58d10cafac6887df563c42437b1a228ff4a530c4fa5298affd294c06be95a2189f3315090fa5688affd2b4406be662a1abf3315006fac298627d614c57feb0a6035f58d10c4f99aa0487d634457feb1a2035f33540d5f99aa0037d614c243eb0a61abf5853006fac688482f63c451feb1a21abf58d1006fac68804ef6344023e9486b29f4a53194f9086bc2fd2868e53e660ab0bf4ad1194f908e9c2fccc54617e654168ff5843594fac298ca7c8531e17eb034729f3344585fac688ca7c8570e17e66a830bf32a8947fac21ac2fd614c617eb110e8ff581a385fac60aa3fd6344617eb13068ff58d1147fac68800fd290d64fe94a6327f210d6d4fa50d1c9fccc15353e95a2327f211d2d4f998a86a7cca82823eb086b27f5853193f90a636a7d6068e4fe66889a9f58d1193f90ae16a7ccd50353e6551011f58434d4fac2986a7d6221823eb0345a9f58c1408fac6886a7d6260823eb1a2011f58d1007fac688ccf1ac68e639d634331c8d63597) else (if w<3 then 0x19f3626cfc5394543eb1a20edf58d107ffac6883efd63441d3eb1a22a1f58d102a97e688137d63440a37b1a204ff14e50effa521acafc1a94b67e29ca1b2d6347820fac688cafc88b1b67e60d89b246717a20fa521a6cfd6260bbcdd1ae041f58d10ef1744f9107d6344365cd48e840a6a0f620fac68812fc53941fbe9486899f06a5229f8a72814fc546289feb1a2099f222c629f9836214fcc52a09fe9486853f589827efa505313fd63441fbe948684ff58d1029fac4c113fd634409feb1a2049f58d1149fa54c16b7d2a60843eb1a21adf58d1010fac68825fd2a608bbeb1a205df58d1040fac688c47d2a60d2feb1a2297f58d1003fa54c16f7d2a60b6f59d10c25f4a982209aa7c806fd2a6082feb1a21bdf58d1020fac6886de97b0504ae8d7041bf58d100bfac68847fd2a60a07e9530517f58d1081fac68845fd634409be9530445f58d1022fac68810f9730561b8b1a3a91e3d414d8e1ca8e097973053638b1a3825e5cc144ae2c68e0ff9730511b8b1a3873f58d1186eae60ca47ce544363a7a83025e5cc1548fac688a47d634400bc7a82825f3951012f9ca8809fd6344363ab983025f58d104afac6882375730607fab983073e5cc1412fac688097d634404fcb98283fe5cc1439fac6880ffd6344073eb1a2073f58d101be6563224f0d43a867cb814c93ccac6419f6158324f4c5c603b9958c81dc8762c0d else 0xddab08c46f2a60cabe953053bbca98386ddca88c47d1aa0b07e8d506abbd8d112adea708c47d63442777b1a230df54e10c1faa708aaef6344623e9530583f4a98355fac68860fd6344556c2bb1847778d103d9bd4c11efd63440f3eb1a21aff58d1011fac68827fd63440f7eb1a2083f58d103bfac688957d538440a0b8f6a01bb56114bfac688817d634424759d10e91bb95114b951f830731e15704beb1a20a9bd4e10defac68817ef6344363ea9c20e7f54e1151dec6886f7d63441dfeb1a22adf58d1073fac688a8cbba608798f2a383f35ed102efac6881d5f888d05f8b1a382dee80a638e2c68e1bfba02991f8b1a3889f58d1017ef40550b7d63440e3eb1a208fde80aa37ef4055227ba02985beb1a202df58d1015f740531bfba029913eb1a2105ee80a636fac6881bfd63440dbeb1a2089f58d1035fac6880a6e5462877eb1a2085f5898234fac6881a6ec52a403cb9a2058674f509413b5a94a6f634436672b3143bf58d104efac4c111fd634408f72a3143df58d102c3ba7284a0dda94a527b9a21b3f58d1085fac4c13aef28299dbeb1a20ebbca43476fac68815ef62608ab7b1a2055bd8d1029f8a728497d63440751f1ea033f58d10cff8a7284a7d634440223e87a97f58d1094fac6883cfd63442494bc87a972f4f101953d073107c53941d3eb1a209bf58d101ef8a7281523f39409beb1a2065f14e5076)) else (if w<6 then (if w<5 then 0xfab888767d5a845cbeb1a21d9f5899172fac688b97d63441a7eb1a20c3f58d1066dec688327d290d1b252f2e09128797248f8c68532fd63441b2c670e89162387648f9d21432d68e1e123e9484ccbf4a43465843cbd247d6340997eb1a20cbf58d105ffa521a35fc23549a3e31aa0d1f18d0a64fac68835fca9119a3e74888d1f3a42864fa521a347d2909993e94868c9f58d1068fac681327d6344193eb1a20bd0beb5037fac6888731d4d4d890ee6a6c41f5352420d786e75f872745c3c39aa2e1087d6a45fac68833b5c1ba15fc39aa0b91a3c5c580d7d4c75fd62645c3eb1a22e1abea1037d43ea122fd63444cbeb1322e3f58d1171fac6882e66af06163eb1a20b7f58d105afac68875ebe14c4ebeb1a2091f58d112dd1a3e8216be14c4abdd1a208bee8d112cb1a3f0215de14c4abeb1a208bf58d112c1a347d23fd538414feb1a20c7f58d105dfaa7082c7d5384167eb1a20a737ac1434d7c2982a7d6344163eb1a20b2e6f41436fac6882b7d63440cfeb1a20abf58d1162dc3529216e539410b72a3159fbd8d1042dec4c167ef634433f7b1a232bf14e5031fac688026e1a948b3729ca059b9518a32fac6882bee88b193b760d889dbb14a84dde521a277d62608c779414c9bf58d1031de521a26ef63440b37b130465bd8d1032dec688267d6344143e953047ff58d103ffac6881f7d63444eb75630655bb95112a else 0xfa54c1ac6f2a6086f772a2043f46a8296de354138ef63440eb7a9c2043f58d1158dec6880dfd538425b7a9c20e3bd8d1021fa54c14b6f2a609c7eb1a212dbd8d1071fac68876fd2a609efeb1a20f7f58d107add58c108eed5840427b982aab8ca98e129dea0aa8cec5c502f7a9c2021f58d114ffac688054f73055467a1e2817e5cc14dfba35c1114d7b440e55fa30435bd8d11558750d7096ee54454776ac2017bca983569f50d1ab6f2a6084f772a21173bd4148bf9ca88426f63445477a9c2017f58d10dfd2f60a1cd998e88885f334435bd8d108b9ee60a45fd6344213cb982977e5cc14c0fac6885dfd63441cbeb1a2181f58d1071fac68802ee2354983731aa0c1b98d0a6ddec688306f63409b77b1a20dbbd8d106cbf4688305fa3409b6fd1a20db7e8d106cfac688386ea9119bf774888dfbba4286ede521a37ef29099bb794868dc7e8d506d3f46a8360fa3549b37b1a20d719e2e438fac6883015f474438bfa2a21d087d6aeb33e6a88732275abad113bd5d7087d6a48fac68837cd7b4099e6bda20cf1a3c5c633bc6a836fd5464477eae2223bbba428ecfac6888eef2909bb3794869d9f58d106adec68134ef63441a77b1a20d11dc47438f8c6a8317d63441b44771e9d622b8f6ebfab508b986ae3e3afeb1322e7f58d1173fac688316f6344197eb1a20dd1ab88e63f8c6a834fc63541846f1aa4d9f55190ec) else (if w<7 then 0xfa5688c4fd2a60d33e95a2299a7ad1007fac21ac4fd614c627eb110e99f581a389fac60aa67d6344627eb130699f58d114cd7c68803fd610d3c3eb0a61e1f5888687fac0d1787d630521feb1a21e1f5898287fac68843fd634420f70d4a45bb94e5014dc388d496e88b185376295125f58d102dde5053496f634424b7b1a21dec7d62286de505318ee1c469d56b3b043bb8711a74dec688189d2f0d077762950ebbb14a874de50533afd634421b79414ce9f58d1080de521a3fef63441d77b1304ffbd8d1074dec6883f6f63440ff7563047bbb951041ddab08176f2a608f719531c3fbb95102e9dab88116f63441077a9c205df58d10d1d2f60a237573842797b9c2073bd8d102e9ea7881179734427a7b9a2073e54f10939ea788604faa608f61d531c3f3bd5102eddab081123ac6387feb1a22b3bca9821cddca88117ce54425f78d504e53dcd102edea708117d634427b7b1a2073f54e1093dea708606f634408beb1a212fbca98272fac68849ef6344303eb1a21ddf58d1078fac6883e6f63441ef7b1a207dbab1823bddca881deed58410379530477f4a9835cc654c71ceee544103e8d506af66ed101adec6881def5384103eb1a22b9858d1e39faa708abcbba6086b7b1a2081f4a98357737a880d7d634455d5de30435f58d10daba35c1604d53e4302cf9a200dbd8d103cdd58c11d6ee5440eb76ac2043bca9823a else 0x5999786afd634457b4ad704e4354e1f4ed7c68804a98de1a5beb0a61e5a7a5307b533bc14b09abe5537eb1a21e5a7ad107bfac68844ebe344223eb0a619dd58730c7fac688677d63443ffab1e218fab2a0ed5fa529866f529cc31be95a219bf4ad10feea57886368cd5c353eb0a619bd58730c6fac68866fd63443fbab1e218dab3170d4fac29865f561cc257eb1a2197f58d10fceac7884aeb3b44533eb0a618ff5853187a744c7607d634431d56741dabf58d1187af4447607d634452ae662e00df4a530c6fa5298aecb8ae19c7e95a218ca33770d4fa5688aecb9ae09c44c9d3e9ba7ad1008fac298637d614c576cc570ce3f58d10c65599b86a7d6344576ccd704e22e4e1f4dd7c688047d614c257eb0a61e367c5307afac6884aab3bc4533eb1a21e367cd107afac688446f634421feb086b17f585318bfac443a77d6068e2feb182a9df58d118bfac4c1a77d634453b56541c13e6a4358af35298c579aa21d37cd434715e6ac154df35688c579aa60d37cd5a229ba32a8e08f7421ac57ba14c62bdd110e9bee81a38af7460aa6fba34462bdd13069bee8d114dd59507047b310d627d98a6313ecc8874cf660d1c4fb3305533d99a2313ecc9834cf66688a659f34401feb086b15f585318afac443a6fd6068e2beb182a9bf58d118afac4c1a6fd6344536e6541c11f4a43589fa5298c4fd2a21d33e9434713f4ac154c))) else (if w<12 then (if w<10 then (if w<9 then 0xd3d6884b29ddc0a5b5f1a212bf58d1104fac688297d634437739474524b0bdc349f74298185d3a609dd697b05adee853154a661d3492a3731d27eb1a2061ace88677566e436b7d6344553dd0a61b9a11eb419fac6886e64fd06046cdc344339762c210f742984769794c1d35f0a6103f58d108efac68846d9bb441d2ef1a2102b7b1834ffac688467d614c34fad4c617ff58d10d3fac6889cf5ab842fc6a9c3e53e6a530bff163585f79ab442fc6b1a3e53e2ce90be1a274f7ffba14c2ffd58c617dee8d10bf1a568f94fab3842f86a9c3dffecc530bed4ce984bfb33442f86b1a3dffab9d10971627cea77d614c2ffe54c617df58d10bf16668f94fcab842f85c9c3dfff4a530beb8ce984bfd2b442f85d1a3dff739d10971a27cda77d614c2fa637a612ff58d10be13568f7fccef4425c6a9f329cb1be3097fac29879ebe14c1f1677c212e358f954efac68879ebe3441f3eb1a2115aced1089fac2986975a1ac333eb1a21a5f58d1129eb47486675a3a43f7eb0a61a1d686b0bdfac688687d634449fad1d217a344e9efef7429866636263aefdd1a2199ee8d10fdcec4475deacc5c357dd0a617ba52b8696f746885e8d2b47bfb4ad7052c254f9d4dfac2986653a263aefeb1a2199f58d10fdaf44475ddccc5c357eb0a617b662b8696fac6885e8b3347bfaccd7052c264f9b4d474ac75dfd614c57b4a570ce49e948ebb else 0x46e70717d338cd2a6ef1a2135e5cd109cde94e00c2ddd80a49ade0353ad7c25291dec6885e35bc06b05eb3828ead7c25277a7711a54d9f34426beb1a2139f58d10a2fac68859fd63442e3eb1a2187f58d10a3fac688507d634430beb1a213f67053c16b3b4461bf52bc090fa95e0555d4af02bcea5781647d634403d6ee5205b2f233416ea57810c4bde050dfeb1a2086f7548831cd7225187d6344061afa034629ee0d830fac688557d63442a7eb1a2179f58d10c8fac6884df52bc0a6beb1a2135f58d1099dd58c16beed58435beb1a2193ace886d8f9ca884c3d3a22d477a9c21adbd4e114ffac6884c5d3a21d474bda213dbd8d1157dec68860d4c6e603b772a20e6fab3020dde54c13bd8d1f81db79530425bb9510817372a83ebd3a22a2f7b1a20e77a73020dfac68870e97b0507eb987445157634222dec68840d9b94c1f6e9d10d16abf302bed2f60a5dfd63442b77953052fbd8d1093dec6884b74e5c0d4e2ec6a6a9d39703529d3b814674e5c0e366a570ea3d39702f8d676886274e5c0b826bd10c75af8d10bdd67688637d634454e10f55c1bf58d118d898dcda8c770e8d4227f03417f58d11529f5688067d634438227f03474e5c3a2278bb1a910cde94c552568fc2a14c0f740bfac6887c273dc0b13eb1a21e8f5888e8ba9cc0f45ebe3442427d5a211966e530279bd29810a7e5c0af539ee058df58d10ac) else (if w<11 then 0xdec6880cb566e0a6b27e830e79ca3a27fc9fa0c40d9f3441d34bca60fface886817e5c88507d63442afeb1a2169af8d10adcbb94156eb3b442b0c75719ba84af9cdd32beb00804ece7374bb38c8210aaf8cdd0abf3108322ceb3761abbc020859de21033bab00518f2e2b75099f35ba667d501009e9cd6e97a715042159f15ba167e52106469d56ec397740410d3ba4206779500afaa223597d4a702cbead11151f52234b2fac053547d4468acbeae02951f58d10b2faa701547d63442a37b1a214ff544478cfa94e0c643957c53fea446b18ce16754ffa88d1c621a57cd3feb1a23186675714f0b3b39a7999d5c02bdc888debee29c0f5a56707467b888d3d691a35d19ee11a2f5a2668f467ba3443d6c7911d1953d01e8cf7468853fd5111bd7ea5381eb8aae0e8cfa911a7ae22c6ba33ea2345eb84ad1e8cfac6887ae8ea23a3327603d19f58d10a7faa22358fd4a702c7ead1115df52234b1fac053577d4468ac7eae0295df58d10b1faa701577d63442bbeb1a214daf4446177f09510b4f53c0859ef0155557e11a216bf380a41237383a76ef014d55778d109b97b446516f538085b5ed11155bd8d10820758d74ee0fca8a6def01554567c0a6aab3e6884debda2228b0be345377780a6a2f7380a52ebdc0528feb1a214bf58d10a4bbc68851fd63442869c235c2cb095f2149e94f00c29ddc0a4afc23442b77688836 else 0xa3468f22622c6b94b414a7c60c8b32eddbf27011ad2fad0266fd1a206bbd80a705a1f9914cebe3443d5a344dc60b5701ea246e8f83bb8295b8c311635dbb35688ea282e4f93bfd63443df47511d1d93b01e8edec6885953ba70266fc9c05437768889fa378d14cbbe6443d6fd1a21437770149ffac6885bef5380ad77b1a216bbd8d10b1ccd5c45e2c6b839d7eb1a220ec1caced7ca57c15e2133a7b5de9511cea84ce9e11bf14e04d2bdcc41fc6b1a3e0c0ea9cf53bf46884d09ab47d4dde8e80ff53f01c8dde94e04d2ddca41fc5d1a3e0c0dc9cf53dec6884d097347d4dee8d80ff93f01a8dde94e0617d4a702d93de9115a353e358cfa94e0adef634430beb1a22b7f58d10b66b7b0156fd63442c35f1a215f59cb88c854e7073a7d63444198a72f1ad54cf82c842ccf96b3b32239d10b33e4217e29c09957bd013f7d6344415af489aa57e8d10994fd80ea93ba7051faa7e039194ee9c09cfa94e07b23ab83a07eb1a220788b1af54b376884e68294fd53eb1a21ece6a88e81c9d80f46ef63442a2fc53813ff529c0b5475ee0560b8f8d3d7ea5382b57e8d109ffac688ad7d63442d5cd7a2159f58d10afdec688573c62e290f2ec58461ace8862f7e15a84e4c1de510f58570c9393f4182fc9fa0c6debe14c0c359d10db73b17229cd676887a55f3840753fa504e92a7b909ad6744339ced6a0a83e4e50556afd1821d)) else (if w<14 then (if w<13 then 0x81aa7e0cfd6344425463735bc58957cd989fc0d102701fab6e307ab81bf58d110889fc0dab46b8d4d422ec6a5173ead10dd95a3f03a4d7a2184227ee0615f58d11667295f04e3d6223d454afe0503af8d10c49f5688aa2729f809a6f4a6081bd8d10f8fac688bace9dc0aaf4f5a22ae9f948cbbd7c688635d0ae1b0674ee051df58d10e29af4431eebe3442ff59da2198e207ea5386e63a24dde34411627f034a91dc3a23289fc0d6f23731e12674ee041c9dc3c23251fc0d6f46b8d49da2ec6a51f3ead10529af4436b5fa3440cfeb1a221533bd109889fb817c2d7c21b5a568fc05537a5302e59df084c28fdc0be2c6be0541af8d109edec6885f6b3b442f75e888c70fe560237d7c0531c45f564189fd2a206fde951112bf27011bddda222f2fd1a206fee8d1112bbb80a5e6be3443df7a9c046faf6888bcdec6881bfd634444b5ee02979778d10f7cfd4445e6f5380a975ed111719fb014bc7bca887bef63442975ee02971f58d10bad7a7015cebe3442e75f1a216f4e4e0e375a9e2318dde02991d67e034a777701443c9f80d6e5f93808da97d681357e8d1044fac68888dddc053235f1a21ec9ee44a315bbb013ad7f40510dade035b9bd8d109b83568f60e7670520327e0351d4ee9c09abf2701525dda22282bfa02990ef9910f6dec68851dddc0530feb1a21739cbd10b4dec6885b6be3442d69c9c1c8991a23e30 else 0x6a9e2605fd634439d9abe8080857f4240dd95440d59f34409558f72150559f3090762dc1540767c8a40aeee81fbbd8982d5dec6886aef6344353eb1a21cd7785303fdec68869eb3b443499162f8c46c0f7453bf46882417ec431957d5c208a354e1f133507bc29dde14c35e7d5a208a358d1f13d635c164dd3b443e4c41ef4a737a530d7bf4688228d2b47c4f4ad7059335ed10f95bd3186bd8d1f80aeef0a6083957382c95af7087cd8d7c0ae35f1a21a3bd8d10bfd67688687d63443966f4a607dbd8d10d2d7c68867095a3f44a981ee9b93ead112dfac68889eea3a4427e51d22ce2c68fd11dd4358a9cfab444b3eb1a231fba8e918df94748bda303deb72568fc0eb37a53011dec68884fd634459e56be0544f5888f55b13f81476be3443177b0a62a7635c8c2a9bd2981def6344637eb1a22f72b5f02c3d3d688ae6f63443335f1a219bf58d116f9a95c3aafd63443e759da218bf58d10e49bd2981e6f634434359da219a2c29ef11a607ba6dcdeb444b0695a3e15ba8e91085589b9b3511ee5417750d62a53ead1055fac688746ea3a4383e51d22d08c0f7adbb13c0f3b112b5f04b7b1a22115313736695af8159bd295c55aa8c6e51faf8d10cadec298a958d1f80a66f4a6075bd8d10e0fac688b44ad7c0a7f4f5a22b1bd8d10bdd7c68865ea62e1d4e74ee051bf58d10e39af4431debe3443335f1a218e9c07eadc) else (if w<15 then 0xdea7081358d6e0b0b7b1a203fbd4e10addea7085def634409b7953055bbca982bbdec68856ef63442efeb1a223dbca982eedec688776f63443b59d1716e7719d312a2f788532eb3b4444f468fa06907af15007a15e80adce7440be27a83ca82f8d1d0aa0ce9e955de14c61859da3a27aced118f983bca83d8770d35f7b1a20bbf58d10eab1ee0a27fd53843a6a3b871af37ac1500bbc2986c54f70613feb1a21d3439d1c2fbbc688256be34442b59da21d1bd8d10eb67c585b9b5ccc2dc3ea9c22fce72b0b70fac688bf7d63445db59da22df133f0a5cd7c298286be34439b59da21ca446b7a16581f5c21d8d1dc10a83327e5557c630cfa0afa384cc0fad10f468fa09daf85304fb3e29867d067c9c2666bd057974e982c9d7c688716b3b44391ca571ae1ace8872a97768822eb3b444274bca619faf853188cbb94164eb3b44635a07eb031ba728230b1a3f0165de14c4093f858465aced11081a568f21ef6344126fd1a20b193f4184fce51d126e5d8b092f7b1a21b9a5e53094d7c2986f64fca0b8b27e505c6d59f029ad7c68870acfd8426359da21c07a7351673d39a8b30ed4d4d9b465715887a7741673d3ba0b30ed5d0d9b56571189f58d116bdec443656f630532b7b1a230ad43c5c204c43f5aa27073702da307d6a8d43c5c0bfa568873b317d410108fea481bb2a0a1a6a9e26102629fa5513a399816d1a3e954 else (if w<16 then 0xdd435871cb83e53a75662e1cfbd8530e4d4c5c3705de3053a16f1836d1bd8530e3d295c36fe4ccbc39f59da22bf919786e0d2f443ac5de3055a359da22bb61598e2aa627b8134ad6e0b0e87323c5d356b82ab423bb9205853dc0a54f9d204f2b5b829f81dc8f1d6ea3a42b038bea58c8caf7026953dc8add313dc08a64ef0557446b7240fac68886695ae0aec3aa6e58faf8d10d5b3e68813d51ee42bf4bd10d2dbd8d10ac0e5f91637d63444834f5a21dbbd8d10f2d7c68878fd63445bbeb1306d3f58d1169d59507affd2b445b6e3170ed1708f9568d2f688c9fd63445b663570ed130af9568d67688c9fd63445ab7b110d97bd8c14cbd67688c4d856638a159983eb74a998e22766447add0e64788beb1a231c5d5371570ab9b9abeaca8386ac2b31c4f547b915a86a7b810d716e0d6a0ad6e443f4ad110b2a3bb8630715dcb1b4f5a21a929598e278abdc8ad5313dc0863ab706b5446b7221fac68885955cdc3183aa6e58daf8d10d4b3e688122b1ee42b8ab3e612aec5b82ae0ecf914afd634447f7b1305e3bd8d10f1dec688786f63441437563049fbb95104fddab0825ef2a6093f59d10c95bb95104bce74456fef634413f7a9c2097a5ec144acaf60c6fef634412f59d10dbfa5ec14dfdec6886d58566388eaf9c203d1fca821eddab081359f34407a54f72185bca9821fddca88136f1aa0ab778d505772fc9821e else 0x39d507ac8cea87d671ae2e039e6a43590731a3aac298d1dd63cd5a232066757158133ab9ac439d5c06fdd086b20ee30755857183bac7ba344640dce2e2b02e717358a738b80dfb310d4b99b30e9968d9876cbf666889717665c32c3b32e5965d9d60fcfac21ac83d4c1d5616a60eeb1f58d11903ab8b8ac0d5c5cd631ae2e037f4a4352e674a3a65a3a51db2fe95a225c5e9570cb0f4ab96597a7543f3eb086a5cceb074cb47583b65fd63444b8bd62e1961eb172cb2f5ea07e7d610d49beb084e45f5843522fac688937d6340c8beb1a2245f58d10faafa2262252fad0322bf015889bd80a706a1f991646f63446319abe805afd444caa2eafa0493167c88b4bd38aa08fd80acaa0ecf914957e64444b47511db993b01edc6479956e94ec1f0c1fa8899455fc8889c11d47e186f6029c0dfb0159455fd0149cdec6887bef5380bdb7b1a21edbd8d10f5dec298736ea98c38acdd829d4aeec18e9de5298716b0ae1b865dd829d2344e9f69dec29871694ae1b86cdd829d2354e1f69ca99c370ebe14c5646b1a3ed3aced115eb0a7b815d463dc0aac6b7057143991e4155cdc15020ee878eec29ee05517ce902895adc15040ee478ef58d7055a1c5f52c794a7b81555f3840a2c6b7054143991e3bd2b5c1568757d0b1ecf9a2051627b90b0d7c2984be55ce0ab43b3e458ff58d1121d7c688776f63443cf59da21e5bd8530e5))))) else (if w<26 then (if w<21 then (if w<19 then (if w<18 then 0x5a560f6462a563b59e9511d9183951ed6fac6888b629cbc38f06a5e5c7af8d10e7d3d6886ce51de43db5f110df19c5782f6d7c60a7c7d63444bf5f130619af8d110cd7c68885df888d11ea1ce8c877e80a647ac798a21ef634441f5f1a220c6e83a6165a0e6b0a197e0d188e1635ca72e23b41698529f29bc479505327e034a49fc44a9dab722321a7f1128befc446a257780a7116be80d4eddc88d446bde02886d7d01a2f17c68e836be3444165e0e69d331bd303b97878a74ccef440ef7b1a2253af8d10ffdec29889d847cd37b7b1a2227f58d1115b18f8a6f6acc5c5ac794a7a15291f35511e568e856f63444a2563e2aa3f28e917c508f9d6f406f4f1de037a7824a31f1adec99978b5c0ef471de077a3825598be0b2d59ea0654447ced46833a785d07a53c39898f8da8fd63445f2873a385d07ad1c39dec6887eebe3443fafd086b1f31bd3156bf460ac7ccef4455bdd182a51ab3170cabf421a744c6f4c0eafd1829d133bd103adec68893eb3b443fb7b0a631f29dc3556dec688c7fd63444a257b82aad733074cadec298744a770d0eb7b1a21d17e8c152795ee0a1d5d3b053fa23b876ad01bd3d5698de9809c4f706d596660f59503bd1d5699de88098acc5f32b5f1a21f711dc3a3a80de9e1d4de94c06e27b83474b4ec1afe81de8e1d4deb4406c59da39fdaf8d10fcfac21ac8bc688bd6563447eb3f58d1191 else 0x2d5e3496e87b5447743da1665f58d110ddc468d8d633d0d1ab19e84cb98cf4345cd5f50823ea1f50977eb1a2239ba34471bdd9a228def63444cb3578325bbd8d111adec6888cc2f2e28dcc7d6a224758d711d3aa8f8b81d5c5c5c357d4202c2e71732a33e6a89940cebd5fa0475eefd9abc1853a1ceb189cc7b541a634751cb1f58d111b6a1fa88b1de3543b319e84ee38cf43571d5f508226a1f50cb3eb1a2235f5899182fac688c16f634416f357830b3f58d1118dec6888bcccd0bbb21af2e08b2879732d15ccb9899d6343bb0c770e88a62b87645d5f5080ad19c5c950b570f25a9d3879136a9c3c89c21e5e915ad48f0a943997313a1ceb18acc7b541a343da14b5f3344519f8468d8b9d3d0d1a319e84cb58cf4345ad5f5081aea1f50957eb1a2233f2344717f99a228bef634416b357830abf58d1117fac6888a6be3440516ae72089715e30527aa9c1225c1f88949adec20c2ecc88e5956660f2cfd634414722ec1e65ace8872dd6760a96fd63444eee639519f67c88709b3e60a84eb3b444ae6639559f2fc8870997e60a84e97b444aee6395201aa739111c55f18856ad4e0c47077c461567cd1116fac4c1887d6344443eb1a221f11770f71977443964bbb054b3eb1a2257a5e43595d7c443c6ebe3056375f1a231d2b07e431b0af9818581fc88c0a7f58207631cac32bbc443845de305423eb1a2203a1558e1d) else (if w<20 then 0xa23cb91d59f3444503b32e6d41599f36a76758858876758b2e96b41e20f53074df5a983b6ffd634460ceae2e13c3571735cc6b8b81cc2d5dc43f3328ead191947768fa5688981ce55c2f439aae59a1cdd52fea5a9b887e66c1d5a32360eed1f58d113039d8b85e87745cb343bba85fc2cdcb52efac4c8bffd63445ffeb1a226ad59f111ffac68891ef634448a22f51cb9352b86589af60a2ead7b061656a670cb135e886569af60a2ccfab44443429de09d97ae104dc1ca8f27e0d7b0b8f4f5a209bace886e1c1cf5171eb3b44432c29ee09d57ce104da1cc8f27d0d7d0b8ecf9a209b74e886e1a1cf9171dd3b444326f5a204797ae102ad1abc151e0e5478f75e9c21681e5ec2ccd3d68815689de42d8c5bd617daf8d10b40f4f51667d63444d35f1a223daf8d1121d6768890445ea396e6a570cb3350f94599f568828c45ea396a6bd10cab35ec14559f568887e85563937189de097846af24bd6768873e9790d1335f110dc1af8c14e0d6768885d85663936989ee097446b724bba768873d9b90d132ef110dc1778c14e0ba768885e8556387969583d878c4ef02e7a544761e11abc8bb7b1a225e5672f0cc0f297966159fb03f74f5a2053947790b52b4f585ee715e0ad43d3d457bf58d1133d7c4c1906be3444835f1a223f66ed106dad68477599bb54474cdda1665abea101735f5302386b437badad48f27466ed5132 else 0x3ab8b8688d5c5cb473a60e88d1a347c55ccca3a7464651dba3e95a2278739570d019cab9681ce75449eb460f8ab99b074e8c8d83b747d63444f0e762e1a033b172d039dea093d8735c451d9f2225cacf9912efac6889c6f6340cd77b1a226bbd8d1126d59e228e31a98bb990d4c7dcd9d508ea5c1d50f1fe9eb4446d8d0d5dca8686bee599d5c152419d5c8fb5f1a2236c6a62ee543531f72dce2e0a928ce2e47d67cd11180eccb9b705667cdb9d9d6216c1d9d62cebbc6888db1718bb950b8c7dcbab8b82a4c2b8b91f69eb444603d2ae6dc1695f36e7a75485b07a754b3b5f1a22301eb1736e0b58f9b73d7a842d83d7a859c359cb591fac4c8c0fd6344607eb1a226ed6be1121fac68892eb3b44493415a3e36c4c6aee242635f71671523a8f08eae47ba33c55196343577221a1afb92675705430675723c6b19788b3129cbb8d094e7dc75c588ea0a23cb91dd9f34445c3972e6da14b9f36d7675885a872f58b35aa66e22cc4c6aee342635f71e71523a8308eae477a7ad11170e6ab9b685357cdb5e9d5216a1cdd52cdc5a9788807ac5cda42d63e6d3f58d11313ab8b85f07ac5cb383d7a85fe26bcb590fac4c8c07d6344603eb1a226cd69e9120fac688926be34448ec19a3e30f53074e15a983b70d71623b0b1ae2e03f60cd1f1778ca3a702c651db823ab11d3f0579723a94668f8bbc6c1d3816360edc15c588e9f)) else (if w<23 then (if w<22 then 0xd674c19a6b3b444d359da2267633c2cec8bd788b8c7eac45c7073aa6df2f6b117294a7b8c14a5adc60b5f1a23074b8b70374cd83e21b46c1f10de8a91d79847572d7a438b72283547bc241ae2de139cea90f7c1cea97cd2e2dc1102bf3860c1df9430674afa08de35c5c38b0762e5cb5e3c44e9a438b796206cf9cad8367ca57f58d113e794f4897ef63444c75f1a22616323ad728f1a3a96458d1dcb1e328eb1f2be42c6495f2168bcab90f45f5f1a23214b8b70367a983a17ad4c1d8bddd085e3473aa0ec919d50f64e74c1d3623468f8669c347d0a6a1a3e8534459f4ef172ae1f3839572f9ccce2a9452e2dc0d4abf3820a5df9410577c2168ce2ec5c3930762e5c8f1bc44e8a438b72ad444f9c3eb227ca1fbd8d113cdec681986f63444c37b1a225d67c434eab8ce9820d9f3053aae73a2083bd8d1139d6768894b3ac43996c3b868a85eb10e6567d8b02fd8f705152cdd82a2b51dc3854b0ee1a6c54f706152add8322b63dc14d8b3760a9444770e95253b869b113dc1a548b760d8acaf7053625dd82a50a9dc38d8a0ce9e20d9f10d11957b831b0aeec1928a1ce8e20d9f30511859da3a53aced1127b0e687335ccc1d15ae460ecad9d30744ab0e687324ccd1d1566468ecaaf19474e894e687325ccc1d156e460ecaaf1b074e8b3e6882f58567c452c2f2e229aced112ead183e2b3d4c1d1296a60ec95f58d113d else 0xd5183b757d634450ceae2e1a6357172d33abea09ce8f915465e9ea2278b4f5913cfac688a16be340d035f1a2281af8d1138b0e6b83558567c172c2f2e0b985717250b0e6b834c5ee6416e3f7220b7839d52e594e6b834d5e66416ebf3220b783bd42e5b3e6883358567c462c2f2e231aced1131b0e6b82e31745c9410ba3e4a1ab8b82a5c2b8b91fcdeb4416d8d3aa5ca869dd2e5ce75485c8ce754b4aef1a20b6c6bd42e5435ee172e77a842e4677a85a561cd7118767c8898ab3e644c7eb1a22839abe1134dec6889beb3b444dac39a1cd373307458b9183b2c611d5c93ec39ae0d117b9905a8fdc882d60e754b92539ae0c373307459b9183b2cd78c1d3a6cf9a20c96159f117b0bcb88beb3b444c2b460f8b0c4d5724f426af927e71523ae308eae48337ad105a634ea97221a774b9339d5216e339d52d0ad183e2cdccc1d3a6e460edd3bd8d113e3738b85f8cec5cb48677a865361cd7117767c88982b3e644c3eb1a22819a9e9133dec6889b6be3444d722ec1ccface88663d6760a31b5f58418759c868af35e886589af60a2c6b3b4445b4bc868af74e88658ba760a2c697b4445b5f1a209d8abe30e2c1df11715d3b444becdc868aface88658d6760a2c59bb4445aef1a209d4ade30e2a1ef11716b3b444be6f5a209d0adeb0e281ef5171697b444bf5f1a2057aa7390b92b5f185fead4e0ae43d7c457ff58d113f) else (if w<24 then 0x6beb083569eb441be2fab20d51fd5106a8f72158e6be3441beafa320d55fd1106aaf72148e59f3441aacdc84e3966e4351cd67688a1dde3441bf2f6320d59fb1106acef2148e69eb441ab4bc84e39a5e4351cba7688a1ebe3441ab59c84e39ace4351c9af688a1eaf911471ebe22286b5f19143fac688a2eb3b40d1359da2289aced1142d0d6b837e5e56419f3f2a20ced79a905cd3d6883729f5641a5cfaa20d2e15af11bd7c68833d5e664172bf3220b9857d42e6b3e68834d8567c46ec2f2e23774ed113ebbc68833e5e5641733f2a20b9467d42e6d3d68834e8557c46f42eae237aced113ed7c6882e31af50b990d7b85cdabea10ba1abea169e86b5c46f39ea227d94f5913efac688a26ad7844ff5f1a2283aced1140d2f21a3629790f3b1cbc859d8e5e42d1ab1f2167658f90b46ac5c87a35af8d113dacc1f21c2a60f991dd307c88e5afac107a438b724222c7bcb59162de5ad113eb3bacc1f2239abe7041cd7f2820f5f842d1cc6b8b873615c5cb9abc7889d548716f2da889f39dd644f94ef7b1a2287778d033ebbc6889f6be3444f3435a1cddab307463d5183b31bd4c1d1774bc868d6a7d5906873ea883439b90ac673460f4c77330745db9183b2ed78c1d3aacf9a20d166e42719b3721a8ceb3b444f2b460f8c7ab30745dd5183b2ee74c1d3ab4f5a20d1a5e42719d2f21a8cdd3b444f33460f4bbab3074ea else (if w<25 then 0xb0af98425518f8a2d4668f9214353e375b1af884204cd9f6174f5a228f623b868c5e521eb45857cc086c4f70518e9f940a75e560eb458d7c40847a9e31fdab3d40d4aa11f3108354f9b1ace8e60e35463e2211599f26a0754f8b1ace9e20e22f4e1d4ddec688a67163475eb83635af3c2b19d79e11b1ebc70ec475e7866c5af1c3561d78e1a366bbf12b475e7886b5af1c4559d78e2235ebbf11d475e388cd5aefc46a9d77e2346eba7163475e78a635af1c5519d78e2a31ebbf15c475e38acc5aefc56a1d77e2b466ba7163475e38b0b5aefc5899d77e2c45eba7163475df8b195ae9c58d1d74d63478c27d63445eac6b11d15f1b1a179b19c8744fcac645e6c6b11d13f2363178b11cc7447cec445e6c4f11d13f3362178b19c87447cd5845e2c6b11d11f346c177ad1d0743fd2b445e6b5311d13f435a178ae1c87447d15645e2b8b11d11f446b177b11cc743fd1d445e2a8f11d11f466a177b19c8743fd1aa45dec6b11d0ff468d1748d1fa841fd63445e635711d13f531a1788e9c87447d54645e23ab11d11f5463177951cc743fd5c445e22af11d11f5662177959c8743fd5a845de56b11d0ff568c174ad1fa041fd63445e1ab311d11f585a177761c8743fd62645ddd8b11d0ff588b174b11f9841fd63445dd58f11d0ff58ca174b19f9041fd63445d2c6be21062c68fd84dec688a36b390d1c32f6320df9fb1106f else 0xd67443c36f1aa0b25e9d116abbca982c9ba7443aaef63443477b1a22b9bd8d109ddd58c148eee5440bf76ac21b7bca98291b1a3f042ef2a60d23772a21b71aa372767bc2a8ab6f63440bf7a9c21b77e8d1056dec688256f53843877a9c21bfbd8d10db9531b93b5de14c55b7b1a21c3bd8d10dfb1af81616f2a60d677b1a213dbd8d11587d03ac29a7c1d637270ee2887778d10c15af7086beb3b4454cc0eee83083e75892948dd30c6b3a21a453f88b0929f0758dbbf429829ebd18c124795a388793f418d7ce51d10ee5d8b0b5b5f0a61b9a5e53092d7c2986db5c5c630531ee32a6aef1821dbbc68839adec60b5b59da22a5bd843569c6c5c363ef63055a77b1829ff9d8b82c7dec688a75508f9a387a8c79f3615f308faa31f14756541f2c87a9c39f3635f108f17a78c946aca83b2aa847cd022953e6f894af9845d518f8a0633c559502b53e2f895af8845c1d3c6df3467aa30b1523e68110abf37c5857cc22e2ac7c50359e22ca811abf17c58d7c422e8e9e32f9ab3d4185a8ce1e11054cf9d5eaf087981539c1c22159f166a855cf8d5eaf183981bd8d114adec688a6cea9cc5ee754e62eb3aaf117b9d5788be4eabc45d7466ae30b3aa73168c6c5c3634eabc45a37b1829fd9d8b82c6d7c688a6d88ee1a3579487af7623b868bb13dc146d67283aa179583af7627b828ba327ccbe44cddc242a847cd174153e775)))) else (if w<30 then (if w<28 then (if w<27 then 0x9a9ed0af2d5f846066abb22bdf58d1165dec688b24c8d63e0e5473e31d952e70a4d4b43c506a991e280654b9d3d933670a0353d3855aa5e9c2ac358d9eaf1a3af18e951cf8c3e54b9c280b574e15699ba70ab1562e7ab8d5a33e0e6a991d3c1578f98e86e687ab835e5e63a2b991eae1578f987951ef0a54c8d7c641a3b8b301952e70a1d4b43c4fea991e27c654b9eb19336709f2f2b38ad278d9c5682cf9b2bb51dc3980f9035cb2654b9c27cdc9ce2b4ae2e715a0b5e5cae8d5a3e6426a991eb06bde2180971ed0aeaaf7846025cbb22bbf58d1164fac688b1ef614c5bf53170f1b778c158f5bc60dbde465e1e374bd10eb9778c157bd7c688c3ca53dc1d6235ee0e92b5b82a281dc8f3bb88ddc27140fea6a9623c3c7688d7b8a84ad6e0ace07723eadba8e90f481afa9baca53dc1d054e1fb19a52b874f7295b84e581fc8d52cf9a22219d888edf1aa7ccb4ebe34457e529ee2a12a3f315bd2f443abef63443d2077e46ebbd8d110cd3d6886d6f634457b5f1a22bb61c3a6aa58d707490a746ba4accfa210c8695f349bf111a54ef4a704451b9c1db62f99a2efbf380a644b9f441d04f5a3aa760e53d54de94e054addd80bbefc446a220eb1aedbdec6886427f406d4deb3828e99ae44b54de94e059ab8f703d91bbb81e8353e34f6075f1a7a6f634430efce02ab77e7014c3ce5e8855ef634456f5f1a22b57e8d1176 else 0xfac688b6685563b3e52be0d558c4ef188943f8a55611abce22560ee863631f14dcb11f836e1c9fb059f4f5a232b295f06c8c54f58c6ca1fc5323073d471b615d8c4dbbc0d171dde14c38f5f1a22db11778d71c5397884e0d4bcc24e4e5e2cf117e8c5abbc0d1725de14c39359da22db033bab71ac19ba84d444ddc25d066eacf033f2a5ad7c443726be305392e9c86adba1558e32991f5854e313bc37a663d4553846af2deb18c57195701dd37aa846edbdaf8d116bd3d688264c8fac267153d61c1331ea299c1cf517059f10d132b13e29c1519f06e0d7c688b56f63445fae33a63102f8d1d13d67688b3c073bd24ae8d70460227ee2dd131e9d4a5c674c52d898af553739d10db51ea0f6f44c7b8d9a83374e13af85315557e7087ceb3b445ed0cef320d6623a6d6dec6882cef63443a6ccc74497433f44e7446f5ca9ace1f43675f0a62a353d382e357e60cb4e8d7a0a72ef1a21bea3de82f8d67688b44c8d7c4f63475e307952e70a5d4b43c5c6a991e2e0654b9da3933670a378d43c61bca91e30c358d9eb92a39f183f5cc88bee54b9c28ee2d0f187726478c31562e7ae54ce9c308d6b4e2b6ab3a715b0abe74c3cc8d7c60fe72a22fb562e70a3d4b43c61ea991e30c654b9eb9933670c239ab38adaccd9c56c2cf9b30ff58d117dfac688b0654b9c308ea9ce2b6b52e715b0b5e5cc38d5a3e646654be2b2757e2181) else (if w<29 then 0xd63e88bc28c1bbad95858f95a6c4c7cadaa163e49a8c1bbad552e0f9586a707cac0d43774b2701bbad55318f9586a8c7cac1133774b28e91f2c4c7c2b95ca3e0dcae0a3e6e7888ea3bcc746a91d7c14a5ef0c56163e5d832a7bc30d898f9762c4cfcda56163e6008ea3bcc344e91d7a13b0fd0bd19a876302ec5f42f46a91d8c13b0fd5dcd1f60a6872a3bcc335291d7a14acfd0bce1a8763032b5f42f38a91d8c14acfd5dd11f58a688ea3f4bb28e91d966c7f217fd19f50c4ab1fc45ff46bd23131fd51163d7c688bb98d5c3e04c6ae1f0062770f8085a1eebf96a5c3e019887bafe8c63dd7f31ae2e9168cd43d7b446b1ebba3350f5dcd1978c4e70d43d77445de313a32af189d635c8bbc6b523ac2c2c2dd2f1ad48eafaa163e4b44f523abeb850f92d1ad48eaea5a83e4ab53523abec650f92ce2d48eaea6263e4aa8f523aba98d0f92b1afa90a611a3f57858d11be04caf21d2e23a56f5e85d5b83958d11be00a95ee12c22a5ef5d4657b838d8991be00b956e12c23a56f5d6655b838cad6e45fcd6a6e12a1ab0fd89cd1f60a656a11be00c756e12c1ca56f5d85d5b838bb16e45fcd89ee12a22acfd89d11f58a62b1ee45fcd8d6e12a23a8fd89d19f50a658d7c448b46bd21e00c6bdd77d7c688ba445fa316eef0345cb778530e5d7c688b740cfcacca6a570efd350f957efac688b0c0cfcadc75f110edfaf8c156f else 0xc1cea9b414f4bc4ac19735df151d0777b60d9ba95a73523be30762e6f783bd437c1a5e5a98032fcd42efd086b00acdd91304e6f4885ef63446035f1a22ff1a3c5d25d7c688bd46a91f2ea3350f9731aa47cb988d63e5b44e91f2e63350f96d1aa47cb668f12e5835291f2e5c350f96ce2a47cb688f0ee5828e91f2da33c2b9611ae0dcb011ae6e7988ea3f50f46a91da701ad7d3ed19a876940ab3f4fb46a91da411b1fd31d11ac76740ea3f4fb44e91da419b17d31d19a876706ac3f4c746a91d9d5a307d81cd1f60c5b12a3f4fb35291da421ad7d31ce1a876708ab3f4c738a91d9d622c7d81d11f58c588ea3f4c728e91d9d63287d81d19f50c5d8d11f60746bd23171a07dd65d7c688bcc688f7605a338ba499a32f18bd67688bcb501bbae5aa60f968cd507cb461437756a35c1f2d1070ddd5a438aeead0e2a7e4bb5291f2dd9950f96ad4a47cb54670ee57a7291f2d599c2b95ed4e0dcaf0d4e6e79312a3bcfb46a91d7ec2b0fd2fd19a8766306c5f4bf46a91d981ab0fd0cd11ac763a06c7f4bf44e91d9813b0fd0cd19a876382ec5f43346a91d8e1ab0fd5ecd1f60a7072a3f4f335291da00cad7d30ce1a8766852b3f4c338a91d9b518c7d80d11f58c5072a3f4c328e91d9b59887d80d19f50c556a11f60346bd2314e207dd64d7c688bc54788f5f622c7bb00d183dd80463e2e91e88d63e1f3465e315a22ef18a)) else (if w<32 then (if w<31 then 0x3630b7798b195bbcec2c2dcf963446f243620f7790b117bbcaa303dcf762646f243630b7790b195bbcab302dcf763446f2335a137788ad19bbc5aa60f8f55a846f2435c0b7790ae15bbcac2c2dcf75c446f233620f7788b117bbc62a58f8f554646f233630b7788b195bbc63a50f8f563446f2231aa3e7808d53f3c0c6b8b90f1aa46f2431d0b77908e95bbca52c2dcf71d446f2332a0f77889517bbc6a858f8f515646f2332b0b77889595bbc6b850f8f52b446f2235a83e780ad43f3c0d6b8990ed5846f232ec0b77887615bbc6c650f8f4ec446f2236263e780b133f3c0d8b8790eac646f2236343e780b1a3f3c0d8f8590f635f10fadec681ba6f63445d37b1a2309599874bca5e8b84de15c5cb063370e9910bd5709a19cab9a9d6661d32297a2e13433b1735316739ac6585f584613ba11dc2159de36e0acef1b4dccf114683ba1e99285c63f6f77423a51615c5cd574f5a23040d99af8dc14af9b629bba43db073aa6f7af8d1182065cd7c6e0ac7cdb15ddc21ed83bd437b1ace5ac18367cd638d89fc2faacdd91314eef08866f634460759da23010539ae9a8b3a474d611d5c9ce3370e9330bd5709919cab9a953066ba7252d7c3048cb9f09819d8b9c6d50e1dd444bce69eb617d61174f4a4770052f78db6a338ced13323d5820e6a7a4c2a741de3738a91d3984757351d19e2a8b83666bb8109b9aedaa6ee90f5 else 0xb838b9bb674c1d61a3347c86c8ce2bd1166715688b9e90b46b172ae2df8395736f78ce2ac7d660f90d91bc47a22cde22d1177c2168d62ec5c5bf0762e6def1bc458fa438b72b54478f442b23c5a21bd8d113ddec681c1ef634460f7b1a2321bd84356edec443676f630533b7b1a2317614f708015387e7bd313dc238d6a0f9ef446b728eb3e6889d9d5a83be46a9c3df3ab2a0ec5b18e563f889d3f3da52be611a63547cf6943f9146dde3444adeb111ef6b58c1f7bd3d688ca4ac72b1fc54e1f9ed615f308d35a83e7b581fc8a366f5a2256f4a88f7b5a560fbdebe344652c6395850ace43d5bdec44363bb382b56f7b18298fbd8d118edec4c1c3ef634461f7b1a23153ead116cb8c5c3bddc23e55ef4bda2329bd84356ddec44366ef63053375f1a231529598e7f1518f77b4353dc204d622dded056b72819f568895989ddc3e046aee5f1ab2a0ec4b18e563e87153f3d21a9ee11654747cf482b5b945dde34440614eee2eb03577375d3d688c2ca53dc1f854e1f9eb615f308c35a83e7ad81fc8a32cf9a221ef4a88f685a560fb46be34464e5639584f153f315adec443634747c8d6b7b18298dbd8d110bdec4c1aeef63445777b1a231363c88f65aa6647b2573223d91a3c59ac763c88f6488f15eb1c678ab58f58d11eef2bc88f64a8f11eb1d6788b58f4ad11eef61e1ad63cec447bbe56323ddf58d7232563446f25) else (if w<33 then 0x4ec23e9ab1623f48d9b10fa47bd8c85786ac23e91ef6340de37b1a22f1bd8d11969f5688b0dc62e1d9ee11f2acfbb2a0ac5781be2b3ef6221b177b18298bbd8d1194b18e563c851ddcbbe15731c405c5770ef81dc8f1014eef040dc2aee2a8a0777354dd9505624a53dc3be2af722074c4f71548eadc181d11adcd52cf9a20a3ba15c2e7dd9aa073eecaa257c8af29c4088af7954dec44362306ade5537b182989bd8d10e7dec4c1afef634457f7b1a232751e23d604cf166b22878af59358d11ef0a9e23d64d2b447bc676223de358fa232cac646f3746c0f790a1617bc855303dddc4589ef213540f7770aa17bbbaa858f8f0ac646f3646b1379021599bc813a60f9da456a6f202ea83e7687543f3b53a60f8f6ab846f3646c0f79021617bc814a58f9da4589ef2032a63e7689533f3b54a58f8f6ac646f35463a3e8fa11d3f47d18e8f9e244757d1f2a3a3e78851d3f3c518f8b910a3a46f364650f79021297bc815858f9da44a9ef2036263e768b133f3b55858f8f6a5646f3546b83e8fa15c3f47d1ae0f9e245717d1f2ab83e78855c3f3c51af899109d846f3546c63e8fa1633f47d1b18f9e2458d7d1f2ac63e7885633f3c51b387910ac647d2616347e911b1a1f48b7b190aeeac647d22dec681bbef63445df7b1a232563e42c66b1f2168c58b90f4637b1a23234b8b70827a983a4ead4c1da75d2be821b71717176 else (if w<34 then 0x8d5237a2468d1f4fe3429fa7f1a347d348c8abe9fc6551f4d230a9fa691a347d21888afe9fc45d1f4d220e9fa6913347d21843abe9a42d51f48606a9fa431a347cf3688b3e9fb4651f4d1a129fa68d4347d21644abe9a33151f48588a9fa42e2347cf3444afe9a231d1f48508e9fa42a3347cf3223abe9098d51f3cc46a9f9e71a3c5c8a8d523ea1462a3f5023350fa8108ad7d368d523ea0442b3f4da2358fa6c88b1fd2489d23ea0462a3f4da3350fa6cc8b17d248d523e9b342c3f491a360fa49bd6889796a523ea0382a3f4d9c350fa6d08ad7d2471523e9b442b3f4922358fa49bd88877951d23e9b462a3f4923350fa49bd8c85798d523e926f6340de77b1a22f3bd8d119768f166b2eb1a23de74ad11ef3aced11976ac237a0b4689bcd1a14cde68d5307d1e6455379a33541f4798aa1fa3cd5307cee4457379a235c1f4790ae1fa3c9d307cee22b8be8f17541f3b83aa1f9dcd5307c7c6ac237a034651f4cda129fa66d1947d20644abe99b2a51f4818529fa40d1947cf2444afe99a2e51f4810729fa4099947cf221cabe9016a51f3c83529f9e4d19c5c896a5237a0346c1f4cda161fa66d1b07d206458be99b2ac1f4818561fa40d1b07cf24458fe99a2ec1f4810761fa4099b07cf221d8be9016ac1f3c83561f9e4d1bc4c896ac23e9c31623f4d59b10fa6a458d7d236ac23e9aa1633f48d1b18fa47bd888778 else 0x6f6344666c688fa8b6308fd44b1943ea258435f506c688fa89620cfd41b1163ea0d4447f4dec4c8fa896308fd41b1943ea0d6445f4dec688fa835a10fd37ad183e9bb4459f496b508fa895c08fd41ae143ea0d8435f4deb888fa83620cfd37b1163e9bc4457f496a8c8fa836308fd37b1943e9bc6455f496c688fa6f1a14fd258d1a3e92ef1a22dea3548fa891d08fd418e943ea0ca435f4de3a88fa832a0cfd3795163e9bd4447f4962ac8fa832b08fd3795943e9bd6445f4965688fa6f5a10fd25ad183e92ef5a225e9ab08fa82ec08fd3776143e9bd8435f495d888fa6f620cfd25b1163e92ef6221de958c8fa6f6308fd25b1943e92ef63215eac688fa4bbd8d037adec688bd6f634466358d11ef5af8d1198))))))
def vk (i:Nat):Nat:=qb i fun i=>(wp (i/124)/ Nat.pow 2 ((33*(i%124))))%8589934592
def vI (i:Nat):Nat:=qb i fun i=>(0x41ea070ff47e8be25ed2f4178abb15d42e79723b84dbb6d9b6beb56da76d0f66fb2e5932c7862eb0cd806ba35c02d7167cb185792b2954aa85530a9014289ea4df26392ce93d491a41d1ce8c9453a2390d48404041fb0f827933af9cd8e326fe3709ae8d3667932998bcc1c5f12e916c0b1a5672a314949f24de26092a090645921d90207a43961a70ccc60c2d41560a544fa26312288b04221f70ed06ec3481880b4851424610007182d8100000/ Nat.pow 2 ((13*i)))%8192
def z33:((List.range 1).all fun i=>qM jO 2 (xh i) 1 xF (x9 i))=true:=by decide +kernel
def z34:((List.range 2).all fun i=>qM jP 3 (jO i) 2 xG (ya i))=true:=by decide +kernel
def z35:((List.range 3).all fun i=>qM jQ 7 (jP i) 3 xH (yb i))=true:=by decide +kernel
def z36:((List.range 7).all fun i=>qM jR 14 (jQ i) 4 xI (yc i))=true:=by decide +kernel
def z37:((List.range 14).all fun i=>qM jS 38 (jR i) 5 xJ (yd i))=true:=by decide +kernel
def z38:((List.range 38).all fun i=>qM jt 107 (jS i) 6 xK (ye i))=true:=by decide +kernel
def qU (lo hi:Nat):Bool :=
  (List.range (hi- lo)).all fun d=>qb (lo+d) fun i=>qM qQ 410 (jt i) 7 vk (vI i)
def wq:qU 0 10=true:=by decide +kernel
def k4:qU 10 20=true:=by decide +kernel
def k5:qU 20 30=true:=by decide +kernel
def k6:qU 30 40=true:=by decide +kernel
def k7:qU 40 50=true:=by decide +kernel
def k8:qU 50 60=true:=by decide +kernel
def k9:qU 60 70=true:=by decide +kernel
def wa:qU 70 80=true:=by decide +kernel
def wb:qU 80 90=true:=by decide +kernel
def wc:qU 90 100=true:=by decide +kernel
def kI:qU 100 107=true:=by decide +kernel
lemma wd (i:Nat) (hi:i<107):qM qQ 410 (jt i) 7 vk (vI i)=true:=by
  have hrange:∀ lo hi':Nat,qU lo hi'=true→ lo≤ i→ i< hi' →
      qM qQ 410 (jt i) 7 vk (vI i)=true:=by
    intro lo hi' h h1 h2;unfold qU at h;simp only[List.all_eq_true,List.mem_range,qk] at h
    have:=h (i- lo) (by omega);rwa[Nat.add_sub_cancel' h1] at this
  by_cases h0:i<10
  · exact hrange 0 10 wq (by omega) h0
  by_cases h10:i<20
  · exact hrange 10 20 k4 (by omega) h10
  by_cases h20:i<30
  · exact hrange 20 30 k5 (by omega) h20
  by_cases h30:i<40
  · exact hrange 30 40 k6 (by omega) h30
  by_cases h40:i<50
  · exact hrange 40 50 k7 (by omega) h40
  by_cases h50:i<60
  · exact hrange 50 60 k8 (by omega) h50
  by_cases h60:i<70
  · exact hrange 60 70 k9 (by omega) h60
  by_cases h70:i<80
  · exact hrange 70 80 wa (by omega) h70
  by_cases h80:i<90
  · exact hrange 80 90 wb (by omega) h80
  by_cases h90:i<100
  · exact hrange 90 100 wc (by omega) h90
  · exact hrange 100 107 kI (by omega) hi
lemma comap_cliqueFree {α β:Type*} {G:SimpleGraph β} (f:α↪β) (hG:G.CliqueFree 3) :
    (G.comap f).CliqueFree 3:=by
  intro s hs;refine hG (s.map f) ⟨?_,by simp[hs.2]⟩
  intro x hx y hy hxy;simp only[coe_map,Set.mem_image,mem_coe] at hx hy
  obtain ⟨a,ha,rfl⟩:=hx;obtain ⟨b,hb,rfl⟩:=hy
  exact hs.1 ha hb (fun hab=>hxy (congrArg f hab))
lemma yB (G:SimpleGraph (Fin 1)) :
    ∃ i:Fin 1,∃ π:Equiv.Perm (Fin 1),G=(qa 1 (xh i.val)).comap π:=by
  refine ⟨0,Equiv.refl _,?_⟩;ext a b;rw[Subsingleton.elim a b];simp[SimpleGraph.irrefl]
lemma yC (G:SimpleGraph (Fin 2)) (hG:G.CliqueFree 3) :
    ∃ i:Fin 2,∃ π:Equiv.Perm (Fin 2),G=(qa 2 (jO i.val)).comap π:=by
  obtain ⟨j,π,hπ⟩:=yB (G.comap Fin.castSuccEmb)
  have hsymP:qd 1 (xh j.val)=true:=by
    have h:=wY;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  have hsymN:∀ m<2,qd 2 (jO m)=true:=by
    have h:=kL;simp only[List.all_eq_true,List.mem_range] at h;exact h
  have hrow:qM jO 2 (xh j.val) 1 xF (x9 j.val)=true:=by
    have h:=z33;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  exact z6 (by decide:0<1) jO (xh j.val) xF (x9 j.val) hsymP hsymN hrow G hG π hπ
lemma yD (G:SimpleGraph (Fin 3)) (hG:G.CliqueFree 3) :
    ∃ i:Fin 3,∃ π:Equiv.Perm (Fin 3),G=(qa 3 (jP i.val)).comap π:=by
  obtain ⟨j,π,hπ⟩:=yC (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
  have hsymP:qd 2 (jO j.val)=true:=by
    have h:=kL;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  have hsymN:∀ m<3,qd 3 (jP m)=true:=by
    have h:=kM;simp only[List.all_eq_true,List.mem_range] at h;exact h
  have hrow:qM jP 3 (jO j.val) 2 xG (ya j.val)=true:=by
    have h:=z34;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  exact z6 (by decide:0<2) jP (jO j.val) xG (ya j.val) hsymP hsymN hrow G hG π hπ
lemma yE (G:SimpleGraph (Fin 4)) (hG:G.CliqueFree 3) :
    ∃ i:Fin 7,∃ π:Equiv.Perm (Fin 4),G=(qa 4 (jQ i.val)).comap π:=by
  obtain ⟨j,π,hπ⟩:=yD (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
  have hsymP:qd 3 (jP j.val)=true:=by
    have h:=kM;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  have hsymN:∀ m<7,qd 4 (jQ m)=true:=by
    have h:=kN;simp only[List.all_eq_true,List.mem_range] at h;exact h
  have hrow:qM jQ 7 (jP j.val) 3 xH (yb j.val)=true:=by
    have h:=z35;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  exact z6 (by decide:0<3) jQ (jP j.val) xH (yb j.val) hsymP hsymN hrow G hG π hπ
lemma yF (G:SimpleGraph (Fin 5)) (hG:G.CliqueFree 3) :
    ∃ i:Fin 14,∃ π:Equiv.Perm (Fin 5),G=(qa 5 (jR i.val)).comap π:=by
  obtain ⟨j,π,hπ⟩:=yE (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
  have hsymP:qd 4 (jQ j.val)=true:=by
    have h:=kN;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  have hsymN:∀ m<14,qd 5 (jR m)=true:=by
    have h:=kO;simp only[List.all_eq_true,List.mem_range] at h;exact h
  have hrow:qM jR 14 (jQ j.val) 4 xI (yc j.val)=true:=by
    have h:=z36;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  exact z6 (by decide:0<4) jR (jQ j.val) xI (yc j.val) hsymP hsymN hrow G hG π hπ
lemma yG (G:SimpleGraph (Fin 6)) (hG:G.CliqueFree 3) :
    ∃ i:Fin 38,∃ π:Equiv.Perm (Fin 6),G=(qa 6 (jS i.val)).comap π:=by
  obtain ⟨j,π,hπ⟩:=yF (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
  have hsymP:qd 5 (jR j.val)=true:=by
    have h:=kO;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  have hsymN:∀ m<38,qd 6 (jS m)=true:=by
    have h:=kP;simp only[List.all_eq_true,List.mem_range] at h;exact h
  have hrow:qM jS 38 (jR j.val) 5 xJ (yd j.val)=true:=by
    have h:=z37;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  exact z6 (by decide:0<5) jS (jR j.val) xJ (yd j.val) hsymP hsymN hrow G hG π hπ
lemma yH (G:SimpleGraph (Fin 7)) (hG:G.CliqueFree 3) :
    ∃ i:Fin 107,∃ π:Equiv.Perm (Fin 7),G=(qa 7 (jt i.val)).comap π:=by
  obtain ⟨j,π,hπ⟩:=yG (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
  have hsymP:qd 6 (jS j.val)=true:=by
    have h:=kP;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  have hsymN:∀ m<107,qd 7 (jt m)=true:=by
    have h:=kQ;simp only[List.all_eq_true,List.mem_range] at h;exact h
  have hrow:qM jt 107 (jS j.val) 6 xK (ye j.val)=true:=by
    have h:=z38;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  exact z6 (by decide:0<6) jt (jS j.val) xK (ye j.val) hsymP hsymN hrow G hG π hπ
lemma yI (G:SimpleGraph (Fin 8)) (hG:G.CliqueFree 3) :
    ∃ i:Fin 410,∃ π:Equiv.Perm (Fin 8),G=(qa 8 (qQ i.val)).comap π:=by
  obtain ⟨j,π,hπ⟩:=yH (G.comap Fin.castSuccEmb) (comap_cliqueFree Fin.castSuccEmb hG)
  have hsymP:qd 7 (jt j.val)=true:=by
    have h:=kQ;simp only[List.all_eq_true,List.mem_range] at h;exact h j.val j.isLt
  have hsymN:∀ m<410,qd 8 (qQ m)=true:=by
    have h:=kR;simp only[List.all_eq_true,List.mem_range] at h;exact h
  have hrow:qM qQ 410 (jt j.val) 7 vk (vI j.val)=true:=wd j.val j.isLt
  exact z6 (by decide:0<7) qQ (jt j.val) vk (vI j.val) hsymP hsymN hrow G hG π hπ
def vJ (vf:Nat→ Nat→ Int) (a b:Nat):Nat→ Int→ Int
  | 0,acc=>acc
  | k'+1,acc=>jL (acc+vf k' a*vf k' b) fun acc'=>vJ vf a b k' acc'
lemma xe (vf:Nat→ Nat→ Int) (a b:Nat) :
    ∀ k acc,vJ vf a b k acc=acc+∑ i∈ Finset.range k,vf i a*vf i b
  | 0,acc=>by simp[vJ]
  | k'+1,acc=>by unfold vJ;simp only[j6,xe vf a b k',Finset.sum_range_succ];ring
def vA (fk:Nat):Nat :=
  let t0:=(fk/144)%12;let t1:=(fk/12)%12;let t2:=fk%12
  let p:=zj (q7 t0) (q7 t1) (q7 t2)
  (p.1*12+p.2.1)*12+p.2.2
lemma yf (fk:Nat):zV (Equiv.swap 0 1) fk=vA fk:=by
  unfold zV vA;simp[Equiv.swap_apply_left]
def jT (fk2Tab afSwap:Nat→ Nat):Bool :=
  (List.range 12).all fun t0 =>
    (List.range (12- t0)).all fun d1 =>
      qb (t0+d1) fun t1 =>
        (List.range (12- t1)).all fun d2 =>
          qb (t1+d2) fun t2 =>
            qb ((t0*12+t1)*12+t2) fun fk =>
              fk2Tab (vA fk)==afSwap (fk2Tab fk)
lemma j4 {fk2Tab afSwap:Nat→ Nat} (h:jT fk2Tab afSwap=true) :
    ∀ t0<12,∀ t1<12,∀ t2<12,t0≤ t1→ t1≤ t2 →
      fk2Tab (zV (Equiv.swap 0 1) ((t0*12+t1)*12+t2))=afSwap (fk2Tab ((t0*12+t1)*12+t2)):=by
  unfold jT at h
  simp only[List.all_eq_true,List.mem_range,qk,beq_iff_eq] at h
  intro t0 ht0 t1 ht1 t2 ht2 h01 h12
  have h1:=h t0 ht0 (t1- t0) (by omega)
  rw[Nat.add_sub_cancel' h01] at h1
  have h2:=h1 (t2- t1) (by omega)
  rw[Nat.add_sub_cancel' h12] at h2
  rw[yf];exact h2
def jI (nf:Nat) (afSwap:Nat→ Nat) (qN:Nat→ Nat→ Nat):Bool :=
  (List.range nf).all fun a =>
    (List.range (nf- a)).all fun d =>
      qb (a+d) fun b =>
        qb (afSwap a) fun fa=>qb (afSwap b) fun fb =>
          (if fa≤ fb then qN fa fb else qN fb fa)==qN a b
lemma jY {nf:Nat} {afSwap:Nat→ Nat} {qN:Nat→ Nat→ Nat}
    (h:jI nf afSwap qN=true) :
    ∀ a< nf,∀ b< nf,a≤ b →
      (if afSwap a≤ afSwap b then qN (afSwap a) (afSwap b) else qN (afSwap b) (afSwap a))=qN a b:=by
  unfold jI at h;simp only[List.all_eq_true,List.mem_range,qk,beq_iff_eq] at h
  intro a ha b hb hab;have h1:=h a ha (b- a) (by omega);rwa[Nat.add_sub_cancel' hab] at h1
def zx (nf nvec M:Nat) (vf:Nat→ Nat→ Int) (afSwap:Nat→ Nat)
    (qN:Nat→ Nat→ Nat) (lo hi:Nat):Bool :=
  (List.range (hi- lo)).all fun da =>
    qb (lo+da) fun a =>
      (List.range (nf- a)).all fun db =>
        qb (a+db) fun b =>
          qb (afSwap a) fun fa=>qb (afSwap b) fun fb =>
            let k2:=if fa≤ fb then fa*1024+fb else fb*1024+fa
            if a*1024+b≤ k2 then
              decide ((qN a b:Int)-(M:Int)=vJ vf a b nvec 0+vJ vf fa fb nvec 0)
            else true
lemma zt {nf nvec M:Nat} {vf:Nat→ Nat→ Int} {afSwap:Nat→ Nat}
    {qN:Nat→ Nat→ Nat} {lo hi:Nat}
    (h:zx nf nvec M vf afSwap qN lo hi=true) :
    ∀ a,lo≤ a→ a< hi→ ∀ b< nf,a≤ b →
      zn (a,b)≤ zn (qR (afSwap a) (afSwap b)) →
      (qN a b:Int)-(M:Int)=(∑ k:Fin nvec,vf k.val a*vf k.val b) +
        (∑ k:Fin nvec,vf k.val (afSwap a)*vf k.val (afSwap b)):=by
  unfold zx at h;simp only[List.all_eq_true,List.mem_range,qk] at h
  intro a hlo hhi b hb hab hmin
  have h1:=h (a- lo) (by omega);rw[Nat.add_sub_cancel' hlo] at h1
  have h2:=h1 (b- a) (by omega);rw[Nat.add_sub_cancel' hab] at h2
  have hle:a*1024+b≤(if afSwap a≤ afSwap b then afSwap a*1024+afSwap b else afSwap b*1024+afSwap a):=by
    unfold zn qR at hmin;split_ifs at hmin ⊢ <;> exact hmin
  simp only[hle,↓reduceIte,decide_eq_true_eq] at h2
  rw[h2,xe,xe,zero_add,zero_add,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
def vB (r6List:List Nat) (cutsByRi:Nat→ List (Int×Nat×Nat×Int)):Bool :=
  r6List.all fun ri=>(cutsByRi ri).all fun x =>
    decide (0≤ x.1) &&
    ((List.range 6).all fun i=>qC x.2.1 i≤8) &&
    ((List.range 64).all fun m=>qC x.2.2.1 m≤8)
lemma xv (w i:Nat):0≤ qp w i:=Int.natCast_nonneg _
lemma j5 {r6List:List Nat} {cutsByRi:Nat→ List (Int×Nat×Nat×Int)}
    (h:vB r6List cutsByRi=true) :
    ∀ ri∈ r6List,∀ x∈ cutsByRi ri,
      0≤ x.1∧(∀ i:Fin 6,qC x.2.1 i.val≤8) ∧
      (∀ m:Fin 6→ Bool,qC x.2.2.1 (qf m)≤8):=by
  unfold vB at h
  simp only[List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at h
  intro ri hri x hx
  obtain ⟨⟨hw,hp⟩,hpo⟩:=h ri hri x hx
  refine ⟨hw,fun i=>hp i.val i.isLt,fun m=>?_⟩
  have hmlt:qf m<64:=xu (by decide:0<6) m
  exact hpo (qf m) hmlt
lemma xf (c:Nat):qu c 0=0:=by
  unfold qu;simp
lemma xL (v:Int) (L:List Nat) :
    qr (fun _=>v) L 0=(L.length:Int)*v:=by
  rw[qO,zero_add]
  induction L with
  | nil=>simp
  | cons _ xs ih=>simp only[List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih];ring
def vQ (i:Nat):Nat:=qb i fun i=>(0xfffebfd3ff4ffdfff8/ Nat.pow 2 (3*i))%8
def we (i:Nat):Nat:=qb i fun i=>(0x2/ Nat.pow 2 (1*i))%2
def yT (k a:Nat):Int:=match k with | 0=>(we a:Int)-(0:Int) | _=>0
def xi (g:Nat):Int:=qb (jw 3 (qh.map fun t=>vQ (xb g t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val))) fun fp=>j7 we 0 fp
lemma z59:∀ fk,vQ fk<8:=fun fk=>by unfold vQ;rw[qk];exact Nat.mod_lt _ (by decide)
lemma wZ {g:Nat} (hsym:qd 8 g=true) :
  (∑ k:Fin 1,∑ π:Equiv.Perm (Fin 8),qv (s:=0) (d:=4) rfl (qa 0 0) (fun G S=>yT k.val (vQ (jv G S))) ((qa 8 g).comap π))=xi g:=by
  rw[Fin.sum_univ_one];unfold xi;rw[qk]
  have h0:=vX vQ we 0 z59 hsym
  exact h0
def w8 (w:Nat):Nat:=qb w fun w=>(if w<1 then 0x39e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e794b9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79479e50e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e799b9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e796b9e79e79e79e79e79e797f9e79e79e79e79e79e79e79e79e79e79e77e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e793f9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79379e4be79e79e79e79e79e79e79e79e79e79e79b79e79e79e79e79279e46e790f9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e68e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e67e79979e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e64e798f9e62e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e61e79e79e79e79e79e79e79e79e79e79e79e79679e79e79e79e79e60e797b9e79e79e79e79e79c79e79e79e79e79636e56e79e79e79e5de79739e5be79e79e72e79c39e6fe79e79e395f5e55d39533e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e793b9e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79339e4ae79e79e79e79e79e79e79e79e79e79e79b39e79e79e79e79239e45e790b9e79e79e79e79e79e79e79e6ee79af9e6ae79a79e791f9e44e79079e40 else 0x39e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e53e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79)
def jp (i:Nat):Nat:=qb i fun i=>(w8 (i/1365)/ Nat.pow 2 (6*(i%1365)))%64
def w9 (i:Nat):Int:=qb i fun i=>((0x509a7967be1d15845ce99bf3582892f8c7633f9aa591d53567baa1537d365eb712a6438c3147f5b0531419f8dd64c9d6b051f61600001ade64a254863db3573165d46a627fed6f867cead39c016e3aab1123548e8f14e33734a6ec6f3cf1273750fa75dd8e07cf140d4ebd89a612a3f45f761326fe5a274e31e6487c5a675a21ab676ea2655fe9bd47d8192f51191855cdd80375598286535a1e3af61487371b453f7dbe1851db2658be163c288fb56a5e1593aa99da7bb873288671f47015bea3c259ae71997e18139de564dd3b497d14e766914b66b719556c61c8963f5b8f6699e694711e4c5cbe0cb75521015425d203e894c971116b1798947077a9aa662f5fd059962d48ac8c01a2214598df93349275bac702c8f0714e4f455696446e05dd061727b75911bd35685b5f5e91d257a41dbd562196e94f1ac25c19f3b60994b852a17545bb59995cd5f6553c10fe3fb1d8c7179dd266e9c576685a87812590c6d8dd4787619a1728a51546cd8686675f245a8dbf67751cac7c012a38bb94245d25d6b746db923a74ff67c55de25b8985c6055bcc66c5c94663198e6969a016afdd497155aaa67b5b0b72cd949637585765a1c6f6729bf77079de36411d23653d9a957fda52777931b6d7d8016a7510157f5ef266dde5c83cd1c3702d57f6aedd0a63197696699cc1666d901684197e6d1db976eb5af26a81a366ba98636b419c86585c6269bd7f3657594a6ab5b116901a016fb5ae46671ac2691186d6461a4c67dd92c67a9a436645b136881a5b6ad5a9263d16d66c557f16d8dbbc7549b8d66d1bec6015ad16685ca86979b9a6badb286d49888/ Nat.pow 2 (14*i))%16384:Int)+(-6734:Int)
def z0 (k a:Nat):Int:=if a<57 then w9 (k*57+a) else 0
def z10 (i:Nat):Nat:=qb i fun i=>(0xe789b1d35cf2dafc2e7ecaaba689378a78e585db5b81679a6195dc5154cf24348e34818244c1cb14140a100/ Nat.pow 2 (6*i))%64
def zR (a:Nat):Nat:=if a<57 then z10 a else 57
def wG (w:Nat):Nat:=qb w fun w=>(if w<1 then 0xb92dcb62c8c52c0b52c4b32bcab2eca92b8a42b0a8298a7294aa288a32849d260937c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb7296b281c9721bd711c771dc6715c470dc3709b8705c0701bf6f9bc6f5ba6f1bb6e9b96ddb86d9b76c9b66d5b46d1b36c9b16c5b06bd68271af6b9ad689a96b1ac6adaa6a5a86a1a7675a6695a5691a3685a267da16819f6799c6759b6719766d9a6659966197659966559459c9b651936496554d5e585625815f58d5c5755b5315955d58559555456453d54541525394a569485354352d475154651149505425013d4e4974fd3c4ed384610644514455134491643d10438ff4310a42d094210445d0241d03415013f50d3ed003d8fe3e8f83e4f73f0f43d4f33c0eb254f23bcee3a8e82488022c8e23c8d230902248a2207921884214832087e2447c2047d1fc7b1dc871d47a1c0781d0721cc711d86e1bc6d1a4631786c1a06718860175916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a89f5a56859d3e3c46b5996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521475194551143509415013f4f89a4f53c4ed3a3b4664e5384dd2c4cd364d9354d1334c9324c5274c12f4bd2e4b52b4b1294ad2a4a5284992749526485254912348d22485204811f4791b2591e4751c468e91851b46919461174591545113449114410f4390d4310b4290942107419054110340901400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f1264f03bcee3b4ec194eb3a8e93a0e7370e3398e6394e438ce2388e135ce037cdf378dd36cdc364db368d9360d635cd5358d1354d434cd3348d1340d033cce32c94338cd330ca3205f32cca324c831c5c128551605915c56168531505210c501384f1344c1205b1184b11c49114411443f1103a1083e0f03d0ec400e0390dc330b4270d8320c42c0a8260d4300ac2f0a425318c5310c3308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b268991a89825c96254940d093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f0b85e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c26094240642008c23088210801f07c1e0501d0701c06c1a060190581805c16054130501204c0e048110401003c0e0340d0300b0200302c0a024070140202007018050100100c0200400 else (if w<2 then 0x38ccff81e2f8be2b89cfb80e2388e1f86e1742e1383e0b81e037fdfb3bde37bdf37ade77dddb7ecf37ddf37bdeb79de377ddb75ceb71dd374dcf72dc770dc36fbb2dab96e8ba6e7b9aeab8ee4b8ad4dbb39dab6ddb76cdaf6ada769da2e0d9f66cdf60d8f64d8b61d975ed7f5db7b5cd6b66ce365d9363d8b61d835fd7b5db7f5cd6f5ad6736d5758d6357d5b55d5354d4eddd4b51d4750d3f35d2f4ed3b4dd334bd2b4ad26dcd2347d1f46d1733c8b2ccbf30cbb2dcc72acaf29b6328c9b27c9724c8744d0f42d0740cff3ecf73ccef3abaf39ce337cdb35ccb34c4b01c2f0ec3f0dc3310c270ac22d6c1f05c1b04c0effc46fdccf32cc730cbf2ecb72ccaf2aca6dbca327c9b25c9323c8b02c8720c571cc7f1fc7b1dc731bc6f1ab5f19c6318c5f16c5315bfb14c4f12c4710c3f0ec370cc2f0ac2708b6707c1b05c1303c0b01c02ffbfafdbf2f1be2fbbeefabe6f8bdef7bdad5bd6f4bd2f3bcaf0bc6eebc2efbbaedb4ec1b32cfb42ceb36d1b2acbb26bab1ec5b1ac4b0ebfb4abdb0abeb02bcae6ecbaeeaba6e8b9ee6b96e4b8ee2b86e0b7edeb76dcb6edab66d8b5ed6b56c8b52b8a9ab1ad2b5aceb2adaafac2aea7eacaaaabaa6a8a92b7a8aa7a8ea5a869dab69cb4ed2b46d0b3eceb36ccb2ecab26c8b1ec6b16c4b0ec2b06c0afebeaf6bcaeebaa82b99463f92a4d93a4c92e4f9224991e3891643912429063d9423b9023c8fa3a8da468d2398beb8adeb6ad6b4aceb2ac6b0abeaeab6acaaeaaaa6a8a9ea6a96a4a8ea2a86a0a7e9ea7637a729ba4297a6a9aa6698a5e96a5a95a2e94a4e93a4a91a3e90a368fa3a8da328aa2e89a2a33a2688a1e75a0283a1282a06859fa7f9f66e9ee799ea789de73a1a719da729d2709b27c9ae6f8c66d9aa68a1e86a1684a0e82a06809fe7e9f67c9ee7a9e6789de769d6749ce729c6709be6e9b66c8ca6b9aa699a2679726399a669966498e6298a6195e6097e5f97a5d96e5c9665b96a599625695e5595a309565494e5394a519424f93a4d9324b92a499224791a459124390a419023f8fa3d8f23b8ea398e2378da358d2338ca318c22f8ba1c89e2a8ae298a22c896268921588a208861f87a1a8b6188761986e1784e2384616832148420e83e0d84a0a8ba2d8b22b8aa298a22789a258922388a218821f87a1d8721b86a198621785a158521384a118420f83a0d8320b82a097fa058220881e0681604812037e60280601801ff7f5fe7edfd7f1fb7e9f87e5f77e1f37ddf67d5f57d1f37c9f27c5f0779e97b1ed7adea7b9e77a1e675de4789e3785e0771ef769df76ddd765d5795d3761ce759d2741d173dd4731cd72dc96457f6298d6398c62d8f6218961d7861583611826057d6417b6017c5f97a5d9865d1795bd775cd715c9705d56d5b96c5a566318b42fcc230cc1300c42f4be2f0ad2e8b8 else 0x390d1334e173ddff8fd0382e378fd0783e3b8d))
def z11 (i:Nat):Nat:=qb i fun i=>(wG (i/819)/ Nat.pow 2 (10*(i%819)))%1024
def yl (a b:Nat):Nat:=z11 (a*(2*57- a-1)/2+b)
def wH (w:Nat):Nat:=qb w fun w=>(if w<2 then (if w<1 then 0x43c0da33585fbc4b91521338b0d256e5f743b997fc1a3fa26452c61c2ad4a913a1553d64d7d883a1252551879ac47dbac83a5c580565e79a39ba1b467948a750811ab435a78f4b51407387e01636a0ed4535d793545324636f927a461a3ca546836f4f57d0f598fc0648d6b3c4d48f6836f429b4a9c5a7372c19b330f623409523953090c2483c44e446df42402bc4c24a3b8b30fdf0b5a2b1525616b0d3efdd0a26ec7f662dfd035cabc054d9c6bc32ccf3468ef46b470f3944c753aa6d9087628d5b167cfa93924db57b41b86f59a042163e9a0144fe3379306a6ee69c6e6a483270844402f233d81a4559b968443ad0551c243e4b5d5ee5418ed1564e8703e867dc4c6f0203c6d5dc3bd4d2931a0243467b5c31cf26e046afb215b5be7c40d7737542318340afaa4605421e6655ff248a206a6360b844c79dd631826c453d60de5e2fbbc5305d5342a398743bfe194849a19451f710485391e36e227d3b31f15388d695556029c4d73ddd487ce2d40010744aa985d46cba704a84bc337678b8422dd643df1a9646898c94ceec785690c9a454a20f4f7fffe4dab6ce4a954324c51e903995c4a4d56df13936ea15cbb63250997563a5ddf144c624c4522e63496a29851f3df933c50a64e9b59e34be07942b636434061924c1192146a6ae3343148e3dbf03547b474052aad9047ecd2a27461ec420acaf74c93d34c557ff43abde74339ad43ce240a3c4184e5b01d5f2cf9ccc392144d5bb658e381be1e5150278585af45404f508437a9035576c3141d5bbb42a5f3c42550cd33c65dd4d463613f5c41358099b238b45b24d0fe6748dc42f479002b368e9eb5f41320463fd864e736b667202734647e0043ab2c33004765500b6ef56526c8197a5ef4dcbe8134a95a8537d25b57fae38399b28c3019db240d23af3aa8aa945e7a9548c864009df13d4b8dfdb586b8ee295e28233d71ea45c430e7088ce34a151d5411ae10452ea5244185364552f064a1f90c3dda8094ab3acb40487394f6c29d4f3938443e188440066bf4a4a0284266da240f175e44254953fc9b35491f8143f19eaa401694846436bb48fd837495483f511387f4b59d154d203bc470b4a64a8b13842b5850534ceab460b19947b674c453ab7d45a5a423706086539830b44a067942a9ddc2e3a2824437c8d3f56d3d3bd0958486c54e46e59803e77a345130023518ff593d421ab4d8458d4c84bb4419ea7445f0b824992ce83ed77424ed0aae40ebee64a1330243cd1f64c8bd9c4d30be64450b5342c5ee24876394431fd5a46aa1ac4d4c49647c5dde44eb9c43aac210479f358451c088469de22483bc6349febea392157848b580c498785c4563c7947f9870496331445bbd904bc93fc464e1e04de34ab4a812ae40505c04e823074a99e763d51d803f5297445abeb14d7aaf6 else 0x4c59837495aec8421e26f45d901a4851fdc43e7cef4446368423de2242d5a7f442a2c441f723b494bba4458d4304a4fde24a2f41a4a3f5bf42aea144df7b4245376fe4aa67d1527e629449f1ce492ae92415fdc84b76fc64ae038438bb1c3403ccbe5588e744e8830f35c856a4ec9929584069727166fd5c5444e426b18b3066bf245198f350b854f30273064f18a5440033c249edaaf5ae147c34b168c4c3dad83e1ad6660482bf497300649c4dd9536046358955ff290cd0c48b2d3239259d537dc9393ead9135257fa559b9028400d9f924ebd2c91d8d3a3b022f83b9ea534c986dc5a5edd64386f094be9c433a011fc5461de64ddd6a041576a455f8a1a4f4fc7f4e0e92e45bffa64807124358752040cbb8548862f4458963d3ca4a3c415f08e43653b844f353c2fc7d577bb11e63bb0dae56be6ea38d1b93529ce283f53d7e2dd631f7b87dfa44846114b6a833492e9652cd88f62c3345860793dd50adb96472582050ba1224c803f8603625d6415da042fc05e60327624a3a55e556df9a3174e7b26d4b3e3c99cb83cc2eaa2cf8b9a37a19e2472e57619444fc32f064850a511c5e08fa5477dd60412df8f5616e57530f17a544ab1693a0bd240cd6b65ac1ece2a7db08658a2064b11fe63c90d7b2d5689a5538d0e3e548c25fd60b247b46204d7d3e65b7d4113bb7b4e519664c44b78d440834ab2a637994638bfb0fce5244a306125d3cfc03fd223663c6994278c03459857198c370c44aed01649376363ede5f04b25da84b0719745a53b2466f1a64336f864454cff469277a43af8e64b1698647e43443fa25a648d56384480edc409895a40910b848f8d2045b45dc4563f9f54f47e0458ad4c4d30b4a4ab7e36493016245d184a53111bc3aeeb6d46d1b41407ee294d9321a58309c62c4e9ae70f9f9954eeb2d24fa929604d4392ecf4342bed16b5900c40545ff34308b62354591b94ecb064577eb2864fa9c33c2c1ae597a868391a5305fbaed53aaf36e3f7ee3e49b63455d582ec1e8600b495597431aa4c910b3378410daea4e3c13a5ea5cae35a04cb1c678f491295514029fc967a587a21eae8c5f0c24a6ef3ac847f870cb3bc708423e9864cb6f27501497151f3c48453a4e042a53e64de3eef43a0565432f41c41f952b3cc1d184c0eb1f4bb9c3d3ae6f054cb2a754e397bd4bb035849bd47d406526d4feb4ac4f0878340018cf4611782455220347faa9841d2f1b4425d1d3bfbe774466ce14a6629934b073757f277337c1af14910f5d44f40be60c82dc3428a0e4806f0f556036867a84f939507ec57ce63b46aefc9342730837b638c6b2aa144c457463877a015a0eaf0309fa9a40171604e248f1580dc303d81cb84dc415e3741d7a4322426416efc53a8dde754344fe3f10add48e93144b3c5bf57e60db44f270e6e7ca52) else (if w<3 then 0x67f372a41392d647e0c05319c0b85af212e465d19d42e955f42c1fbd411f90049b260948d3cc13e01b0d5194907420c10a45a8dc34a605d544d47b4517823b444bbd24c8693e3ccf9fa54d4c9a45125d143952253980d4e4f64a4645b855952358a83b5544a4688c744629f7c54f123a49c8a54460ba3a3d61b0e4f7ad4c4613930470406653c1f6640c2ec34c2234a3fe54224d5d733436df483884b8e62e42d04b5411040c75604fc0c383aa40b1523093f4bc1543442c01249c10ce4aef5105b7f3e140a22255243ad441588bc4a94f0d4876355383717f65652ed3f408f2438d6c34a0db1a32356f0584388c4ad8c3f48bba0452c272f49acc515937d9e513f77a5c753654cd523e3dc536f5018c363db3de836cd7da4c49f784a6cba448c2b584fe34f2472661c3d9e61a435c0ab4b8a5f861cb41444bcabf3f3772040095b45273d0640ec74240e22d44fcc9014ebba3b39ce323500e7f63f4bd2c4b203464a2c3db41297cd4bd8ea6485bea84cc0ed153ad0943b707c24cb9a3e43f998f580cfb54ef6a3a4770f8b501442a2b59eca4913ef3448080d546bac038ed71043cc12543e1dcc3f21c703ae3b073b0787d48348f843d526d5398aa0494a99334e68f6428c5714a1b9e53f0fb0c53955e13085a1c4bebff53c45ea74ee7ed34fdf64148a9be63ea7eb24ad146140fcd7a43a9c8a456b9003c81a5f42d7cef3a4f3b83e2d42c49403374db28b84f97a1657cd54549d73373faefc84e1e94837cbeac47941635d12043242fc664603a8b55b359839826cf5a35a135aa503e3769e9843cf89d485d95939a05654746c3433d4104317649b4b037e830ca4b246393a234beda051bcc0551865344c772f36f11c58466d85848471ee4cb6db64b5cd21461d43845c382d446a6034b3a019503ebb33a0ff5648eb9b74a74d964317e743e06ecc4946edd449947c47f6ada441ecfe43bf003494a62b4058a703e8f066439084048135ad4412ada439a76540ce0724ef040d5263ab85f4d4a43752dd76a46f26000000040d2f554c59cba71c274c2460d824b432bc31a46b6312db0e2e3998b283367b5d24a6839f9aca5e9b9fc586a4fb688c0ad45d5ac7a14b4ca4655d7e4125045460b1e7474e26f49cb5d8475ed4342c062c4cff78447074604332c124879037456d727443d99b494412d3fa9e464678d2d475c8f444b9fef47afc4e438e419424d48f42bd95f493ebdc4952e9c43d47a54c2abc4475546b4ed361948d0507461c10e3cc103a53ce8cc45ef05e50d863f2baab6a66ab5324c800ad4455a273913e584df17e8427084d4e0bee844eb1345604bc352d454f393a4084c60c733d33a0837656f830039f1495ff0527ad48445652d667e80e049713b742856d245ba654486038e4115f4b4c160aa3c7622a468a3b94aa2be543bac42 else 0x51f4b7245f35ef42835145a2cd774a751023cd66065f7ab0a33c92f84dc786c255f36c8cbadf245996394c329744efc60d48b4f7943acef7445081c558063b46ca0c13f187fb473bee73e0d94148f55dd4797de946b3eeb35d4c665d6b6fa5250d744171b3956fb6c2218d46e489df9e48511be607b3c43b216944791f3b3b621b2))
def z12 (i:Nat):Nat:=qb i fun i=>(wH (i/292)/ Nat.pow 2 (28*(i%292)))%268435456
def zu (a b:Nat):Nat:=if a<57∧b<57 then z12 (if a≤ b then yl a b else yl b a) else 74082662
def wI:qd 2 0=true:=by decide +kernel
def z13:∀ fk<1728,jp fk≤57:=by decide +kernel
def kS:(∀ a<57,zR a<57)∧(∀ a<57,zR (zR a)=a):=by decide +kernel
def wg:jT jp zR=true:=by decide +kernel
def wr:jI 57 zR zu=true:=by decide +kernel
def wJ:zx 57 6 74082662 z0 zR zu 0 20=true:=by decide +kernel
def ws:zx 57 6 74082662 z0 zR zu 20 40=true:=by decide +kernel
def wt:zx 57 6 74082662 z0 zR zu 40 57=true:=by decide +kernel
lemma wu:∀ a b,zu a b=zu b a:=fun a b=>by
  unfold zu;by_cases ha:a<57 <;> by_cases hb:b<57
  · simp only[ha,hb,and_self,↓reduceIte]
    by_cases h1:a≤ b
    · by_cases h2:b≤ a
      · rw[show a=b by omega]
      · simp[h1,h2]
    · have h2:b≤ a:=by omega
      simp[h1,h2]
  · simp[ha,hb]
  · simp[ha,hb]
  · simp[ha,hb]
lemma wv {g:Nat} (hsym:qd 8 g=true) :
  (∑ k:Fin 6,∑ π:Equiv.Perm (Fin 8),qv (s:=2) (d:=3) rfl (qa 2 0) (fun G S=>z0 k.val (jp (qD G (Fin.castLEEmb (by decide)) S))) ((qa 8 g).comap π))=qr (qP (qc 0 0 1) jp zu 74082662 g) qI 0:=by
  have hov:∀ a<57,∀ b<57,a≤ b→ zn (a,b)≤ zn (qR (zR a) (zR b))→ (zu a b:Int)-(74082662:Int)=(∑ k:Fin 6,z0 k.val a*z0 k.val b)+(∑ k:Fin 6,z0 k.val (zR a)*z0 k.val (zR b)):=by
    intro a ha b hb hab hmin
    by_cases h0:a<20
    · exact zt wJ a (by omega) h0 b hb hab hmin
    by_cases h20:a<40
    · exact zt ws a (by omega) h20 b hb hab hmin
    · exact zt wt a (by omega) ha b hb hab hmin
  exact jW 0 57 6 74082662 wI jp z0 zR zu z13 (fun k _=>by simp[z0]) kS.1 (by simp[zR]) kS.2 (j4 wg) wu (fun a _ b _ h=>by simp[zu,h]) (jY wr) hov hsym
def z14 (w:Nat):Nat:=qb w fun w=>(if w<1 then 0x228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28898a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a25228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a24228a28a28a28a28a28a28a28a28a28a28a18a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28888a28a28a28a28a28a28a28a28a28a28a26628a28a28a28a28a28868a20e28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a24e28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a24a28918a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a23e28a28a28a28a28a27228a28a28a28a28a088c8a28a28a28a28a23a288d8a28a28a28a26e289a8a28a28a289f88b7a229d8a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28878a28a28a28a28a28a28a28a28a28a28a26228a28a28a28a28a28858a20a28a28a28a28a28a28a28a28a28a25e28968a25628a28a28848a2062880 else 0x228a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a2)
def jq (i:Nat):Nat:=qb i fun i=>(z14 (i/1365)/ Nat.pow 2 (6*(i%1365)))%64
def z15 (i:Nat):Int:=qb i fun i=>((0x58c18184b55aea36847654f307902d4538a23adc514f18f9233a4d1336dd9d96079a5057c10497634d8b130e3b555747a310dce07458d8d20001ebc4c590e06d817703580f1e18a11c45a28d15344d40760d06ef34d53e338257f1752cd5b321d7a964c5df14fc41594dc932d33a00985be933a5c0131854e99ce3a48e9849f09895ce4f6e216d4a35ce4d6638fd3b030c8e83611d4754b44e2d3ebd5f636c8c1227f114a4c59cb13e6c6743f7d14a6fb14e4/ Nat.pow 2 (14*i))%16384:Int)+(-4456:Int)
def z8 (k a:Nat):Int:=if a<34 then z15 (k*34+a) else 0
def z16 (i:Nat):Nat:=qb i fun i=>(0x2251c79f76069b4185975614524d934c3ce28b0c6088141247100/ Nat.pow 2 (6*i))%64
def z1 (a:Nat):Nat:=if a<34 then z16 a else 34
def z17 (i:Nat):Nat:=qb i fun i=>(0x4221f3288cd273129acea731099ce2713789cda6b3499cca1b2d97cc25d3195c3a633097cba5b2c95b85d2eb763a9dae7743761928954aa532893c9dcb26854864724914963f2071c7a390b92c92472290c823ee48f47639098cc6e371a8cc6230e28bc5a2d158a44e25118843e1d0d77432170a84c21e4f97dbf1f4fd7bbe1bcf67a3d5e6fe77c020b0783c1a0b048237e07028140600f07fbf9fafc7dbe9f2f87bb81ecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd67b5db2da6c36daad665b4da2d26837198cd6735192bb61b158cc463b0584b75faf57cbc642e172ba602d166dc6db69b2d86bb59aad469b49a2d067b399acc65b296cc96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd4aad57ac15cb155ab142a953aa14cb25128d48aa4f275409f4dac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4d98cd66d371b0de693517cce6533190e06030988d05c2d978ba592d1511a954ba612c9949a51129147a411c9a4522d189243215108741a10ac8123138a05127948984d2112890492394c86442292c7e3e20900783d1b0e06a9a4ca612e964aa51269248a411e8e46a31168a44a210e8642a110657410e902793f201007f3f1f4fa763e1ecf67a3c9dcf0773b1d4e8753a1cce655390dce471138bc6232180cc5a2e118ac522a140d04825130b0401f110843a1e0b0642a1b0c050e06f371b4d86b351a4d06733194c86331184c05f2f174b85b2d164b0571d958aa1c2a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc34361a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e870361a0c8602e160a85018110984c241108040120f070381a0c0502c14090401c1007030180605010140801018080200/ Nat.pow 2 (9*i))%512
def ym (a b:Nat):Nat:=z17 (a*(2*34- a-1)/2+b)
def wK (w:Nat):Nat:=qb w fun w=>(if w<1 then 0x9789afd6507319c3cfb3639ff987475c8d15d619a18c3d447b1d709554acd347dc69cbd09e499f8948469e3cdc541923dbe1b3db646889172d889b421b1c9160554dffe709d56cfaa01b1aa27f0399b4e2819608146c3f89eea5eb3993bda7354204e3d2efa30dae94d30a4e96a8f2d15413ea51f89a50add206fec4b8e4f0caab07bc44354194861c5550beac6a0c1d4c3aea5867f7f0b918bace9ddb9824a919fa8f4f3414a34471a22ea234b6a8c944c2ece07919a8c11e245b5e4689a5e4120576b1df5aab38bbf3c86d043903ed05a1dd7445365230846e8dd6c8240a54ff9058a678874e45648f80aca3e0a7a27c77806dc05ace891151af05e34b789a29e727dcc6f3c9187a68546c27dc89add8d8f49e01934150375c5849c0c9c55042cf9cae72545f733c82451e0bcc2e32778b184153d9a96552f0eca04f25d2fd34e47bc878f91b0f9c54b9ae674e434e4b0757b4fd7eca0ba3b33b63edd7a4a1c784106d7899ed184441b30dc642adad23279a236835043a9f3c9f97ab8db82c8a2f2c9a3e8b1986ee549cf8ee53a1a1b9a422eec8a738338d6f2349ed94a6572785e63f71c8ab3956345661c562906465c04bd39ed590ef3f9d3edcdeaca0c2e8d742eea852fcd2ff4dc2b310d6ce148571a9eb6d47557c26355ac519495529cf2433c05bac9d52b7d527ee229ee62f770b466a5e8f40ce759b243239a234af948dd7e6d4c693096ea4fc6785d6e8864cfd43024f33ce608250a40e686f2f133978d1ed6aef35274f49bd6dd8965538a96d0fe22baf0a61584f19fe5bd06fd5894e6aa9a1c397cea2591c143e5d652c059a92631bd4f2ed81f4f8253ece670686d95503d781a7858f353a1304724efb4af576c99ef5b72b320f67366cc1ce7bdda01166656a5cf47e702e929fcde21775d12fa7d329597518d8a2209cbbf7336debb662dfe1d2dd6612475ffc2ff33d27d724713b6c9da4994ef59d6640863f964fe33921b8258f395d37aaec0c00fae1d02457af53c92c803edbb25525571310bc8f43e73fe82052b92e19d3a78f5f83b2425c7afe12cf27d829c6263d4461fc087a4484fa1ec22476ee648455928371924efd3031e5bf0039914208fcfb212f22c5a5cf55a4c010fa8a833ad3df4ca246742a384ca589b14e1929d4959f2e5d82cf8c5078b31c13171ba28d96c5522d79c6b16f1471a24128d38e63edfd1685dc8ad8ff08398daef6429729aa9668a8af2fcc195e229372291e82f475128b7d6316792a3ca268c91030fc53876d0a7b5f15837be62df5e10eff7492616a3000000006cf1a560700f335769d01ca45ae9cad380abe70156cd988555ff5669cb1bcf15d379a99efb4a573fe8d698ed28fc8fa3fa2173255c4e6775d8d180a5fab2879f504191ea0c635d493b1d89695e72af4586ad5df4c743c79b9335e7 else 0x56a8936c185de0d1087325151a92148ae689fc568d3c276a2a7348659d87264d7bc0e7d06193edad5)
def z18 (i:Nat):Nat:=qb i fun i=>(wK (i/303)/ Nat.pow 2 (27*(i%303)))%134217728
def zy (a b:Nat):Nat:=if a<34∧b<34 then z18 (if a≤ b then ym a b else ym b a) else 34731175
def wL:qd 2 258=true:=by decide +kernel
def z19:∀ fk<1728,jq fk≤34:=by decide +kernel
def kT:(∀ a<34,z1 a<34)∧(∀ a<34,z1 (z1 a)=a):=by decide +kernel
def wh:jT jq z1=true:=by decide +kernel
def ww:jI 34 z1 zy=true:=by decide +kernel
def wM:zx 34 3 34731175 z8 z1 zy 0 20=true:=by decide +kernel
def wx:zx 34 3 34731175 z8 z1 zy 20 34=true:=by decide +kernel
lemma wy:∀ a b,zy a b=zy b a:=fun a b=>by
  unfold zy;by_cases ha:a<34 <;> by_cases hb:b<34
  · simp only[ha,hb,and_self,↓reduceIte]
    by_cases h1:a≤ b
    · by_cases h2:b≤ a
      · rw[show a=b by omega]
      · simp[h1,h2]
    · have h2:b≤ a:=by omega
      simp[h1,h2]
  · simp[ha,hb]
  · simp[ha,hb]
  · simp[ha,hb]
lemma wz {g:Nat} (hsym:qd 8 g=true) :
  (∑ k:Fin 3,∑ π:Equiv.Perm (Fin 8),qv (s:=2) (d:=3) rfl (qa 2 258) (fun G S=>z8 k.val (jq (qD G (Fin.castLEEmb (by decide)) S))) ((qa 8 g).comap π))=qr (qP (qc 258 0 1) jq zy 34731175 g) qI 0:=by
  have hov:∀ a<34,∀ b<34,a≤ b→ zn (a,b)≤ zn (qR (z1 a) (z1 b))→ (zy a b:Int)-(34731175:Int)=(∑ k:Fin 3,z8 k.val a*z8 k.val b)+(∑ k:Fin 3,z8 k.val (z1 a)*z8 k.val (z1 b)):=by
    intro a ha b hb hab hmin
    by_cases h0:a<20
    · exact zt wM a (by omega) h0 b hb hab hmin
    · exact zt wx a (by omega) ha b hb hab hmin
  exact jW 258 34 3 34731175 wL jq z8 z1 zy z19 (fun k _=>by simp[z8]) kT.1 (by simp[z1]) kT.2 (j4 wh) wy (fun a _ b _ h=>by simp[zy,h]) (jY ww) hov hsym
def zg (i:Nat):Nat:=qb i fun i=>(0xe01c0380700e01c0380700e01c03f269c58d32664d00e01f6169400f69a3646d00e01f626c59c939760e9300fc8803f0c00f631e327500fc9003f256c9c85b2f0b00f691e25a100f695e2d8b39c3d4b6f2339b68de1f20/ Nat.pow 2 (11*i))%2048
def z39 (i:Nat):Nat:=qb i fun i=>(0xb1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1a3b1b1b1b1b1b1b1b1b1b1b1b1b1b1a4a2b1b1b1b1b1b1b1b1b1b1b1b1b1a6b1a0b1b1b1b1b1b1b1b1b1b1b1b1a7a5a19fb1b1b1b1b1b1b1b1b1b1b1acb1b1b19ab1b1b191b1b1b1b1b1b1adabb1b19b99b1b19290b1b1b1b1b1afb1a9b19db197b194b18eb18bb1b1b0aeaaa89e9c989695938f8d8c8a898887b1b1b1b1b1b1b1b1b1b1b1b1b1b1b18685b1b1b1b1b1b1b1b1b1b1b1b1b1b1848280b1b1b1b1b1b1b1b1b1b1b1b1b183817f7eb1b1b1b1b1b1b1b1b1b1b1b17d7b75736db1b1b1b1b1b1b1b1b1b1b17c7a74726c6bb1b1b1b1b1b1b1b1b1b17977716f6a6866b1b1b1b1b1b1b1b1b17876706e69676564b1b1b1b1b1b1b1b163615b5943413b3923b1b1b1b1b1b1b162605a5842403a382221b1b1b1b1b1b15f5d57553f3d3735201e1cb1b1b1b1b15e5c56543e3c36341f1d1b1ab1b1b1b153514b4933312b291917110f09b1b1b152504a4832302a281816100e0807b1b14f4d47452f2d272515130d0b060402b14e4c46442e2c262414120c0a05030100/ Nat.pow 2 (8*i))%256
def kU (w:Nat):Nat:=qb w fun w=>(if w<89 then (if w<44 then (if w<22 then (if w<11 then (if w<5 then (if w<2 then (if w<1 then 0x891 else 0x45e) else (if w<3 then 0x618 else (if w<4 then 0x45e else 0x585))) else (if w<8 then (if w<6 then 0x647 else (if w<7 then 0x720 else 0x618)) else (if w<9 then 0x720 else (if w<10 then 0x437 else 0x45e)))) else (if w<16 then (if w<13 then (if w<12 then 0x585 else 0x647) else (if w<14 then 0x720 else (if w<15 then 0x585 else 0x786))) else (if w<19 then (if w<17 then 0x786 else (if w<18 then 0x40c else 0x647)) else (if w<20 then 0x786 else (if w<21 then 0x53d else 0x77b))))) else (if w<33 then (if w<27 then (if w<24 then (if w<23 then 0x720 else 0x40c) else (if w<25 then 0x77b else (if w<26 then 0x522 else 0x618))) else (if w<30 then (if w<28 then 0x720 else (if w<29 then 0x437 else 0x720)) else (if w<31 then 0x40c else (if w<32 then 0x77b else 0x522)))) else (if w<38 then (if w<35 then (if w<34 then 0x437 else 0x522) else (if w<36 then 0x7d3 else (if w<37 then 0x45e else 0x585))) else (if w<41 then (if w<39 then 0x647 else (if w<40 then 0x720 else 0x585)) else (if w<42 then 0x786 else (if w<43 then 0x786 else 0x40c)))))) else (if w<66 then (if w<55 then (if w<49 then (if w<46 then (if w<45 then 0x647 else 0x786) else (if w<47 then 0x53d else (if w<48 then 0x77b else 0x720))) else (if w<52 then (if w<50 then 0x40c else (if w<51 then 0x77b else 0x522)) else (if w<53 then 0x585 else (if w<54 then 0x786 else 0x786)))) else (if w<60 then (if w<57 then (if w<56 then 0x40c else 0x786) else (if w<58 then 0x0 else (if w<59 then 0x78c else 0x5bd))) else (if w<63 then (if w<61 then 0x786 else (if w<62 then 0x78c else 0x0)) else (if w<64 then 0x5bd else (if w<65 then 0x40c else 0x5bd))))) else (if w<77 then (if w<71 then (if w<68 then (if w<67 then 0x5bd else 0x463) else (if w<69 then 0x647 else (if w<70 then 0x786 else 0x53d))) else (if w<74 then (if w<72 then 0x77b else (if w<73 then 0x786 else 0x78c)) else (if w<75 then 0x0 else (if w<76 then 0x5bd else 0x53d)))) else (if w<83 then (if w<80 then (if w<78 then 0x0 else (if w<79 then 0x97e else 0x417)) else (if w<81 then 0x77b else (if w<82 then 0x5bd else 0x417))) else (if w<86 then (if w<84 then 0x9aa else (if w<85 then 0x720 else 0x40c)) else (if w<87 then 0x77b else (if w<88 then 0x522 else 0x40c))))))) else (if w<133 then (if w<111 then (if w<100 then (if w<94 then (if w<91 then (if w<90 then 0x5bd else 0x5bd) else (if w<92 then 0x463 else (if w<93 then 0x77b else 0x5bd))) else (if w<97 then (if w<95 then 0x417 else (if w<96 then 0x9aa else 0x522)) else (if w<98 then 0x463 else (if w<99 then 0x9aa else 0x6f2)))) else (if w<105 then (if w<102 then (if w<101 then 0x618 else 0x720) else (if w<103 then 0x437 else (if w<104 then 0x720 else 0x40c))) else (if w<108 then (if w<106 then 0x77b else (if w<107 then 0x522 else 0x437)) else (if w<109 then 0x522 else (if w<110 then 0x7d3 else 0x720))))) else (if w<122 then (if w<116 then (if w<113 then (if w<112 then 0x40c else 0x77b) else (if w<114 then 0x522 else (if w<115 then 0x40c else 0x5bd))) else (if w<119 then (if w<117 then 0x5bd else (if w<118 then 0x463 else 0x77b)) else (if w<120 then 0x5bd else (if w<121 then 0x417 else 0x9aa)))) else (if w<127 then (if w<124 then (if w<123 then 0x522 else 0x463) else (if w<125 then 0x9aa else (if w<126 then 0x6f2 else 0x437))) else (if w<130 then (if w<128 then 0x522 else (if w<129 then 0x7d3 else 0x522)) else (if w<131 then 0x463 else (if w<132 then 0x9aa else 0x6f2)))))) else (if w<155 then (if w<144 then (if w<138 then (if w<135 then (if w<134 then 0x7d3 else 0x6f2) else (if w<136 then 0x193 else (if w<137 then 0x5e4 else 0x739))) else (if w<141 then (if w<139 then 0x739 else (if w<140 then 0x646 else 0x41b)) else (if w<142 then 0x739 else (if w<143 then 0x646 else 0x41b)))) else (if w<149 then (if w<146 then (if w<145 then 0x646 else 0x6ba) else (if w<147 then 0x6ba else (if w<148 then 0x41b else 0x6ba))) else (if w<152 then (if w<150 then 0x5c5 else (if w<151 then 0x739 else 0x646)) else (if w<153 then 0x41b else (if w<154 then 0x646 else 0x6ba))))) else (if w<166 then (if w<160 then (if w<157 then (if w<156 then 0x6ba else 0x41b) else (if w<158 then 0x6ba else (if w<159 then 0x5c5 else 0x646))) else (if w<163 then (if w<161 then 0x6ba else (if w<162 then 0x6ba else 0x6ba)) else (if w<164 then 0x7c6 else (if w<165 then 0x32f else 0x6ba)))) else (if w<172 then (if w<169 then (if w<167 then 0x32f else (if w<168 then 0x7c6 else 0x41b)) else (if w<170 then 0x6ba else (if w<171 then 0x5c5 else 0x6ba))) else (if w<175 then (if w<173 then 0x32f else (if w<174 then 0x7c6 else 0x5c5)) else (if w<176 then 0x7c6 else (if w<177 then 0x1f1 else 0x5ff))))))))
def z40:List Nat:=[1672,1224,1616,720,1112,664,1665,1217,1553,209,1049,153,1602,706,1546,202,538,90,1091,643,1035,139,531,83]
def z41 (i:Nat):Nat:=qb i fun i=>(0x8d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a0c08d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d19fbe8d1a3468d1a3468d1a3458d1a33c8d1a3358d1a3468d1a3448d19ebb8d1a3348d1a3468d1a3438d1a3398cde3338cc23468d1a3428d19d388cda33262bd72d8d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a32c8d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a32b8d194c68d1a3468d1a3468d1a32a8d194278d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3268d1901f8c523468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3258d18f1d8c4e3128d1a3468d1a3248d18e1a8c4630d131a3468d1a3238d18d998c4230c101e3468d1a3228d18c168c3e30b0c101468d1a3218d18b958c3a30a0a0c080/ Nat.pow 2 (7*i))%128
def kV (w:Nat):Nat:=qb w fun w=>(if w<35 then (if w<17 then (if w<8 then (if w<4 then (if w<2 then (if w<1 then 0x24d1 else 0x22e8) else (if w<3 then 0x7e2 else 0x2561)) else (if w<6 then (if w<5 then 0x12a0 else 0x2fc7) else (if w<7 then 0x1774 else 0x33d9))) else (if w<12 then (if w<10 then (if w<9 then 0x62f else 0x279f) else (if w<11 then 0x216d else 0x1335)) else (if w<14 then (if w<13 then 0x1ca0 else 0x980) else (if w<15 then 0x1680 else (if w<16 then 0x2cac else 0x252a))))) else (if w<26 then (if w<21 then (if w<19 then (if w<18 then 0x2629 else 0x27bf) else (if w<20 then 0xf84 else 0x8c3)) else (if w<23 then (if w<22 then 0x17d3 else 0x3d1e) else (if w<24 then 0x2660 else (if w<25 then 0x3421 else 0x1df1)))) else (if w<30 then (if w<28 then (if w<27 then 0x0 else 0xc09) else (if w<29 then 0xb47 else 0x2fc3)) else (if w<32 then (if w<31 then 0x24bc else 0x36a1) else (if w<33 then 0x250c else (if w<34 then 0x683 else 0x2e35)))))) else (if w<53 then (if w<44 then (if w<39 then (if w<37 then (if w<36 then 0x28f8 else 0x250f) else (if w<38 then 0x1f87 else 0x33de)) else (if w<41 then (if w<40 then 0x1558 else 0x1c6c) else (if w<42 then 0x16d7 else (if w<43 then 0x2ebd else 0x2ac1)))) else (if w<48 then (if w<46 then (if w<45 then 0x34a else 0x1029) else (if w<47 then 0x44c else 0x1593)) else (if w<50 then (if w<49 then 0x139d else 0x2865) else (if w<51 then 0x2947 else (if w<52 then 0x2b27 else 0x2769))))) else (if w<62 then (if w<57 then (if w<55 then (if w<54 then 0x2553 else 0x1e9a) else (if w<56 then 0x279b else 0x188f)) else (if w<59 then (if w<58 then 0x1070 else 0x2247) else (if w<60 then 0xc1b else (if w<61 then 0x279b else 0x349f)))) else (if w<66 then (if w<64 then (if w<63 then 0x39a6 else 0x570) else (if w<65 then 0x2c else 0x256e)) else (if w<68 then (if w<67 then 0x21a6 else 0x27bb) else (if w<69 then 0x2d33 else (if w<70 then 0x26b0 else 0x1f78)))))))
def z42:List Nat:=[1672,664,1217,209,1546,538,1091,83]
def z43 (i:Nat):Nat:=qb i fun i=>(0xbaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeba9baebaebaebaebaebadbaeba8baeba4baebaebaebacbaeba7baeba3baebaebaebabbaeba6baeba2b9fbaebaebaabaeba5baeba181e75cbaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb9bbaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb9abaeb99baebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb98baeb93baeb8ebaebaebaeb97baeb92baeb8d26ebaebaeb96baeb91baeb8c207baebaeb95baeb90baeb8b1840aebaeb94baeb8fbaeb8a143040/ Nat.pow 2 (6*i))%64
def kW (w:Nat):Nat:=qb w fun w=>(if w<23 then (if w<11 then (if w<5 then (if w<2 then (if w<1 then 0x3190 else 0x1fb2) else (if w<3 then 0x1e72 else (if w<4 then 0x248f else 0x23ce))) else (if w<8 then (if w<6 then 0x1b22 else (if w<7 then 0x2122 else 0x1df0)) else (if w<9 then 0x20dc else (if w<10 then 0x286c else 0x1e51)))) else (if w<17 then (if w<14 then (if w<12 then 0x3e16 else (if w<13 then 0x0 else 0x1ab3)) else (if w<15 then 0x1e96 else (if w<16 then 0x25f0 else 0xf))) else (if w<20 then (if w<18 then 0x3e59 else (if w<19 then 0x17ff else 0x23ce)) else (if w<21 then 0x1b22 else (if w<22 then 0x1a36 else 0x187c))))) else (if w<35 then (if w<29 then (if w<26 then (if w<24 then 0x2566 else (if w<25 then 0x2136 else 0x1dcb)) else (if w<27 then 0x20c8 else (if w<28 then 0x286c else 0x136d))) else (if w<32 then (if w<30 then 0x252c else (if w<31 then 0x219c else 0x240f)) else (if w<33 then 0x150e else (if w<34 then 0x262e else 0x84c)))) else (if w<41 then (if w<38 then (if w<36 then 0x37f2 else (if w<37 then 0x2662 else 0x209a)) else (if w<39 then 0x37bc else (if w<40 then 0x758 else 0x287f))) else (if w<44 then (if w<42 then 0x240f else (if w<43 then 0x150e else 0x26c4)) else (if w<45 then 0x281d else (if w<46 then 0x1856 else 0x2088))))))
def z44:List Nat:=[1672,1224,1665,1217,538,90,531,83]
def z45 (i:Nat):Nat:=qb i fun i=>(0xddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb765ddbb76eddbb76eddbb76eddbb764ddbb76eddbb76eddbb76edd9f763ddbb76eddbb76eddbb76edd9b762ddbb76eddbb76eddbb76bddbb75fddbb757ddbb76eddbb76addbb75eddbac56ddbb76eddb7769dd8775ddd6b754dd4776eddb3768dd8375cb766ad3a5427ceddbb76eddbb76eddbb76eddbb76edd3776eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76edd3374bddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76edd2b748dd1b76eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76edd27747dd17744ddbb76eddbb76edd0f73fdccf72f47bb76eddbb76edd0b73edccb72e448776eddbb76edd0773ddcc772d4078e6eddbb76edd0373cdcc372c3e74d9addbb76edcef737dcaf727325c88f13bb76edceb736dcab726305880e101f76edce7735dca77252a4c68b0c1016edce3734dca3724284860a0a0c080/ Nat.pow 2 (7*i))%128
def kX (w:Nat):Nat:=qb w fun w=>(if w<55 then (if w<27 then (if w<13 then (if w<6 then (if w<3 then (if w<1 then 0xf3d791977c else (if w<2 then 0x19d82b59990 else 0x15583dfdfa9)) else (if w<4 then 0x14ea4bb51fb else (if w<5 then 0x14396ced39a else 0x158472d9d64))) else (if w<9 then (if w<7 then 0x19685f592ff else (if w<8 then 0x181a49d5b2e else 0x1690678936c)) else (if w<11 then (if w<10 then 0x10701a49082 else 0x11784e058df) else (if w<12 then 0x156866151d0 else 0x18e35c71894)))) else (if w<20 then (if w<16 then (if w<14 then 0x17eb799538f else (if w<15 then 0x19dc30cc2e1 else 0x13da2d61dd5)) else (if w<18 then (if w<17 then 0x13254779ccd else 0x11c42fe2272) else (if w<19 then 0x14e1735e024 else 0x15596708c4a))) else (if w<23 then (if w<21 then 0x12eb5b01b49 else (if w<22 then 0x134080f49ca else 0x19c211f8605)) else (if w<25 then (if w<24 then 0x13e87169ba1 else 0x131f828ceb8) else (if w<26 then 0x15784f21e71 else 0x17c24a11bdf))))) else (if w<41 then (if w<34 then (if w<30 then (if w<28 then 0x188b6ab4f09 else (if w<29 then 0xf25109541a else 0x16871424c7a)) else (if w<32 then (if w<31 then 0x14ba5589c98 else 0x166c62ccaf1) else (if w<33 then 0x161e4575e08 else 0x12fe5291a43))) else (if w<37 then (if w<35 then 0x159b3a9ac29 else (if w<36 then 0x1ba14ea1621 else 0x15075a548d9)) else (if w<39 then (if w<38 then 0x148f4a19609 else 0x14c8664df4c) else (if w<40 then 0x149a4f514d2 else 0x195746f13e1)))) else (if w<48 then (if w<44 then (if w<42 then 0x13d6536d223 else (if w<43 then 0x15fa6f7256b else 0x19be823d422)) else (if w<46 then (if w<45 then 0x15046c31e3f else 0x142d43396d9) else (if w<47 then 0x14ac6dd4e28 else 0x1588379ca16))) else (if w<51 then (if w<49 then 0xf61603d3a4 else (if w<50 then 0x193e5bd1c56 else 0x1600540434c)) else (if w<53 then (if w<52 then 0x14e04b8c000 else 0x198e5af5188) else (if w<54 then 0x117961655ae else 0x12b04464f79)))))) else (if w<83 then (if w<69 then (if w<62 then (if w<58 then (if w<56 then 0x1ac14779b28 else (if w<57 then 0x118b68757e2 else 0x16b02c75085)) else (if w<60 then (if w<59 then 0x153565d0efc else 0x187e27224c8) else (if w<61 then 0x18aa692607b else 0x191182b157b))) else (if w<65 then (if w<63 then 0x128b71a879a else (if w<64 then 0x149d432c158 else 0x13e2843ced2)) else (if w<67 then (if w<66 then 0x16e330c272c else 0x10bb6a8e2a3) else (if w<68 then 0x165f38bd397 else 0x1363507cd29)))) else (if w<76 then (if w<72 then (if w<70 then 0x176f7aa2407 else (if w<71 then 0x108b16c5924 else 0x19e65fbe181)) else (if w<74 then (if w<73 then 0xe774f88b37 else 0x16d65e0579b) else (if w<75 then 0x15b24970b32 else 0xd982355e08))) else (if w<79 then (if w<77 then 0x14e55334bea else (if w<78 then 0x1bec4bf5b55 else 0x18c13fc9dab)) else (if w<81 then (if w<80 then 0x17743d11626 else 0x190b4cd956e) else (if w<82 then 0x12235995dda else 0x14386008706))))) else (if w<97 then (if w<90 then (if w<86 then (if w<84 then 0x1b494b550f1 else (if w<85 then 0x12d45fb1bd7 else 0x12ae7a787ad)) else (if w<88 then (if w<87 then 0x1088491e73f else 0x144251049a5) else (if w<89 then 0x15293910a10 else 0x143097e5864))) else (if w<93 then (if w<91 then 0x176c4f68a34 else (if w<92 then 0x1737361a617 else 0x180c36dcfbb)) else (if w<95 then (if w<94 then 0x128677b18f0 else 0x13ba4b659cb) else (if w<96 then 0x168e19ec928 else 0x15115f5d79f)))) else (if w<104 then (if w<100 then (if w<98 then 0x103e656a71d else (if w<99 then 0x157243ad6fa else 0x121e46b8e0a)) else (if w<102 then (if w<101 then 0x19193f2d226 else 0x1b9f773ad29) else (if w<103 then 0x155b40c5e0a else 0x15a7538c485))) else (if w<107 then (if w<105 then 0x1782445152a else (if w<106 then 0x125b3a2e6e1 else 0x129a59fa151)) else (if w<109 then (if w<108 then 0x127b7e28700 else 0x13735a30b0f) else (if w<110 then 0x19fe85ecf25 else 0x15815605581)))))))
def z46:List Nat:=[1672,1616,139,83]
def z47 (i:Nat):Nat:=qb i fun i=>(0xe79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e74e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e73e79e79e79e79e79e78e79e72e79e6ce79e79e79e77e79e71e79e6be79e79e79e76e79e70e6ee6ae67e79e79e75e79e6fe6de69a26964e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e63e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e79e62e79e61e79e79e79e79e79e79e79e79e79e79e79e79e79e60e79e5ae54e79e79e79e79e79e79e79e79e79e79e79e79e5fe79e59e53e52e79e79e79e5ee79e58e51e4d279e79e79e5de79e57e50e4c207e79e79e5ce79e56e4fe4b1840b9e79e5be79e55e4ee4a143040/ Nat.pow 2 (6*i))%64
def kY (w:Nat):Nat:=qb w fun w=>(if w<29 then (if w<14 then (if w<7 then (if w<3 then (if w<1 then 0x192336bc else (if w<2 then 0xd6bcaf7 else 0x14db2f2b)) else (if w<5 then (if w<4 then 0x13da1e9e else 0x105228f8) else (if w<6 then 0x19922cd2 else 0x12e29c90))) else (if w<10 then (if w<8 then 0xfcc3aaa else (if w<9 then 0x18cab732 else 0x1b4ebb45)) else (if w<12 then (if w<11 then 0x14019d0f else 0x1505343d) else (if w<13 then 0x1ca83563 else 0x123cab73)))) else (if w<21 then (if w<17 then (if w<15 then 0x13ff2e46 else (if w<16 then 0x10ab2ea1 else 0x1532af3a)) else (if w<19 then (if w<18 then 0x120b1d15 else 0x15a10000) else (if w<20 then 0x153a2ef1 else 0x19842865))) else (if w<25 then (if w<23 then (if w<22 then 0x12a51667 else 0x11cba669) else (if w<24 then 0x162aa8b5 else 0x1872b118)) else (if w<27 then (if w<26 then 0x129e11e1 else 0x122a9f91) else (if w<28 then 0x1a4525c6 else 0x1927a9f7))))) else (if w<43 then (if w<36 then (if w<32 then (if w<30 then 0x12a9a72c else (if w<31 then 0xf271b0b else 0x1a1da9e1)) else (if w<34 then (if w<33 then 0x10682d8c else 0x141636ed) else (if w<35 then 0x1240a2f1 else 0x1ce2ab68))) else (if w<39 then (if w<37 then 0x1116a61c else (if w<38 then 0x196397d5 else 0x1888a885)) else (if w<41 then (if w<40 then 0x13eb9c71 else 0x10d41f27) else (if w<42 then 0x175fb430 else 0x15843198)))) else (if w<50 then (if w<46 then (if w<44 then 0x10d7253f else (if w<45 then 0x11034158 else 0x15dc2882)) else (if w<48 then (if w<47 then 0x187b27c8 else 0x182ca412) else (if w<49 then 0x1e3f23e2 else 0x1504b699))) else (if w<54 then (if w<52 then (if w<51 then 0x16b8426c else 0x1121b880) else (if w<53 then 0x19062250 else 0xf0a312a)) else (if w<56 then (if w<55 then 0x19f4a1de else 0x15b59218) else (if w<57 then 0x771a7c5 else 0x14b32966))))))
def z48:List Nat:=[1672,83]
def z49 (i:Nat):Nat:=qb i fun i=>(0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468cca3468d1a3468d1a3468d1a3468cba3468d1a3468d1a3468d1a3468caa3468d1a3468d1a3468d1a3468c9a3468d1a3468d1a3468d0a3468c8a3468c0a3468d1a3468cfa3468c7a3460bfa3468d1a3468cea3468c6a30e8bda2ea8d1a3468cda3468c58909f3c76e5c37a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468b6a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468b5a3468b4a3468d1a3468d1a3468b3a3468ab47468d1a3468d1a3468b2a3468aa44868d1a3468d1a3468b1a3468a94078e51a3468d1a3468b0a3468a83e74d9aa3468d1a3468afa3468a7325c88f13468d1a3468aea3468a6305880e101e8d1a3468ada3468a52a4c68b0c10151a3468aca3468a4284860a0a0c080/ Nat.pow 2 (7*i))%128
def kZ (w:Nat):Nat:=qb w fun w=>(if w<41 then (if w<20 then (if w<10 then (if w<5 then (if w<2 then (if w<1 then 0x5bd6c5d1ec9303c else 0x4698a3d48e98915) else (if w<3 then 0x570ca01d88190d6 else (if w<4 then 0x60428105113ca86 else 0x5474eadcdbcaf4b))) else (if w<7 then (if w<6 then 0x52867998d1ea346 else 0x5d74bd49912b47d) else (if w<8 then 0x56baa5bd99611c3 else (if w<9 then 0x55e0a5ccef495c3 else 0x4fe8c27de912456)))) else (if w<15 then (if w<12 then (if w<11 then 0x56d0a0b9696aa1e else 0x4c38be197bba9e5) else (if w<13 then 0x518aaff57af206d else (if w<14 then 0x56f4bd49589b73d else 0x52acae8583c3811))) else (if w<17 then (if w<16 then 0x5dbea6b56049ccf else 0x550a7fb177cb141) else (if w<18 then 0x519e9239842ae3e else (if w<19 then 0x57f8aac9a89b205 else 0x518093c19d7ad60))))) else (if w<30 then (if w<25 then (if w<22 then (if w<21 then 0x5582e1e95bfb6ff else 0x5b80b0a8d382d58) else (if w<23 then 0x5242b45d08ea61e else (if w<24 then 0x515a827d480a823 else 0x5842db994fab212))) else (if w<27 then (if w<26 then 0x581e82111fabfe6 else 0x502ebd1c9193bb8) else (if w<28 then 0x5a7aade9476b72b else (if w<29 then 0x560cd0b5da043ac else 0x5336ab08f3ea056)))) else (if w<35 then (if w<32 then (if w<31 then 0x54f655d9d803486 else 0x4caed16995bc0ca) else (if w<33 then 0x4eb4a051433af23 else (if w<34 then 0x4af0c7b949b9f3f else 0x4fb0abe177435fc))) else (if w<38 then (if w<36 then 0x63f89508e878000 else (if w<37 then 0x5900b0f548aa7fe else 0x5a849dcde98c4c2)) else (if w<39 then 0x50229215569a19a else (if w<40 then 0x5246ca4545e29b4 else 0x55228765bf2335a)))))) else (if w<61 then (if w<51 then (if w<46 then (if w<43 then (if w<42 then 0x594e98dd6532691 else 0x56bcaef19bfa649) else (if w<44 then 0x5806a50ddc924be else (if w<45 then 0x566aae796be2a83 else 0x568ebff1272a6ca))) else (if w<48 then (if w<47 then 0x57c0d8718c8b2a5 else 0x573e8b78e18b73c) else (if w<49 then 0x56b0db55623a383 else (if w<50 then 0x554c84208c1294d else 0x57fea0ad0f43b06)))) else (if w<56 then (if w<53 then (if w<52 then 0x56dea9b50309ec0 else 0x577ace255dd1820) else (if w<54 then 0x5504be698f3a979 else (if w<55 then 0x51ac9d05bc4aac6 else 0x51c8c165591180b))) else (if w<58 then (if w<57 then 0x57bc904566dbeee else 0x4dd6a33d48a278c) else (if w<59 then 0x5440b32e0afabba else (if w<60 then 0x544ae5921ab1ff6 else 0x5256a9c5488b5e0))))) else (if w<71 then (if w<66 then (if w<63 then (if w<62 then 0x564e7a256682b64 else 0x580ee159aa0a6d3) else (if w<64 then 0x4e749e099aa9fe1 else (if w<65 then 0x6064ae09a1310f2 else 0x5b28af55401a400))) else (if w<68 then (if w<67 then 0x568ce23d9e2a299 else 0x5aeaba31654a6f0) else (if w<69 then 0x50fa919d5711bb7 else (if w<70 then 0x50fa8d54f17300f else 0x5b5eab591e1aef4)))) else (if w<76 then (if w<73 then (if w<72 then 0x5708bae12b4a728 else 0x5336a2b05594209) else (if w<74 then 0x5eaca178d4da3c8 else (if w<75 then 0x4fa7050501d2e14 else 0x5c7cbcd87b5bc5d))) else (if w<79 then (if w<77 then 0x4c3e3c79df5331e else (if w<78 then 0x570298996982e7b else 0x524284d18249aa4)) else (if w<80 then 0x59528c81e53b277 else (if w<81 then 0x4eeadfb10944a62 else 0x55aeab5d56baad7)))))))
def z50:List Nat:=[1672,1665]
def z51 (i:Nat):Nat:=qb i fun i=>(0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c2870e1c3870e1c3870e1c3870e1c1870e1c3870e1c3870e1c3870e1c0870e1c3870e1c3870e1c3870e1bf870e1c3870e1c3870e1c3870e1be870e1b6870e1c3870e1c3870e1bd870dbb5870e1c3870e1c3870e1bc86e61b386c21c3870e1c3870e1bb74e1a3262bd72d870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1ac870e1c3870e1c3870e1c3870e1ab470e1c3870e1c3870e1c3870e1aa44861c3870e1c3870e1c3870e1a94078e43870e1c3870e1c3870e1a83e74d9a870e1c3870e1c3870e1a7325c88f130e1c3870e1c3870e1a6305880e101e1c3870e1c3870e1a52a4c68b0c10143870e1c3870e1a4284860a0a0c080/ Nat.pow 2 (7*i))%128
def k0 (w:Nat):Nat:=qb w fun w=>(if w<34 then (if w<17 then (if w<8 then (if w<4 then (if w<2 then (if w<1 then 0x638e01b else 0x4fc963e) else (if w<3 then 0x4b2d82a else 0x500567f)) else (if w<6 then (if w<5 then 0x4f05b59 else 0x65b5e06) else (if w<7 then 0x6ad4c75 else 0x4c3594c))) else (if w<12 then (if w<10 then (if w<9 then 0x68bca29 else 0x3384034) else (if w<11 then 0x4fad599 else 0x4c153c0)) else (if w<14 then (if w<13 then 0x62d168c else 0x6a44afb) else (if w<15 then 0x4e0d5ea else (if w<16 then 0x6432c7e else 0x5d25a40))))) else (if w<25 then (if w<21 then (if w<19 then (if w<18 then 0x420588f else 0x64c18ad) else (if w<20 then 0x61e5f72 else 0x5b710c8)) else (if w<23 then (if w<22 then 0x5e81101 else 0x688c91b) else (if w<24 then 0x4275909 else 0x64ad7c7))) else (if w<29 then (if w<27 then (if w<26 then 0x68c26b8 else 0x4aad54f) else (if w<28 then 0x6b490bf else 0x3da9a77)) else (if w<31 then (if w<30 then 0x6bad12b else 0x41cd75c) else (if w<32 then 0x5b7c000 else (if w<33 then 0x60390a0 else 0x36d92fc)))))) else (if w<51 then (if w<42 then (if w<38 then (if w<36 then (if w<35 then 0x65f56eb else 0x6f3c5a4) else (if w<37 then 0x43fce2b else 0x5221542)) else (if w<40 then (if w<39 then 0x5025313 else 0x4c61608) else (if w<41 then 0x5319abd else 0x4bfd509))) else (if w<46 then (if w<44 then (if w<43 then 0x4c41551 else 0x6eaa370) else (if w<45 then 0x4121aaa else 0x6d89b38)) else (if w<48 then (if w<47 then 0x47e8e1d else 0x4764d8f) else (if w<49 then 0x5f5a287 else (if w<50 then 0x58f90ce else 0x4828f82))))) else (if w<59 then (if w<55 then (if w<53 then (if w<52 then 0x5bb1909 else 0x5c8da0d) else (if w<54 then 0x5e25bbd else 0x379de61)) else (if w<57 then (if w<56 then 0x3285131 else 0x5a2576b) else (if w<58 then 0x35f14f2 else 0x1791cdb))) else (if w<63 then (if w<61 then (if w<60 then 0x6094d5f else 0x7a0154d) else (if w<62 then 0x7cd1862 else 0x4dc4ed1)) else (if w<65 then (if w<64 then 0x78a0d90 else 0x5229a2d) else (if w<66 then 0x4f356f1 else (if w<67 then 0x86c5197 else 0x557d55f)))))))
def z52:List Nat:=[1672,1616,1665,1553,1602,1546]
def qG (bi:Nat):Nat:=match bi with | 0=>0 | 1=>33622020 | 2=>50531340 | 3=>16777224 | 4=>50399244 | 5=>50333704 | 6=>117966856 | _=>0
def qy (bi:Nat):Nat:=match bi with | 0=>1 | 1=>1 | 2=>1 | 3=>3 | 4=>2 | 5=>4 | 6=>2 | _=>0
def qA (bi:Nat):Nat→ Nat:=match bi with | 0=>z39 | 1=>z41 | 2=>z43 | 3=>z45 | 4=>z47 | 5=>z49 | 6=>z51 | _=>fun _=>0
def zB (bi:Nat):Nat→ Nat→ Int:=match bi with | 0=>qZ 4096 1535 kU | 1=>qZ 16384 8056 kV | 2=>qZ 16384 8328 kW | 3=>qZ 16384 5505 kX | 4=>qZ 32768 10598 kY | 5=>qZ 32768 10967 kZ | 6=>qZ 16384 5471 k0 | _=>fun _ _=>0
def zv (bi:Nat):List Nat:=match bi with | 0=>z40 | 1=>z42 | 2=>z44 | 3=>z46 | 4=>z48 | 5=>z50 | 6=>z52 | _=>[]
def qL (bi:Nat):Nat→ Nat:=match bi with | 0=>kU | 1=>kV | 2=>kW | 3=>kX | 4=>kY | 5=>kZ | 6=>k0 | _=>fun _=>0
def qB (bi:Nat):Nat:=match bi with | 0=>4096 | 1=>16384 | 2=>16384 | 3=>16384 | 4=>32768 | 5=>32768 | 6=>16384 | _=>1
def za (bi:Nat):Nat:=match bi with | 0=>1535 | 1=>8056 | 2=>8328 | 3=>5505 | 4=>10598 | 5=>10967 | 6=>5471 | _=>0
def z53:(List.range 7).all (fun bi=>qd 4 (qG bi))=true:=by decide +kernel
def z54:(List.range 7).all (fun bi=>z2 4 (qG bi) (zv bi))=true:=by decide +kernel
def z20:vt qG zg=true:=by decide +kernel
def zl:List Nat:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
def zm:FpTree:=(.node 0x222223444465 34 (.node 0x2223234464 30 (.node 0x22224343 29 (.node 0x222242 33 (.node 0x2121 25 (.node 0x0 0 .nil .nil) .nil) (.node 0x21212121 5 .nil .nil)) (.node 0x2121222242 6 (.node 0x44444444 15 (.node 0x23232363 35 .nil .nil) .nil) (.node 0x2222434344 13 .nil .nil))) (.node 0x212121212121 1 (.node 0x4444444444 9 (.node 0x2424242484 36 (.node 0x2344454565 19 .nil .nil) .nil) (.node 0x4646466666 21 .nil .nil)) (.node 0x212144444444 16 (.node 0x212123232363 7 (.node 0x212122224343 26 .nil .nil) .nil) (.node 0x222222224242 4 .nil .nil)))) (.node 0x242444464686 20 (.node 0x232323236565 27 (.node 0x222424244585 31 (.node 0x222323434564 14 (.node 0x222243434444 8 .nil .nil) .nil) (.node 0x224444454566 12 .nil .nil)) (.node 0x234444454565 10 (.node 0x232346466565 18 (.node 0x232345456666 32 .nil .nil) .nil) (.node 0x234646676767 22 .nil .nil))) (.node 0x454546466666 11 (.node 0x444444444444 2 (.node 0x2525252525a5 37 (.node 0x244747476687 23 .nil .nil) .nil) (.node 0x454545456767 28 .nil .nil)) (.node 0x484848488888 24 (.node 0x464668686868 17 .nil .nil) (.node 0x696969696969 3 .nil .nil)))))
def zC (ri:Nat):Nat:=match ri with | 0=>0x0 | 1=>0x102002010804 | 2=>0xc0322211814 | 3=>0x1c2323231c1c | 4=>0x20102012814 | 5=>0x2010804 | 6=>0x10002010824 | 7=>0x10102010834 | 8=>0x60102212814 | 9=>0x60311180c | 10=>0x1060311182c | 11=>0x3060311382c | 12=>0x162102212814 | 13=>0x30002012824 | 14=>0x30102012834 | 15=>0x3030c0c | 16=>0x142102210814 | 17=>0x1c2123230c1c | 18=>0x30302013834 | 19=>0x10003030c2c | 20=>0x10103030c3c | 21=>0x30003032c2c | 22=>0x132003032c2c | 23=>0x30103032c3c | 24=>0x30303033c3c | 25=>0x10000000020 | 26=>0x112002010824 | 27=>0x10701101038 | 28=>0x1c2322211814 | 29=>0x30100002030 | 30=>0x70100202030 | 31=>0xf0120202030 | 32=>0x40103230c1c | 33=>0x30000002020 | 34=>0x132002012824 | 35=>0x70000202020 | 36=>0xf0020202020 | 37=>0x1f2020202020 | _=>0
def jf (ri:Nat):Nat:=match ri with | 0=>0x0 | 1=>0x9249 | 2=>0x12492 | 3=>0x1b6db | 4=>0x9252 | 5=>0x249 | 6=>0x824a | 7=>0x924b | 8=>0x11292 | 9=>0x2492 | 10=>0xa493 | 11=>0x1249b | 12=>0x1a292 | 13=>0x10252 | 14=>0x11253 | 15=>0x492 | 16=>0x1228a | 17=>0x1a6d3 | 18=>0x1225b | 19=>0x8493 | 20=>0x9494 | 21=>0x1049b | 22=>0x1949b | 23=>0x1149c | 24=>0x124a4 | 25=>0x8001 | 26=>0x1124a | 27=>0xb24b | 28=>0x1b492 | 29=>0x1100a | 30=>0x1904a | 31=>0x2124a | 32=>0x94d3 | 33=>0x10009 | 34=>0x19252 | 35=>0x18049 | 36=>0x20249 | 37=>0x29249 | _=>0
def vR (ri:Nat):List Nat:=match ri with | 0=>jd | 1=>[181896,153224,180888,152216,105120,47776,104616,47272,181441,152769,180433,151761,68321,10977,67817,10473,181770,153098,180762,152090,104994,47650,104490,47146,181315,152643,180307,151635,68195,10851,67691,10347,103748,46404,67404,10060,102740,45396,66396,9052,103685,46341,67341,9997,102677,45333,66333,8989] | 2=>[181896,42792,181441,13609,152090,99170,151635,69987,100948,72220,43205,14477] | 3=>[181896,178312,181448,174280,177416,173832,50856,47272,50408,43240,46376,42792,181889,178305,181441,174273,177409,173825,18089,14505,17641,10473,13609,10025,152090,137754,151642,133722,135514,131930,119330,104994,118882,100962,102754,99170,152083,137747,151635,133715,135507,131923,86563,72227,86115,68195,69987,66403,119316,104980,118868,100948,102740,99156,86556,72220,86108,68188,69980,66396,50821,47237,50373,43205,46341,42757,18061,14477,17613,10445,13581,9997] | 4=>[181896,117384,173832,109320,152769,88257,144705,80193] | 5=>[181896,153224,180888,152216,181441,152769,180433,151761,181770,153098,180762,152090,181315,152643,180307,151635] | 6=>[181896,83784,180888,82776] | 7=>[181896,153224,173832,87816,141128,83784,180888,152216,172824,86808,140120,82776] | 8=>[181896,80193] | 9=>[181896,169184,173825,166097,178186,168218,180307,172579,177220,164508] | 10=>[181896,169184] | 11=>[181896,117384,173825,109313] | 12=>[181896,173832] | 13=>[181896,181441] | 14=>[181896,173832] | 15=>[181896,153224,181448,152776,181889,153217,181441,152769,180762,152090,180314,151642,180755,152083,180307,151635] | 16=>[181896,173832,180888,172824,153098,132938,152090,131930,87564,67404,86556,66396,18061,9997,17053,8989] | 17=>[181896,181448,104994,102754,72227,69987,18061,17613] | 18=>[181896,153224,181441,152769] | 19=>[181896,181448] | 20=>[181896,153224,181448,152776] | 21=>[181896,117384,181448,84680,116040,83784,181889,117377,181441,84673,116033,83777] | 22=>[181896,181448,181889,181441] | 23=>[181896,117384,181448,84680,116040,83784] | 24=>[181896,153224,178312,120968,146056,117384,181448,152776,174280,88264,142024,84680,177416,120072,173832,87816,109320,80648,144712,116040,141128,83784,108872,80200,181889,153217,178305,120961,146049,117377,181441,152769,174273,88257,142017,84673,177409,120065,173825,87809,109313,80641,144705,116033,141121,83777,108865,80193] | 25=>[181896,178312,181448,174280,177416,173832,181840,178256,180944,170192,176912,169744,181336,174168,180888,170136,172824,169240,177248,173664,176800,169632,172768,169184,18061,14477,17613,10445,13581,9997,18005,14421,17109,6357,13077,5909,17501,10333,17053,6301,8989,5405,13413,9829,12965,5797,8933,5349] | 26=>[181896,180888,9997,8989] | 27=>[181896,117384,181840,117328,66396,34140,66284,34028] | 28=>[181896,181441,152090,151635] | 29=>[181896,181448,5797,5349] | 30=>[181896,181840] | 31=>[181896,181448,181840,180944,181336,180888] | 32=>[181896,152090] | 33=>[181896,178312,181448,174280,177416,173832,181889,178305,181441,174273,177409,173825] | 34=>[181896,181441] | 35=>[181896,178312,181840,178256,181889,178305,181777,178193,181826,178242,181770,178186] | 36=>[181896,181448,181840,180944,181336,180888,181889,181441,181777,180433,181273,180377,181826,180930,181770,180426,180762,180314,181315,180867,181259,180363,180755,180307] | 37=>[181896,178312,181448,174280,177416,173832,181840,178256,180944,170192,176912,169744,181336,174168,180888,170136,172824,169240,177248,173664,176800,169632,172768,169184,181889,178305,181441,174273,177409,173825,181777,178193,180433,166097,176401,165649,181273,174105,180377,166041,172313,165145,177185,173601,176289,165537,172257,165089,181826,178242,180930,170178,176898,169730,181770,178186,180426,166090,176394,165642,180762,170010,180314,165978,168218,164634,176674,169506,176226,165474,168162,164578,181315,174147,180867,170115,172803,169219,181259,174091,180363,166027,172299,165131,180755,170003,180307,165971,168211,164627,172579,168995,172131,164963,168099,164515,177220,173636,176772,169604,172740,169156,177164,173580,176268,165516,172236,165068,176660,169492,176212,165460,168148,164564,172572,168988,172124,164956,168092,164508] | _=>[]
def vS (ri:Nat):Nat:=match ri with | 0=>0x0 | 1=>0x212121212121 | 2=>0x444444444444 | 3=>0x696969696969 | 4=>0x222222224242 | 5=>0x21212121 | 6=>0x2121222242 | 7=>0x212123232363 | 8=>0x222243434444 | 9=>0x4444444444 | 10=>0x234444454565 | 11=>0x454546466666 | 12=>0x224444454566 | 13=>0x2222434344 | 14=>0x222323434564 | 15=>0x44444444 | 16=>0x212144444444 | 17=>0x464668686868 | 18=>0x232346466565 | 19=>0x2344454565 | 20=>0x242444464686 | 21=>0x4646466666 | 22=>0x234646676767 | 23=>0x244747476687 | 24=>0x484848488888 | 25=>0x2121 | 26=>0x212122224343 | 27=>0x232323236565 | 28=>0x454545456767 | 29=>0x22224343 | 30=>0x2223234464 | 31=>0x222424244585 | 32=>0x232345456666 | 33=>0x222242 | 34=>0x222223444465 | 35=>0x23232363 | 36=>0x2424242484 | 37=>0x2525252525a5 | _=>0
def zz (ri:Nat):Int×Int×Int:=match ri with | 0=>(-893502086400,160830375552000,0) | 1=>(69255618062400,-12466011251232000,6) | 2=>(69034503753600,-12426210675648000,12) | 3=>(1647132009600,-296483761728000,18) | 4=>(-13247961249600,2384633024928000,8) | 5=>(47987135011200,-8637684302016000,4) | 6=>(-174435769939200,31398438589056000,6) | 7=>(-168267988996800,30288238019424000,8) | 8=>(-158204945976000,28476890275680000,10) | 9=>(-127598300121600,22967694021888000,10) | 10=>(-72477846302400,13046012334432000,12) | 11=>(-182827130640000,32908883515200000,14) | 12=>(-472552127308800,85059382915584000,12) | 13=>(-455512435224000,81992238340320000,8) | 14=>(-262622584593600,47272065226848000,10) | 15=>(120875552952000,-21757599531360000,8) | 16=>(7483483761600,-1347027077088000,10) | 17=>(-34516605816000,6212989046880000,16) | 18=>(6178925491200,-1112206588416000,12) | 19=>(218226740054400,-39280813209792000,10) | 20=>(-83421470193600,15015864634848000,12) | 21=>(-14055698764800,2530025777664000,12) | 22=>(-709685675160000,127743421528800000,14) | 23=>(49507154558400,-8911287820512000,14) | 24=>(20217019099200,-3639063437856000,16) | 25=>(16325956416000,-2938672154880000,2) | 26=>(125677561363200,-22621961045376000,8) | 27=>(248514393388800,-44732590809984000,10) | 28=>(54066728654400,-9732011157792000,14) | 29=>(106435448011200,-19158380642016000,6) | 30=>(55636171852800,-10014510933504000,8) | 31=>(-17976157214400,3235708298592000,10) | 32=>(163846833427200,-29492430016896000,12) | 33=>(4829142964800,-869245733664000,4) | 34=>(-76120821638400,13701747894912000,10) | 35=>(-111076587283200,19993785710976000,6) | 36=>(-40389621518400,7270131873312000,8) | 37=>(-8528648620800,1535156751744000,10) | _=>(0,0,0)
def zw (ri:Nat):List (Int×Nat×Nat×Int):=match ri with | 0=>[(243118231125,0x0,0x8888888888888888888888888888888088888888888888808888888088808000,0)] | 2=>[(769382702550,0x880000,0x800000080000000000000008008808088880,256)] | 3=>[(1854265158900,0x88800,0x888800000000000000000000000000008884,0)] | 4=>[(2244193135800,0x0,0x8000800080008000800880008008000080008080808000008008008008000,512)] | 5=>[(2618668650675,0x0,0x8008808088888000800880808888000080088080888800008008008008000,256)] | 6=>[(5205935213325,0x0,0x8000808080808000800080808080000080088080888800008008008008000,384)] | 7=>[(1036203289275,0x888800,0x800000000000800080000000000080008000000008008008880,0)] | 8=>[(1621160870175,0x888800,0x8000000000000008000000008008008888,128),(4880699121375,0x88,0x800000008000000880000008800080000080800000008000008080000,128)] | 10=>[(6892782296400,0x808880,0x8000000000008000800000000000000880000000000080088,128)] | 11=>[(5664057936075,0x880,0x800000008000800080000000800000008000000800000000800008080,256)] | 12=>[(1813215061350,0x88800,0x880000008800000000000008000000000008008800,128),(4571450510550,0x88800,0x800000008800000000080008000000000008008880,128),(4545577794450,0x888800,0x8000000000000008000000008008008888,256),(953030532300,0x888800,0x8000000008808008888,256)] | 13=>[(2030929979925,0x880,0x8000800080008000800080008000800000080000080800000008000008080,128)] | 14=>[(1738812075,0x88,0x8000800080008000800080008000800080008080800080008000800080000,0)] | 16=>[(556891791225,0x800000,0x800000800000080008080808000008008808008080,384)] | 17=>[(3014254706925,0x88080,0x808800000000000800000008000000080080,384)] | 19=>[(99119859300,0x8800,0x8000800080808000000080008080800000000000088800000000000008080,128)] | 20=>[(1157773761375,0x88800,0x800080808000800080008080800000000000000000000000000008080,128),(1090146842400,0x888800,0x80000000000000008000000000000088888,0)] | 21=>[(605840991525,0x808800,0x800080008000000000000000000080008000888880000000000008080,0)] | 22=>[(2955874533150,0x88800,0x800080008000800000000000080000000000000008880,256),(1580390900550,0x888800,0x80000008000800088888,128),(7783520958675,0x800080,0x800000000000000080008000880880008000800080080,384),(6269194822275,0x800088,0x800000000000000080008000808880008000800080008,256),(1264045715625,0x80088,0x800080008000800080000000000000008000800080008,0)] | 23=>[(576556266825,0x808800,0x800080008000000000000000000080008000808080000000000008080,128)] | 24=>[(1388849015400,0x888800,0x80000000000008888,0)] | 25=>[(1700308365525,0x0,0x808080808080808080808080808080088888888888888808888888088808000,128)] | 27=>[(449688600900,0x888880,0x80000000800000000000000000000000800808088,256)] | 29=>[(49681066050,0x80080,0x8000800080000000800080008000800080000000000008888808880880080,128)] | 30=>[(1332500400,0x800000,0x800000000000000000000000008080808080808088888888888808000,128),(1443259448400,0x808008,0x8080808080808080808080088080808,128)] | 32=>[(1229973579450,0x888800,0x8000008080000000800008888,128),(1407423263400,0x888080,0x8000000000000800000008000000088088,256)] | 33=>[(1778012318775,0x0,0x8000800080008000800080008000088888888888888808888888088808000,256),(127170506925,0x88,0x8000800080008000800080008000888880888088800080888000800080000,0)] | 36=>[(365077349175,0x880000,0x88808000800000008888888888888887,0)] | _=>[]
def z21 (i:Nat):Nat:=qb i fun i=>(0xdef7bdef7bdef7bdef7bdef7adef38ddf76ad272def71dee0fdbb6d62d49def68dece6d976418820/ Nat.pow 2 (5*i))%32
def wN (i:Nat):Nat:=qb i fun i=>(0x79e0000f3c0003cf3cf0f3c79e3cf0001e7879e79e1e7800079e3cf1e78f3c79e3cf1e78f3c79e3cf1e78f3c/ Nat.pow 2 (13*i))%8192
def z22 (k a:Nat):Nat:=if a<27 then wN (k*27+a) else 3900
def z55 (k m:Nat):Nat:=qb (z21 m) fun fi=>z22 k fi
def z23 (i:Nat):Nat:=qb i fun i=>(0xffffffffffffffffffffffffffffedcbfffafff9fff8fff7fff6fff5fff43210/ Nat.pow 2 (4*i))%16
def wO (i:Nat):Nat:=qb i fun i=>(0x19fecff58e00019fecff58e33fd638b1c67fac716393a7/ Nat.pow 2 (13*i))%8192
def z24 (k a:Nat):Nat:=if a<15 then wO (k*15+a) else 2954
def z56 (k m:Nat):Nat:=qb (z23 m) fun fi=>z24 k fi
def z25 (i:Nat):Nat:=qb i fun i=>(0xce738ce737ce736ce735ce734ce672ce731ce60fce72ece72dcb32bcab29ce728ce4e6c972418820/ Nat.pow 2 (5*i))%32
def wP (i:Nat):Nat:=qb i fun i=>(0x7f6b245922d71648ad9ac6ad710bb0005922d715b358d42ec0016b885d8002176000335378dbc7cf5/ Nat.pow 2 (13*i))%8192
def z26 (k a:Nat):Nat:=if a<25 then wP (k*25+a) else 4006
def z57 (k m:Nat):Nat:=qb (z25 m) fun fi=>z26 k fi
def z27 (i:Nat):Nat:=qb i fun i=>(0xdef7adef79de377ddb75def74def73dcb71dc36fdef6edef6ddb36bdab69def68dece6d976418820/ Nat.pow 2 (5*i))%32
def wQ (i:Nat):Nat:=qb i fun i=>(0x1e6e3f6de6eca98fdb030cfdb5014fdb030d4052e30fdb5014fdb030d4052e314050ce00005014b8c0ce00003c19015/ Nat.pow 2 (14*i))%16384
def z28 (k a:Nat):Nat:=if a<27 then wQ (k*27+a) else 3359
def z58 (k m:Nat):Nat:=qb (z27 m) fun fi=>z28 k fi
def wR (i:Nat):Nat:=qb i fun i=>(0xad6b5ad6b5ad6b5ad6b5ad6b5ad693ad6b59460fad6aead6adab2abaaaa9ad6a8ad4e6a96a418820/ Nat.pow 2 (5*i))%32
def wA (i:Nat):Nat:=qb i fun i=>(0xbb328f0c8d57664c753e8258bcef4bcb13378e0f44b61de928f094fdc1e896c5d980000fa0b086/ Nat.pow 2 (15*i))%32768
def wS (k a:Nat):Nat:=if a<21 then wA (k*21+a) else 8913
def z29 (k m:Nat):Nat:=qb (wR m) fun fi=>wS k fi
def wT (i:Nat):Nat:=qb i fun i=>(0xb5ad5b5ad4b5ad3b5ad2b5ad1b5ad0b5acfb5aceb5acdb5accb5acb52507b5ac6b5ac5b5ac418820/ Nat.pow 2 (5*i))%32
def wB (i:Nat):Nat:=qb i fun i=>(0x3d2b7a574e4dd7652bca578d3a1e95d393a727961e45fc8bfe6494af1a7434e84f015882b105980/ Nat.pow 2 (15*i))%32768
def wU (k a:Nat):Nat:=if a<22 then wB (k*22+a) else 18327
def z30 (k m:Nat):Nat:=qb (wT m) fun fi=>wU k fi
def ju (ri:Nat):List (Nat×Nat×(Nat→ Nat→ Nat)):=match ri with | 1=>[(1,3900,z55)] | 3=>[(1,2954,z56)] | 4=>[(1,4006,z57)] | 7=>[(1,3359,z58)] | 16=>[(1,8913,z29)] | 21=>[(1,18327,z30)] | _=>[]
def wC:zl.all (fun ri=>qd 6 (zC ri))=true:=by decide +kernel
def xw:([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]:List Nat).all (fun ri=>z2 6 (zC ri) (vR ri))=true:=by decide +kernel
lemma xx:∀ ri∈ zl,∀ c∈ vR ri,qt 6 c=true:=by
  intro ri hri c hc
  by_cases h0:ri=0
  · subst h0;exact vH c hc
  · have hm:ri∈([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]:List Nat):=by
      simp only[zl,List.mem_cons,List.not_mem_nil,or_false] at hri ⊢
      rcases hri with rfl | hrest
      · exact absurd rfl h0
      · exact hrest
    have h1:=List.all_eq_true.1 xw ri hm
    unfold z2 at h1;simp only[qk,Bool.and_eq_true,List.all_eq_true] at h1
    exact (h1.1.2 c hc).1
lemma wi:∀ ri∈ zl,∀ (f:Equiv.Perm (Fin 6)→ ℤ),
    (∑ τ∈(univ:Finset (Equiv.Perm (Fin 6))).filter (qz (qa 6 (zC ri))),f τ) =
      ((vR ri).map fun c=>f (qn (s:=6) c)).sum:=by
  intro ri hri f
  by_cases h0:ri=0
  · subst h0;exact xr f
  · have hm:ri∈([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]:List Nat):=by
      simp only[zl,List.mem_cons,List.not_mem_nil,or_false] at hri ⊢
      rcases hri with rfl | hrest
      · exact absurd rfl h0
      · exact hrest
    exact vq (by decide:6≤8) (List.all_eq_true.1 wC ri hri) (vR ri) (List.all_eq_true.1 xw ri hm) f
def z60:zl.all (fun ri=>vS ri==zG (zC ri) [0,1,2,3,4,5])=true:=by decide +kernel
def wV:(zl.map vS).Nodup:=by decide +kernel
def wW:zl.all (fun ri=>decide ((zz ri).2.2=vi (zC ri))&&decide (0≤180*(zz ri).1+(zz ri).2.1)&&decide (0≤180*(zz ri).1+(zz ri).2.1))=true:=by decide +kernel
def z61:zl.all (fun ri=>(zw ri).all fun x=>decide (x.2.2.2=vh (zC ri) x.2.1))=true:=by decide +kernel
def wX:vB zl zw=true:=by decide +kernel
def wj:zm.bstOk 0 (2^49)=true∧zm.toList.all (fun p=>zl.elem p.2&&p.1==vS p.2)=true∧zl.all (fun ri=>zm.toList.elem (vS ri,ri))=true:=by decide +kernel
def vT:List Nat:=[0,9,15,18,26,28,31,34,35,37]
def wD:vT.all (fun ri=>zl.elem ri&&(ju ri).isEmpty&&(zw ri).all fun x=>vO x.2.1 x.2.2.1)=true:=by decide +kernel
lemma vU {α:Type} (f:α→ Int) (v:Int) (L:List α) (h:∀ c∈ L,f c=v) :
    qr f L 0=(L.length:Int)*v:=by
  rw[qO,zero_add]
  induction L with
  | nil=>simp
  | cons x xs ih =>
    simp only[List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw[h x List.mem_cons_self,ih (fun c hc=>h c (List.mem_cons_of_mem _ hc))];ring
def zF (ri:Nat) (ed:Bool) (m0 m1:Nat):Int :=
  if vT.elem ri&&decide (m0<64)&&decide (m1<64) then ((vR ri).length:Int)*(jz (zz ri).1 (zz ri).2.1 (zz ri).2.2 ed m0 m1+qr (fun x=>x.1*zP 52 x.2.1 x.2.2.1 x.2.2.2 ed m0 m1) (zw ri) 0)
  else if m0==0&&m1==0 then ((vR ri).length:Int)*q8 52 (zz ri) (zw ri) (ju ri) ed 0 0 0
  else qr (q8 52 (zz ri) (zw ri) (ju ri) ed m0 m1) (vR ri) 0
lemma wk (ri:Nat) (ed:Bool) (m0 m1:Nat) :
    zF ri ed m0 m1=qr (q8 52 (zz ri) (zw ri) (ju ri) ed m0 m1) (vR ri) 0:=by
  unfold zF
  by_cases hE:(vT.elem ri&&decide (m0<64)&&decide (m1<64))=true
  · rw[if_pos hE]
    simp only[Bool.and_eq_true,decide_eq_true_eq] at hE
    obtain ⟨⟨hmem,hm0⟩,hm1⟩:=hE
    have hall:=List.all_eq_true.1 wD ri ((z3 ri vT).1 hmem)
    simp only[Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at hall
    obtain ⟨⟨hri,hs⟩,hsym⟩:=hall
    have hri':ri∈ zl:=(z3 ri zl).1 hri
    refine (vU _ _ _ fun c hcm=>?_).symm
    have hcp:=xx ri hri' c hcm
    unfold q8;simp only[qk,hs,qr,add_zero]
    have hL:(zw ri).map (fun x=>x.1*zP 52 x.2.1 x.2.2.1 x.2.2.2 ed (qu c m0) (qu c m1)) =
        (zw ri).map (fun x=>x.1*zP 52 x.2.1 x.2.2.1 x.2.2.2 ed m0 m1) :=
      List.map_congr_left fun x hx=>by rw[x6 (hsym x hx) hcp 52 _ ed m0 m1 hm0 hm1]
    rw[x5 hcp,qO,qO,hL]
  rw[if_neg hE]
  by_cases h0:m0=0∧m1=0
  · obtain ⟨rfl,rfl⟩:=h0
    simp only[beq_self_eq_true,Bool.and_self,↓reduceIte]
    have hconst:q8 52 (zz ri) (zw ri) (ju ri) ed 0 0 =
        fun _=>q8 52 (zz ri) (zw ri) (ju ri) ed 0 0 0:=by
      funext c;unfold q8;simp only[xf]
    rw[hconst,xL]
  · have hc:(m0==0&&m1==0)=false:=by
      rw[Bool.and_eq_false_iff];by_cases hm0:m0=0
      · right;exact beq_false_of_ne (fun hm1=>h0 ⟨hm0,hm1⟩)
      · left;exact beq_false_of_ne hm0
    simp[hc]
def yn (acc m:Int) (o:Option Int) (k:Int→ Option Int):Option Int :=
  match o with | none=>none | some v=>jL (acc+m*v) k
def j8 (g:Nat):Option Int :=
  qb g fun g =>
  jL (532*xi g+15200*vy jp jq zu zy 74082662 34731175 g+384560*vM zg qA zv qL qB qy za g) fun a1 =>
  yn a1 1 (vz zm zC jf zF g) some
def jJ (lo hi:Nat):Bool :=
  (List.range (hi- lo)).all fun d=>qb (lo+d) fun i =>
    match j8 (qQ i) with | some v=>decide (v<0) | none=>false
abbrev T (a b:Nat):Prop:=jJ a b=true
lemma tj {a b c:Nat} (h1:T a b) (h2:T b c):T a c:=by
  unfold T jJ at h1 h2 ⊢
  simp only[List.all_eq_true,List.mem_range,qk] at h1 h2 ⊢
  intro d hd;by_cases hlt:a+d< b
  · exact h1 d (by omega)
  · have h:=h2 (a+d- b) (by omega);rwa[show b+(a+d- b)=a+d by omega] at h
def t0:T 0 8:=by decide +kernel
def t1:T 8 16:=by decide +kernel
def t2:T 16 24:=by decide +kernel
def t3:T 24 32:=by decide +kernel
def t4:T 32 40:=by decide +kernel
def t5:T 40 48:=by decide +kernel
def t6:T 48 56:=by decide +kernel
def t7:T 56 64:=by decide +kernel
def t8:T 64 72:=by decide +kernel
def t9:T 72 80:=by decide +kernel
def yU:T 80 88:=by decide +kernel
def yV:T 88 96:=by decide +kernel
def yW:T 96 104:=by decide +kernel
def yX:T 104 112:=by decide +kernel
def yY:T 112 120:=by decide +kernel
def yZ:T 120 128:=by decide +kernel
def y0:T 128 136:=by decide +kernel
def y1:T 136 144:=by decide +kernel
def y2:T 144 152:=by decide +kernel
def y3:T 152 160:=by decide +kernel
def y4:T 160 168:=by decide +kernel
def y5:T 168 176:=by decide +kernel
def y6:T 176 184:=by decide +kernel
def y7:T 184 192:=by decide +kernel
def y8:T 192 200:=by decide +kernel
def y9:T 200 208:=by decide +kernel
def ka:T 208 216:=by decide +kernel
def kb:T 216 224:=by decide +kernel
def kc:T 224 232:=by decide +kernel
def kd:T 232 240:=by decide +kernel
def ke:T 240 248:=by decide +kernel
def kf:T 248 256:=by decide +kernel
def kg:T 256 264:=by decide +kernel
def kh:T 264 272:=by decide +kernel
def kj:T 272 280:=by decide +kernel
def kk:T 280 288:=by decide +kernel
def kl:T 288 296:=by decide +kernel
def km:T 296 304:=by decide +kernel
def kn:T 304 312:=by decide +kernel
def ko:T 312 320:=by decide +kernel
def kp:T 320 328:=by decide +kernel
def kq:T 328 336:=by decide +kernel
def kr:T 336 344:=by decide +kernel
def ks:T 344 352:=by decide +kernel
def kt:T 352 360:=by decide +kernel
def ku:T 360 368:=by decide +kernel
def kv:T 368 376:=by decide +kernel
def kw:T 376 384:=by decide +kernel
def kx:T 384 392:=by decide +kernel
def ky:T 392 400:=by decide +kernel
def kz:T 400 408:=by decide +kernel
def kA:T 408 410:=by decide +kernel
lemma z62:T 0 410:=(tj (tj (tj (tj (tj t0 (tj t1 t2)) (tj t3 (tj t4 t5))) (tj (tj t6 (tj t7 t8)) (tj (tj t9 yU) (tj yV yW)))) (tj (tj (tj yX (tj yY yZ)) (tj y0 (tj y1 y2))) (tj (tj y3 (tj y4 y5)) (tj (tj y6 y7) (tj y8 y9))))) (tj (tj (tj (tj ka (tj kb kc)) (tj kd (tj ke kf))) (tj (tj kg (tj kh kj)) (tj (tj kk kl) (tj km kn)))) (tj (tj (tj ko (tj kp kq)) (tj kr (tj ks kt))) (tj (tj ku (tj kv kw)) (tj (tj kx ky) (tj kz kA))))))
lemma yJ (i:Fin 410):∃ v:Int,j8 (qQ i.val)=some v∧v<0:=by
  have h:=z62;unfold T jJ at h
  simp only[List.all_eq_true,List.mem_range,qk,Nat.sub_zero,Nat.zero_add] at h
  have h3:=h i.val i.isLt
  cases he:j8 (qQ i.val) with
  | none=>simp[he] at h3
  | some v=>simp only[he,decide_eq_true_eq] at h3;exact ⟨v,rfl,h3⟩
noncomputable def F_total (G:SimpleGraph (Fin 8)):Int :=
  532*(∑ k:Fin 1,qv (s:=0) (d:=4) rfl (qa 0 0) (fun G' S=>yT k.val (vQ (jv G' S))) G) +
  15200*((∑ k:Fin 6,qv (s:=2) (d:=3) rfl (qa 2 0) (fun G' S=>z0 k.val (jp (qD G' (Fin.castLEEmb (by decide)) S))) G) +
            (∑ k:Fin 3,qv (s:=2) (d:=3) rfl (qa 2 258) (fun G' S=>z8 k.val (jq (qD G' (Fin.castLEEmb (by decide)) S))) G)) +
  384560*((List.range 7).map fun bi =>
    ∑ k:Fin (qy bi),qv (s:=4) (d:=2) rfl (qa 4 (qG bi)) (fun G' S=>zB bi k.val (qA bi (qS G' (Fin.castLEEmb (by decide)) S))) G).sum +
  (zl.map fun ri =>
    qT (qa 6 (zC ri)) (zz ri).1 (zz ri).2.1 G +
    ((zw ri).map fun x=>x.1*ze 52 (qa 6 (zC ri)) (fun i=>qp x.2.1 i.val) (fun m=>qp x.2.2.1 (qf m)) G).sum +
    ((ju ri).map fun b=>8500800*∑ k:Fin b.1,qv (s:=6) (d:=1) rfl (qa 6 (zC ri)) (fun G' S=>(b.2.2 k.val (zf G' (Fin.castLEEmb (by decide)) S):Int)-(b.2.1:Int)) G).sum).sum
lemma qH {α β:Type} (L:List α) (T:Finset β) (f:α→ β→ Int) :
    (∑ x∈ T,(L.map fun a=>f a x).sum)=(L.map fun a=>∑ x∈ T,f a x).sum:=by
  induction L with
  | nil=>simp
  | cons a as ih=>simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
lemma zS {α:Type} (L:List α) (f:α→ Int) (h:∀ a∈ L,0≤ f a) :
    0≤(L.map f).sum:=by
  induction L with
  | nil=>simp
  | cons a as ih =>
    simp only[List.map_cons,List.sum_cons]
    exact add_nonneg (h a (List.mem_cons_self ..)) (ih fun b hb=>h b (List.mem_cons_of_mem _ hb))
lemma sum_F_total_nonneg (H:SimpleGraph (Fin 25)) (h184:180≤ vol25 H) (h198:vol25 H≤180) (hbad:∀ c:Fin 25→ Bool,52≤ bad25 H c) :
    0≤ ∑ g:Fin 8↪Fin 25,F_total (H.comap g):=by
  unfold F_total
  simp only[sum_add_distrib,←mul_sum]
  have h_s0:0≤(532:Int)*∑ g:Fin 8↪Fin 25,∑ k:Fin 1,qv (s:=0) (d:=4) rfl (qa 0 0) (fun G' S=>yT k.val (vQ (jv G' S))) (H.comap g):=by
    rw[Finset.sum_comm];exact mul_nonneg (by decide) (sum_nonneg fun k _=>ja rfl H (qa 0 0) _ (fun _ S=>yT k.val (vQ (jv H S))) (fun g S _=>by rw[xP]))
  have h_s2_one:∀ (sig nv:Nat) (fk:Nat→ Nat) (vf:Nat→ Nat→ Int),
      0≤ ∑ g:Fin 8↪Fin 25,∑ k:Fin nv,qv (s:=2) (d:=3) rfl (qa 2 sig) (fun G' S=>vf k.val (fk (qD G' (Fin.castLEEmb (by decide)) S))) (H.comap g):=by
    intro sig nv fk vf;rw[Finset.sum_comm]
    exact sum_nonneg fun k _=>ja rfl H (qa 2 sig) _ (fun r S=>vf k.val (fk (qD H r S))) (fun g S _=>by rw[xQ])
  have h_s4:0≤(384560:Int)*∑ g:Fin 8↪Fin 25,((List.range 7).map fun bi =>
      ∑ k:Fin (qy bi),qv (s:=4) (d:=2) rfl (qa 4 (qG bi)) (fun G' S=>zB bi k.val (qA bi (qS G' (Fin.castLEEmb (by decide)) S))) (H.comap g)).sum:=by
    rw[qH]
    refine mul_nonneg (by decide) (zS (List.range 7) _ fun bi _=>?_)
    rw[Finset.sum_comm]
    exact sum_nonneg fun k _=>ja rfl H (qa 4 (qG bi)) _ (fun r S=>zB bi k.val (qA bi (qS H r S))) (fun g S _=>by rw[xR])
  have h_r6:0≤ ∑ g:Fin 8↪Fin 25,(zl.map fun ri =>
      qT (qa 6 (zC ri)) (zz ri).1 (zz ri).2.1 (H.comap g) +
      ((zw ri).map fun x=>x.1*ze 52 (qa 6 (zC ri)) (fun i=>qp x.2.1 i.val) (fun m=>qp x.2.2.1 (qf m)) (H.comap g)).sum +
      ((ju ri).map fun b=>8500800*∑ k:Fin b.1,qv (s:=6) (d:=1) rfl (qa 6 (zC ri)) (fun G' S=>(b.2.2 k.val (zf G' (Fin.castLEEmb (by decide)) S):Int)-(b.2.1:Int)) (H.comap g)).sum).sum:=by
    rw[qH]
    have hbd:=j5 wX
    refine zS zl _ fun ri hri=>?_
    rw[sum_add_distrib,sum_add_distrib,qH,qH]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · refine xy H (qa 6 (zC ri)) (zz ri).1 (zz ri).2.1 ?_
      have heb_all:=List.all_eq_true.1 wW ri hri
      simp only[Bool.and_eq_true,decide_eq_true_eq] at heb_all
      have hv1:(180:Int)≤(vol25 H:Int):=by exact_mod_cast h184
      have hv2:(vol25 H:Int)≤(180:Int):=by exact_mod_cast h198
      by_cases ha:0≤(zz ri).1 <;> nlinarith [heb_all.1.2,heb_all.2]
    · refine zS (zw ri) _ fun x hx=>?_
      rw[← mul_sum]
      obtain ⟨hw,hp,hpo⟩:=hbd ri hri x hx
      exact mul_nonneg hw (xN 52 H hbad (qa 6 (zC ri)) _ _
        (fun i=>⟨xv _ _,by unfold qp;exact_mod_cast hp i⟩)
        (fun m=>⟨xv _ _,by unfold qp;exact_mod_cast hpo m⟩))
    · refine zS (ju ri) _ fun b _=>?_
      rw[← mul_sum,Finset.sum_comm]
      exact mul_nonneg (by decide) (sum_nonneg fun k _=>ja rfl H (qa 6 (zC ri)) _ (fun r S=>(b.2.2 k.val (zf H r S):Int)-(b.2.1:Int)) (fun g S _=>by rw[xS]))
  have h2a:=h_s2_one 0 6 jp z0
  have h2b:=h_s2_one 258 3 jq z8
  linarith
lemma vC (i:Fin 410) :
    (∑ π:Equiv.Perm (Fin 8),F_total ((qa 8 (qQ i.val)).comap π))<0:=by
  have hsym:qd 8 (qQ i.val)=true:=by
    have h:=kR;simp only[List.all_eq_true,List.mem_range] at h;exact h i.val i.isLt
  obtain ⟨val,hev,hlt⟩:=yJ i
  unfold j8 yn at hev
  simp only[qk,j6,yx] at hev
  cases hr6:vz zm zC jf zF (qQ i.val) with | none=>simp[hr6] at hev | some vr =>
  simp only[hr6,Option.some.injEq] at hev
  have hs4_eq:((List.range 7).map fun bi =>
      ∑ k:Fin (qy bi),∑ π:Equiv.Perm (Fin 8),qv (s:=4) (d:=2) rfl (qa 4 (qG bi))
        (fun G' S=>zB bi k.val (qA bi (qS G' (Fin.castLEEmb (by decide)) S)))
        ((qa 8 (qQ i.val)).comap π)).sum=jh zg qA zv qL qB qy za (qQ i.val):=by
    have hsym4:∀ bi<7,qd 4 (qG bi)=true:=by
      have h:=z53;simp only[List.all_eq_true,List.mem_range] at h;exact h
    have haut4:∀ bi<7,z2 4 (qG bi) (zv bi)=true:=by
      intro bi hbi;have h:=z54;simp only[List.all_eq_true,List.mem_range] at h;exact h bi hbi
    have hvf_col:∀ bi<7,∀ k f,zB bi k f=qZ (qB bi) (za bi) (qL bi) k f:=by
      intro bi hbi k f;interval_cases bi <;> rfl
    exact yy qG zg qy qA zB zv qL qB za hsym4 z20 haut4 hvf_col hsym
  have hs4_swap:(∑ π:Equiv.Perm (Fin 8),((List.range 7).map fun bi =>
      ∑ k:Fin (qy bi),qv (s:=4) (d:=2) rfl (qa 4 (qG bi))
        (fun G' S=>zB bi k.val (qA bi (qS G' (Fin.castLEEmb (by decide)) S)))
        ((qa 8 (qQ i.val)).comap π)).sum)=jh zg qA zv qL qB qy za (qQ i.val):=by
    rw[qH,←hs4_eq];apply congrArg List.sum;refine List.map_congr_left fun bi _=>Finset.sum_comm
  have hr6_eq:(zl.map fun ri =>
      (∑ π:Equiv.Perm (Fin 8),qT (qa 6 (zC ri)) (zz ri).1 (zz ri).2.1 ((qa 8 (qQ i.val)).comap π)) +
      ((zw ri).map fun x=>x.1*∑ π:Equiv.Perm (Fin 8),ze 52 (qa 6 (zC ri)) (fun j=>qp x.2.1 j.val) (fun m=>qp x.2.2.1 (qf m)) ((qa 8 (qQ i.val)).comap π)).sum +
      ((ju ri).map fun b=>8500800*∑ k:Fin b.1,∑ π:Equiv.Perm (Fin 8),qv (s:=6) (d:=1) rfl (qa 6 (zC ri)) (fun G' S=>(b.2.2 k.val (zf G' (Fin.castLEEmb (by decide)) S):Int)-(b.2.1:Int)) ((qa 8 (qQ i.val)).comap π)).sum).sum=vr:=by
    have h1:=wC;have h3:=z60;have h4:=wW;have h5:=z61
    simp only[List.all_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.and_eq_true] at h1 h3 h4 h5
    have hbd:=j5 wX
    have ht:=wj
    have ht_mem:∀ p∈ zm.toList,p.2∈ zl∧p.1=vS p.2:=by
      have hm:=ht.2.1;simp only[List.all_eq_true,Bool.and_eq_true,List.elem_eq_mem,decide_eq_true_eq,beq_iff_eq] at hm;exact hm
    have ht_cov:∀ ri∈ zl,(vS ri,ri)∈ zm.toList:=by
      have hc:=ht.2.2;simp only[List.all_eq_true,List.elem_eq_mem,decide_eq_true_eq] at hc;exact hc
    exact x7 52 zl zm zC jf vR vS zz zw ju zF ht.1 ht_mem ht_cov h1 xx wi h3 wV (fun ri hri=>(h4 ri hri).1.1) h5 (fun ri hri x hx=>(hbd ri hri x hx).2) (fun ri _ ed m0 m1 _ _=>wk ri ed m0 m1) hsym hr6
  have hr6_swap:(∑ π:Equiv.Perm (Fin 8),(zl.map fun ri =>
      qT (qa 6 (zC ri)) (zz ri).1 (zz ri).2.1 ((qa 8 (qQ i.val)).comap π) +
      ((zw ri).map fun x=>x.1*ze 52 (qa 6 (zC ri)) (fun j=>qp x.2.1 j.val) (fun m=>qp x.2.2.1 (qf m)) ((qa 8 (qQ i.val)).comap π)).sum +
      ((ju ri).map fun b=>8500800*∑ k:Fin b.1,qv (s:=6) (d:=1) rfl (qa 6 (zC ri)) (fun G' S=>(b.2.2 k.val (zf G' (Fin.castLEEmb (by decide)) S):Int)-(b.2.1:Int)) ((qa 8 (qQ i.val)).comap π)).sum).sum)=vr:=by
    rw[qH,←hr6_eq];apply congrArg List.sum;refine List.map_congr_left fun ri _=>?_
    rw[sum_add_distrib,sum_add_distrib,qH,qH]
    apply congrArg₂ (·+·)
    · apply congrArg₂ (·+·) rfl
      apply congrArg List.sum;refine List.map_congr_left fun x _=>by rw[← mul_sum]
    · apply congrArg List.sum;refine List.map_congr_left fun b _=>by rw[← mul_sum,Finset.sum_comm]
  unfold F_total
  rw[sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_add_distrib]
  rw[hs4_swap,hr6_swap]
  have hs0:(∑ π:Equiv.Perm (Fin 8),∑ k:Fin 1,qv (s:=0) (d:=4) rfl (qa 0 0) (fun G' S=>yT k.val (vQ (jv G' S))) ((qa 8 (qQ i.val)).comap π))=xi (qQ i.val):=by
    rw[Finset.sum_comm];exact wZ hsym
  have hs20:(∑ π:Equiv.Perm (Fin 8),∑ k:Fin 6,qv (s:=2) (d:=3) rfl (qa 2 0) (fun G' S=>z0 k.val (jp (qD G' (Fin.castLEEmb (by decide)) S))) ((qa 8 (qQ i.val)).comap π))=qr (qP false jp zu 74082662 (qQ i.val)) qI 0:=by
    rw[Finset.sum_comm];exact wv hsym
  have hs21:(∑ π:Equiv.Perm (Fin 8),∑ k:Fin 3,qv (s:=2) (d:=3) rfl (qa 2 258) (fun G' S=>z8 k.val (jq (qD G' (Fin.castLEEmb (by decide)) S))) ((qa 8 (qQ i.val)).comap π))=qr (qP true jq zy 34731175 (qQ i.val)) qI 0:=by
    rw[Finset.sum_comm];exact wz hsym
  rw[hs0,hs20,hs21,xm]
  linarith
lemma symm_F_total_neg (G:SimpleGraph (Fin 8)) (hG:G.CliqueFree 3) :
    (∑ π:Equiv.Perm (Fin 8),F_total (G.comap π))<0:=by
  obtain ⟨i,ρ,rfl⟩:=yI G hG
  have hreidx:(∑ π:Equiv.Perm (Fin 8),F_total (((qa 8 (qQ i.val)).comap ρ).comap π)) =
      ∑ π:Equiv.Perm (Fin 8),F_total ((qa 8 (qQ i.val)).comap π):=by
    refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π=>rfl
  rw[hreidx];exact vC i
lemma vol25_eq (G:SimpleGraph (Fin 25)) [Fintype G.edgeSet]:vol25 G=2*G.edgeFinset.card:=by
  have h:vol25 G=∑ u,G.degree u:=by
    unfold vol25
    refine sum_congr rfl fun u _=>?_
    rw[← G.card_neighborFinset_eq_degree,Finset.sum_boole,Nat.cast_id]
    congr 1;ext v;simp[SimpleGraph.mem_neighborFinset]
  rw[h,G.sum_degrees_eq_twice_card_edges]
  congr!
lemma bad25_eq (G:SimpleGraph (Fin 25)) [Fintype G.edgeSet] (S:Finset (Fin 25))
    [DecidablePred fun e:Sym2 (Fin 25)=>∀ x∈ e,∀ y∈ e,(x∈ S↔y∈ S)] :
    bad25 G (fun v=>decide (v∈ S)) =
      2*(G.edgeFinset.filter (fun e=>∀ x∈ e,∀ y∈ e,(x∈ S↔y∈ S))).card:=by
  let K:SimpleGraph (Fin 25) :=
    { Adj:=fun u v=>G.Adj u v∧(u∈ S↔v∈ S)
      symm:=⟨fun _ _ h=>⟨(G.adj_comm _ _).1 h.1,h.2.symm⟩⟩
      loopless:=⟨fun _ h=>G.loopless.irrefl _ h.1⟩ }
  have hK:K.edgeFinset=G.edgeFinset.filter (fun e=>∀ x∈ e,∀ y∈ e,(x∈ S↔y∈ S)):=by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only[mem_edgeFinset,mem_edgeSet,Finset.mem_filter,Sym2.mem_iff,K]
      constructor
      · rintro ⟨h1,h2⟩
        refine ⟨h1,?_⟩
        rintro a (rfl | rfl) b (rfl | rfl) <;> tauto
      · rintro ⟨h1,h2⟩
        exact ⟨h1,h2 x (Or.inl rfl) y (Or.inr rfl)⟩
  rw[← hK,←K.sum_degrees_eq_twice_card_edges]
  unfold bad25
  refine sum_congr rfl fun u _=>?_
  rw[← K.card_neighborFinset_eq_degree,Finset.sum_boole,Nat.cast_id]
  congr 1;ext v;simp[K,SimpleGraph.mem_neighborFinset]
end N25W90Proof

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1.H1 := by
  intro G _ hG _ _ hlo _ _ _
  by_contra hno
  push Not at hno
  have hv := N25W90Proof.vol25_eq G
  have hbad : ∀ c : Fin 25 → Bool, 52 ≤ N25W90Proof.bad25 G c := fun c => by
    have h1 := hno (Finset.univ.filter fun v => c v = true)
    have h2 := N25W90Proof.bad25_eq G (Finset.univ.filter fun v => c v = true)
    have h3 : (fun v => decide (v ∈ Finset.univ.filter fun v => c v = true)) = c := by
      funext v; simp
    rw [h3] at h2
    omega
  have hnn : 0 ≤ ∑ g : Fin 8 ↪ Fin 25, N25W90Proof.F_total (G.comap g) := N25W90Proof.sum_F_total_nonneg G (by omega) (by omega) hbad
  have hsym := N25W90Proof.sum_emb_symm G N25W90Proof.F_total
  have hneg_each : ∀ g ∈ (Finset.univ : Finset (Fin 8 ↪ Fin 25)),
      (∑ π : Equiv.Perm (Fin 8), N25W90Proof.F_total ((G.comap g).comap π)) < 0 := fun g _ =>
    N25W90Proof.symm_F_total_neg (G.comap g) (N25W90Proof.comap_cliqueFree g hG)
  have hne : (Finset.univ : Finset (Fin 8 ↪ Fin 25)).Nonempty :=
    ⟨Fin.castLEEmb (by decide : 8 ≤ 25), Finset.mem_univ _⟩
  have hlt : (∑ g : Fin 8 ↪ Fin 25, ∑ π : Equiv.Perm (Fin 8), N25W90Proof.F_total ((G.comap g).comap π)) < 0 := by
    have h := Finset.sum_lt_sum_of_nonempty hne (f := fun g : Fin 8 ↪ Fin 25 => ∑ π : Equiv.Perm (Fin 8), N25W90Proof.F_total ((G.comap g).comap π)) (g := fun _ => (0 : Int)) hneg_each
    simpa using h
  omega
