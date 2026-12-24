import OMAReductions.R_oeis_a261177_R1_H1_R1

/-!
Reduce the hard Delacorte upper bounds to canonical configurations. Subtract
the uniform gcd-one complete graph. Every non-isolated vertex of a maximizing
layout admits an integer supporting vector strictly separating it from all
isolated vertices; those neutral cells form exactly the lattice points in
their convex hull. Replacing neutral labels does not change the score.

The totient expansion gives an independent linear assignment relaxation.
The checked integer duals both limit the score to less than 0.28% above the
attained records and force a neutral central cell in every potentially
improving optimum. For odd sides use antipodal pairs; for even sides four
axial pairs cross the central square. Reflect and sort to fix label 1 and
eliminate permutation redundancy of the other neutral labels and any further
labels with identical gcd profiles against every third label. The
remaining odd and even upper bounds are independent, not claimed proved.
-/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem price9 :
    let rad (s : (Fin 9 × Fin 9)) : ℤ := (2*((s.1.val:ℤ))-9+1)^2+(2*((s.2.val:ℤ))-9+1)^2
    let wt (v : Fin 81) : ℤ := ∑ d ∈ Finset.range (81/2+1), (Nat.totient d:ℤ)*(81/d:ℕ)*(if d ∣ v.val+1 then 1 else 0)
    ∃ (tag : Fin 81 → Bool) (W U : Fin 81 → ℤ) (P : (Fin 9 × Fin 9) → ℤ) (freeU : Fin 81 → ℤ) (freeP : (Fin 9 × Fin 9) → ℤ),
      let r (s : (Fin 9 × Fin 9)) : (Fin 9 × Fin 9) := (s.1.rev,s.2.rev)
      (∀ v, wt v = W v) ∧
      (∀ v j, tag v = true → v ≠ j → Nat.gcd (v.val+1) (j.val+1)=1) ∧
      (∀ v s, tag v ≠ true → W v*rad s ≤ U v+min (P s) (P (r s))) ∧
      (∀ v s, r s ≠ s → W v*rad s ≤ U v+max (P s) (P (r s))) ∧
      (∑ v,U v)+(∑ s,P s)=1193688 ∧
      (∀ v s, W v*rad s ≤ freeU v+freeP s) ∧
      (∑ v,freeU v)+(∑ s,freeP s)=1198744 := by
  let fu : Array ℤ := #[0,640,864,1504,1064,2992,1104,2992,2512,3656,1184,6672,1248,3656,4920,5048,1064,7680,1248,8480,4792,3864,1104,11680,3152,4280,5176,7840,904,14080,984,7232,5312,3656,6264,15480,1248,4280,5992,14880,0,12080,0,6400,8800,2440,0,15736,1104,7520,2912,6944,0,12080,3552,11040,3232,2080,0,25976,0,2224,8640,7232,3656,12880,0,6128,2992,14880,0,23672,0,2672,9280,6944,3656,14480,0,19832,5176]
  let fp : Array ℤ := #[31496,21220,14640,11348,10376,11348,14640,21220,31496,21220,12424,7628,5048,4292,5048,7628,12424,21220,14640,7628,3648,1836,1296,1836,3648,7628,14640,11348,5048,1836,648,324,648,1836,5048,11348,10376,4292,1296,324,0,324,1296,4292,10376,11348,5048,1836,648,324,648,1836,5048,11348,14640,7628,3648,1836,1296,1836,3648,7628,14640,21220,12424,7628,5048,4292,5048,7628,12424,21220,31496,21220,14640,11348,10376,11348,14640,21220,31496]
  let ws : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
  let us : Array ℤ := #[-2024,0,56,536,128,2024,160,2024,1544,2688,240,5704,280,2688,3952,4080,128,6712,280,7512,3824,2896,160,10712,2184,3312,4208,6872,64,13112,96,6264,4344,2688,5296,14512,280,3312,5024,13912,-2024,11112,-2024,5432,7832,1472,-2024,14768,160,6552,1944,5976,-2024,11112,2584,10072,2264,1112,-2024,25008,-2024,1256,7672,6264,2688,11912,-2024,5160,2024,13912,-2024,22704,-2024,1704,8312,5976,2688,13512,-2024,18864,4208]
  let ps : Array ℤ := #[32464,22188,15608,12316,11344,12316,15608,22188,32464,22188,13392,8596,6016,5260,6016,8596,13392,22188,15608,8596,4616,3644,3320,3644,4616,8596,15608,12316,6016,3644,2672,2348,2672,3644,6016,12316,11344,5260,3320,2348,0,484,2192,5260,11344,12316,6016,2780,1032,484,1032,2780,6016,12316,15608,8596,4616,2780,2192,2780,4616,8596,15608,22188,13392,8596,6016,5260,6016,8596,13392,22188,32464,22188,15608,12316,11344,12316,15608,22188,32464]
  let ts : Array Bool := #[true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false]
  refine ⟨(fun v => ts.getD v.val false),(fun v => ws.getD v.val 0),
    (fun v => us.getD v.val 0),(fun s => ps.getD (s.1.val*9+s.2.val) 0),
    (fun v => fu.getD v.val 0),(fun s => fp.getD (s.1.val*9+s.2.val) 0),?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem price10 :
    let rad (s : (Fin 10 × Fin 10)) : ℤ := (2*((s.1.val:ℤ))-10+1)^2+(2*((s.2.val:ℤ))-10+1)^2
    let wt (v : Fin 100) : ℤ := ∑ d ∈ Finset.range (100/2+1), (Nat.totient d:ℤ)*(100/d:ℕ)*(if d ∣ v.val+1 then 1 else 0)
    ∃ (tag : Fin 100 → Bool) (W U : Fin 100 → ℤ) (P : (Fin 10 × Fin 10) → ℤ) (freeU : Fin 100 → ℤ) (freeP : (Fin 10 × Fin 10) → ℤ),
    ∃ (crit : (Fin 10 × Fin 10) → Bool) (r m : (Fin 10 × Fin 10) → (Fin 10 × Fin 10)),
      (∀ v, wt v = W v) ∧
      (∀ v j, tag v = true → v ≠ j → Nat.gcd (v.val+1) (j.val+1)=1) ∧
      (∀ s, r (r s)=s) ∧
      (∀ s, crit s=true → rad (m s)≤2 ∧
        2*(s.1.val:ℤ)+((r s).1.val:ℤ)=3*((m s).1.val:ℤ) ∧
        2*(s.2.val:ℤ)+((r s).2.val:ℤ)=3*((m s).2.val:ℤ)) ∧
      (∀ v s, (tag v ≠ true ∨ crit s ≠ true) → W v*rad s ≤ U v+min (P s) (P (r s))) ∧
      (∀ v s, r s ≠ s → W v*rad s ≤ U v+max (P s) (P (r s))) ∧
      (∑ v,U v)+(∑ s,P s)=2370660 ∧
      (∀ v s, W v*rad s ≤ freeU v+freeP s) ∧
      (∑ v,freeU v)+(∑ s,freeP s)=2379156 := by
  let fu : Array ℤ := #[200,700,988,1840,1240,3696,1344,3696,2928,4860,1500,9508,1344,5240,6572,6720,1240,10768,1500,12208,6884,5536,1448,17236,4296,4860,5980,12388,1344,20416,1500,10768,8360,4396,8032,21716,1096,5240,6884,20416,1240,21196,1344,13156,17024,5684,1568,26916,4744,15116,3596,8688,200,15964,4860,17236,4096,2996,200,37300,200,3296,12568,10768,4512,20204,200,8032,3996,20936,200,32116,200,2588,13548,9180,5092,17872,200,26656,5980,2860,200,37624,4296,2996,3796,18084,200,40864,4744,9688,4096,3396,4860,33412,200,12208,14332,25616]
  let fp : Array ℤ := #[53744,36784,26224,20192,17552,17552,20192,26224,36784,53744,36784,23104,15184,10800,8704,8704,10800,15184,23104,36784,26224,15184,8704,4960,3440,3440,4960,8704,15184,26224,20192,10800,4960,2000,800,800,2000,4960,10800,20192,17552,8704,3440,800,0,0,800,3440,8704,17552,17552,8704,3440,800,0,0,800,3440,8704,17552,20192,10800,4960,2000,800,800,2000,4960,10800,20192,26224,15184,8704,4960,3440,3440,4960,8704,15184,26224,36784,23104,15184,10800,8704,8704,10800,15184,23104,36784,53744,36784,26224,20192,17552,17552,20192,26224,36784,53744]
  let ws : Array ℤ := #[100,150,166,200,180,248,184,248,232,270,190,330,184,276,294,296,180,344,190,360,298,280,188,410,260,270,286,362,184,440,190,344,316,262,312,450,172,276,298,440,180,446,184,370,408,282,192,490,268,390,246,320,100,398,270,410,256,234,100,562,100,240,364,344,264,438,100,312,254,444,100,530,100,222,374,326,274,416,100,488,286,230,100,564,260,234,250,418,100,584,268,332,256,242,270,538,100,360,382,480]
  let us : Array ℤ := #[-1784,300,332,896,360,2752,400,2752,1984,3916,556,8564,400,4296,5628,5776,360,9824,556,11264,5940,4592,504,16292,3352,3916,5036,11444,400,19472,556,9824,7416,3452,7088,20772,344,4296,5940,19472,360,20252,400,12212,16080,4740,624,25972,3800,14172,2652,7744,-1784,15020,3916,16292,3152,2052,-1784,36356,-1784,2352,11624,9824,3568,19260,-1784,7088,3052,19992,-1784,31172,-1784,1644,12604,8236,4148,16928,-1784,25712,5036,1916,-1784,36680,3352,2052,2852,17140,-1784,39920,3800,8744,3152,2452,3916,32468,-1784,11264,13388,24672]
  let ps : Array ℤ := #[54688,37728,27168,21136,18496,18496,21136,27168,37728,54688,37728,24048,16128,11744,9648,9648,11744,16128,24048,37728,27168,16128,9648,5904,4384,4384,5904,9648,16128,27168,21136,11744,5904,3584,2784,2784,3584,5904,11744,21136,18496,9648,4384,2784,0,0,1440,4384,9648,18496,18496,9648,4384,2784,0,0,1440,4384,9648,18496,21136,11744,5904,3584,1440,1440,3584,5904,11744,21136,27168,16128,9648,5904,4384,4384,5904,9648,16128,27168,37728,24048,16128,11744,9648,9648,11744,16128,24048,37728,54688,37728,27168,21136,18496,18496,21136,27168,37728,54688]
  let ts : Array Bool := #[true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false]
  let cs : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
  let rs : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,64,65,36,37,38,39,40,41,42,46,44,45,43,47,48,49,50,51,52,56,54,55,53,57,58,59,60,61,62,63,34,35,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99]
  let ms : Array ℕ := #[44,44,44,44,44,45,45,45,45,45,44,44,44,44,44,45,45,45,45,45,44,44,44,44,44,45,45,45,45,45,44,44,44,44,44,45,45,45,45,45,44,44,44,44,44,45,45,45,45,45,54,54,54,54,54,55,55,55,55,55,54,54,54,54,54,55,55,55,55,55,54,54,54,54,54,55,55,55,55,55,54,54,54,54,54,55,55,55,55,55,54,54,54,54,54,55,55,55,55,55]
  let cell (v : ℕ) : (Fin 10 × Fin 10) := (Fin.ofNat 10 (v/10),Fin.ofNat 10 v)
  let idx (s : (Fin 10 × Fin 10)) := s.1.val*10+s.2.val
  refine ⟨(fun v => ts.getD v.val false),(fun v => ws.getD v.val 0),
    (fun v => us.getD v.val 0),(fun s => ps.getD (s.1.val*10+s.2.val) 0),
    (fun v => fu.getD v.val 0),(fun s => fp.getD (s.1.val*10+s.2.val) 0),
    (fun s => cs.getD (idx s) false),(fun s => cell (rs.getD (idx s) 0)),(fun s => cell (ms.getD (idx s) 0)),?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem price11 :
    let rad (s : (Fin 11 × Fin 11)) : ℤ := (2*((s.1.val:ℤ))-11+1)^2+(2*((s.2.val:ℤ))-11+1)^2
    let wt (v : Fin 121) : ℤ := ∑ d ∈ Finset.range (121/2+1), (Nat.totient d:ℤ)*(121/d:ℕ)*(if d ∣ v.val+1 then 1 else 0)
    ∃ (tag : Fin 121 → Bool) (W U : Fin 121 → ℤ) (P : (Fin 11 × Fin 11) → ℤ) (freeU : Fin 121 → ℤ) (freeP : (Fin 11 × Fin 11) → ℤ),
      let r (s : (Fin 11 × Fin 11)) : (Fin 11 × Fin 11) := (s.1.rev,s.2.rev)
      (∀ v, wt v = W v) ∧
      (∀ v j, tag v = true → v ≠ j → Nat.gcd (v.val+1) (j.val+1)=1) ∧
      (∀ v s, tag v ≠ true → W v*rad s ≤ U v+min (P s) (P (r s))) ∧
      (∀ v s, r s ≠ s → W v*rad s ≤ U v+max (P s) (P (r s))) ∧
      (∑ v,U v)+(∑ s,P s)=4403800 ∧
      (∀ v s, W v*rad s ≤ freeU v+freeP s) ∧
      (∑ v,freeU v)+(∑ s,freeP s)=4416336 := by
  let fu : Array ℤ := #[0,1200,1600,2776,1920,5512,2112,5512,4368,7096,2376,13776,2304,7504,9816,9496,2456,15208,2304,17080,9976,8216,2376,24872,5304,7928,9016,17704,2456,30040,1800,14176,10776,8216,12776,31400,2304,8376,11776,30040,1600,29224,1680,17912,23248,7784,1840,37576,5896,18376,11376,18376,2176,27640,14376,30856,11776,8856,2616,61456,0,3976,17912,14176,7096,27384,0,13776,6152,30856,0,47744,0,4888,17912,13976,7640,28408,0,38888,9016,3576,0,53856,7368,3736,6280,24872,0,57856,7504,13176,4992,4056,7096,45448,0,15208,18840,31672,0,27896,0,25336,38560,4680,0,49056,0,33640,6024,39872,0,29224,7232,14584,20000,5304,7784,91056,2376]
  let fp : Array ℤ := #[82744,59020,43536,33244,27952,26324,27952,33244,43536,59020,82744,59020,39304,26324,19064,15004,13752,15004,19064,26324,39304,59020,43536,26324,16336,10140,6864,5940,6864,10140,16336,26324,43536,33244,19064,10140,5024,2420,1936,2420,5024,10140,19064,33244,27952,15004,6864,2420,968,484,968,2420,6864,15004,27952,26324,13752,5940,1936,484,0,484,1936,5940,13752,26324,27952,15004,6864,2420,968,484,968,2420,6864,15004,27952,33244,19064,10140,5024,2420,1936,2420,5024,10140,19064,33244,43536,26324,16336,10140,6864,5940,6864,10140,16336,26324,43536,59020,39304,26324,19064,15004,13752,15004,19064,26324,39304,59020,82744,59020,43536,33244,27952,26324,27952,33244,43536,59020,82744]
  let ws : Array ℤ := #[121,181,201,241,217,301,223,301,279,325,231,401,229,331,361,357,233,415,229,433,363,341,231,501,297,337,351,439,233,541,211,405,371,341,391,551,229,343,381,541,201,535,205,441,487,335,213,589,307,445,377,445,225,523,407,547,381,349,237,721,121,271,441,405,325,521,121,401,311,547,121,651,121,289,441,403,333,529,121,597,351,261,121,683,329,265,313,501,121,703,331,395,291,273,325,637,121,415,449,553,121,525,121,505,595,285,121,659,121,565,309,603,121,535,327,409,459,297,335,869,231]
  let us : Array ℤ := #[-3400,0,80,960,256,3696,376,3696,2552,5280,560,11960,496,5688,8000,7680,640,13392,496,15264,8160,6400,560,23056,3488,6112,7200,15888,640,28224,160,12360,8960,6400,10960,29584,496,6560,9960,28224,80,27408,112,16096,21432,5968,192,35760,4080,16560,9560,16560,416,25824,12560,29040,9960,7040,800,59640,-3400,2160,16096,12360,5280,25568,-3400,11960,4336,29040,-3400,45928,-3400,3072,16096,12160,5824,26592,-3400,37072,7200,1760,-3400,52040,5552,1920,4464,23056,-3400,56040,5688,11360,3176,2240,5280,43632,-3400,13392,17024,29856,-3400,26080,-3400,23520,36744,2864,-3400,47240,-3400,31824,4208,38056,-3400,27408,5416,12768,18184,3488,5968,89240,560]
  let ps : Array ℤ := #[84560,60836,45352,35060,29768,28140,29768,35060,45352,60836,84560,60836,41120,28140,20880,16820,15568,16820,20880,28140,41120,60836,45352,28140,18152,11956,8680,7756,8680,11956,18152,28140,45352,35060,20880,11956,7272,5820,5336,5820,7272,11956,20880,35060,29768,16820,8680,5820,4368,3884,4368,5820,8680,16820,29768,28140,15568,7756,5336,3884,0,724,3216,7756,15568,28140,29768,16820,8680,4084,1528,724,1528,4084,8680,16820,29768,35060,20880,11956,6832,4084,3216,4084,6832,11956,20880,35060,45352,28140,18152,11956,8680,7756,8680,11956,18152,28140,45352,60836,41120,28140,20880,16820,15568,16820,20880,28140,41120,60836,84560,60836,45352,35060,29768,28140,29768,35060,45352,60836,84560]
  let ts : Array Bool := #[true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,false]
  refine ⟨(fun v => ts.getD v.val false),(fun v => ws.getD v.val 0),
    (fun v => us.getD v.val 0),(fun s => ps.getD (s.1.val*11+s.2.val) 0),
    (fun v => fu.getD v.val 0),(fun s => fp.getD (s.1.val*11+s.2.val) 0),?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem price12 :
    let rad (s : (Fin 12 × Fin 12)) : ℤ := (2*((s.1.val:ℤ))-12+1)^2+(2*((s.2.val:ℤ))-12+1)^2
    let wt (v : Fin 144) : ℤ := ∑ d ∈ Finset.range (144/2+1), (Nat.totient d:ℤ)*(144/d:ℕ)*(if d ∣ v.val+1 then 1 else 0)
    ∃ (tag : Fin 144 → Bool) (W U : Fin 144 → ℤ) (P : (Fin 12 × Fin 12) → ℤ) (freeU : Fin 144 → ℤ) (freeP : (Fin 12 × Fin 12) → ℤ),
    ∃ (crit : (Fin 12 × Fin 12) → Bool) (r m : (Fin 12 × Fin 12) → (Fin 12 × Fin 12)),
      (∀ v, wt v = W v) ∧
      (∀ v j, tag v = true → v ≠ j → Nat.gcd (v.val+1) (j.val+1)=1) ∧
      (∀ s, r (r s)=s) ∧
      (∀ s, crit s=true → rad (m s)≤2 ∧
        2*(s.1.val:ℤ)+((r s).1.val:ℤ)=3*((m s).1.val:ℤ) ∧
        2*(s.2.val:ℤ)+((r s).2.val:ℤ)=3*((m s).2.val:ℤ)) ∧
      (∀ v s, (tag v ≠ true ∨ crit s ≠ true) → W v*rad s ≤ U v+min (P s) (P (r s))) ∧
      (∀ v s, r s ≠ s → W v*rad s ≤ U v+max (P s) (P (r s))) ∧
      (∑ v,U v)+(∑ s,P s)=7745236 ∧
      (∀ v s, W v*rad s ≤ freeU v+freeP s) ∧
      (∑ v,freeU v)+(∑ s,freeP s)=7761140 := by
  let fu : Array ℤ := #[288,1584,2208,3840,2624,7648,2832,7648,6240,9424,3172,18992,3240,10408,12928,13712,3104,21920,3036,22960,13712,11308,3240,34400,7352,11488,13124,25040,2624,38912,2832,20944,15620,11488,18016,45312,2520,10408,14984,38912,2832,41280,3036,26340,33360,12028,3540,53472,6888,24520,13712,25040,2416,38620,17316,41280,14348,9424,2728,77712,2832,10408,34400,29200,19480,44972,3240,27120,16680,51432,3640,77712,288,5640,24520,17528,10244,37744,288,50752,13124,6240,288,75288,9424,6540,7120,35700,288,79328,10408,19724,7648,7236,9276,66400,288,18992,27380,41928,288,36576,288,34400,52112,5440,288,69228,288,42252,6888,53472,288,35992,9752,16256,26600,6040,10080,117968,3172,6240,7648,17528,7352,83120,288,29200,8092,45312,288,79732,9916,6888,47012,36576,288,40956,288,90864,8980,7352,11308,106352]
  let fp : Array ℤ := #[125968,91968,68928,53360,43600,39568,39568,43600,53360,68928,91968,125968,91968,63696,43600,32080,25232,22064,22064,25232,32080,43600,63696,91968,68928,43600,28624,18992,13296,10560,10560,13296,18992,28624,43600,68928,53360,32080,18992,10560,6144,4032,4032,6144,10560,18992,32080,53360,43600,25232,13296,6144,2304,1152,1152,2304,6144,13296,25232,43600,39568,22064,10560,4032,1152,0,0,1152,4032,10560,22064,39568,39568,22064,10560,4032,1152,0,0,1152,4032,10560,22064,39568,43600,25232,13296,6144,2304,1152,1152,2304,6144,13296,25232,43600,53360,32080,18992,10560,6144,4032,4032,6144,10560,18992,32080,53360,68928,43600,28624,18992,13296,10560,10560,13296,18992,28624,43600,68928,91968,63696,43600,32080,25232,22064,22064,25232,32080,43600,63696,91968,125968,91968,68928,53360,43600,39568,39568,43600,53360,68928,91968,125968]
  let ws : Array ℤ := #[144,216,240,288,256,360,264,360,336,384,274,480,276,396,424,432,272,504,270,512,432,406,276,600,356,408,426,528,256,632,264,496,450,408,472,672,252,396,444,632,264,648,270,538,592,414,282,720,348,524,432,528,248,630,466,648,438,384,260,840,264,396,600,560,484,670,276,544,460,708,284,840,144,324,524,468,394,624,144,704,426,336,144,828,384,342,352,610,144,848,396,486,360,354,382,784,144,480,546,652,144,616,144,600,712,320,144,798,144,654,348,720,144,612,388,456,540,332,392,1008,274,336,360,468,356,864,144,560,366,672,144,850,390,348,682,616,144,646,144,896,378,356,406,960]
  let us : Array ℤ := #[-2496,432,480,1632,544,5440,624,5440,4032,7216,964,16784,1032,8200,10720,11504,896,19712,828,20752,11504,9100,1032,32192,5144,9280,10916,22832,544,36704,624,18736,13412,9280,15808,43104,504,8200,12776,36704,624,39072,828,24132,31152,9820,1332,51264,4680,22312,11504,22832,496,36412,15108,39072,12140,7216,584,75504,624,8200,32192,26992,17272,42764,1032,24912,14472,49224,1432,75504,-2496,3432,22312,15320,8036,35536,-2496,48544,10916,4032,-2496,73080,7216,4332,4912,33492,-2496,77120,8200,17516,5440,5028,7068,64192,-2496,16784,25172,39720,-2496,34368,-2496,32192,49904,3232,-2496,67020,-2496,40044,4680,51264,-2496,33784,7544,14048,24392,3832,7872,115760,964,4032,5440,15320,5144,80912,-2496,26992,5884,43104,-2496,77524,7708,4680,44804,34368,-2496,38748,-2496,88656,6772,5144,9100,104144]
  let ps : Array ℤ := #[128176,94176,71136,55568,45808,41776,41776,45808,55568,71136,94176,128176,94176,65904,45808,34288,27440,24272,24272,27440,34288,45808,65904,94176,71136,45808,30832,21200,15504,12768,12768,15504,21200,30832,45808,71136,55568,34288,21200,12768,8352,6240,6240,8352,12768,21200,34288,55568,45808,27440,15504,8352,5088,3936,3936,5088,8352,15504,27440,45808,41776,24272,12768,6240,3936,0,0,2016,6240,12768,24272,41776,41776,24272,12768,6240,3936,0,0,2016,6240,12768,24272,41776,45808,27440,15504,8352,5088,2016,2016,5088,8352,15504,27440,45808,55568,34288,21200,12768,8352,6240,6240,8352,12768,21200,34288,55568,71136,45808,30832,21200,15504,12768,12768,15504,21200,30832,45808,71136,94176,65904,45808,34288,27440,24272,24272,27440,34288,45808,65904,94176,128176,94176,71136,55568,45808,41776,41776,45808,55568,71136,94176,128176]
  let ts : Array Bool := #[true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false]
  let cs : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
  let rs : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,89,90,55,56,57,58,59,60,61,62,63,67,65,66,64,68,69,70,71,72,73,74,75,79,77,78,76,80,81,82,83,84,85,86,87,88,53,54,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143]
  let ms : Array ℕ := #[65,65,65,65,65,65,66,66,66,66,66,66,65,65,65,65,65,65,66,66,66,66,66,66,65,65,65,65,65,65,66,66,66,66,66,66,65,65,65,65,65,65,66,66,66,66,66,66,65,65,65,65,65,65,66,66,66,66,66,66,65,65,65,65,65,65,66,66,66,66,66,66,77,77,77,77,77,77,78,78,78,78,78,78,77,77,77,77,77,77,78,78,78,78,78,78,77,77,77,77,77,77,78,78,78,78,78,78,77,77,77,77,77,77,78,78,78,78,78,78,77,77,77,77,77,77,78,78,78,78,78,78,77,77,77,77,77,77,78,78,78,78,78,78]
  let cell (v : ℕ) : (Fin 12 × Fin 12) := (Fin.ofNat 12 (v/12),Fin.ofNat 12 v)
  let idx (s : (Fin 12 × Fin 12)) := s.1.val*12+s.2.val
  refine ⟨(fun v => ts.getD v.val false),(fun v => ws.getD v.val 0),
    (fun v => us.getD v.val 0),(fun s => ps.getD (s.1.val*12+s.2.val) 0),
    (fun v => fu.getD v.val 0),(fun s => fp.getD (s.1.val*12+s.2.val) 0),
    (fun s => cs.getD (idx s) false),(fun s => cell (rs.getD (idx s) 0)),(fun s => cell (ms.getD (idx s) 0)),?_⟩
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem price13 :
    let rad (s : (Fin 13 × Fin 13)) : ℤ := (2*((s.1.val:ℤ))-13+1)^2+(2*((s.2.val:ℤ))-13+1)^2
    let wt (v : Fin 169) : ℤ := ∑ d ∈ Finset.range (169/2+1), (Nat.totient d:ℤ)*(169/d:ℕ)*(if d ∣ v.val+1 then 1 else 0)
    ∃ (tag : Fin 169 → Bool) (W U : Fin 169 → ℤ) (P : (Fin 13 × Fin 13) → ℤ) (freeU : Fin 169 → ℤ) (freeP : (Fin 13 × Fin 13) → ℤ),
      let r (s : (Fin 13 × Fin 13)) : (Fin 13 × Fin 13) := (s.1.rev,s.2.rev)
      (∀ v, wt v = W v) ∧
      (∀ v j, tag v = true → v ≠ j → Nat.gcd (v.val+1) (j.val+1)=1) ∧
      (∀ v s, tag v ≠ true → W v*rad s ≤ U v+min (P s) (P (r s))) ∧
      (∀ v s, r s ≠ s → W v*rad s ≤ U v+max (P s) (P (r s))) ∧
      (∑ v,U v)+(∑ s,P s)=12861896 ∧
      (∀ v s, W v*rad s ≤ freeU v+freeP s) ∧
      (∑ v,freeU v)+(∑ s,freeP s)=12887232 := by
  let fu : Array ℤ := #[0,1680,2240,4296,2784,9360,3192,9360,7192,11680,3432,24416,3672,13680,17056,17056,3192,27408,3192,29328,19376,14096,3592,45312,9360,14928,16592,33392,3048,52528,3432,27136,20536,12880,21792,57208,3192,13680,20768,52528,3880,59008,2592,32208,42112,14096,2976,68448,10800,33984,19376,35168,3672,52528,25776,59008,16592,11680,2320,100856,2400,13080,45312,36352,23328,59008,2784,31056,19608,64448,3048,95488,3192,13680,45312,33392,27408,61248,3672,80928,30480,16176,4088,116024,11280,6552,9360,45312,0,100368,13680,23872,10160,7320,11280,85088,0,29040,35464,58288,0,49248,0,48592,70112,8544,0,90080,0,60448,9680,75104,0,46624,12280,20768,35760,5960,12480,157496,3432,6168,10960,22560,9360,109152,0,36352,8408,57568,0,100856,12480,6936,60448,44032,0,49904,0,112568,9224,7456,14304,129272,10960,7728,36672,23328,0,106712,0,46624,33984,64448,11880,106712,0,8544,10640,97928,13480,73440,0,26592,77184,9088,0,177080,3672]
  let fp : Array ℤ := #[183784,138508,103984,81572,66848,59108,56640,59108,66848,81572,103984,138508,183784,138508,97352,69652,51880,41060,35096,33220,35096,41060,51880,69652,97352,138508,103984,69652,47456,33220,24320,19268,17704,19268,24320,33220,47456,69652,103984,81572,51880,33220,20952,13228,9328,8076,9328,13228,20952,33220,51880,81572,66848,41060,24320,13228,6848,3380,2704,3380,6848,13228,24320,41060,66848,59108,35096,19268,9328,3380,1352,676,1352,3380,9328,19268,35096,59108,56640,33220,17704,8076,2704,676,0,676,2704,8076,17704,33220,56640,59108,35096,19268,9328,3380,1352,676,1352,3380,9328,19268,35096,59108,66848,41060,24320,13228,6848,3380,2704,3380,6848,13228,24320,41060,66848,81572,51880,33220,20952,13228,9328,8076,9328,13228,20952,33220,51880,81572,103984,69652,47456,33220,24320,19268,17704,19268,24320,33220,47456,69652,103984,138508,97352,69652,51880,41060,35096,33220,35096,41060,51880,69652,97352,138508,183784,138508,103984,81572,66848,59108,56640,59108,66848,81572,103984,138508,183784]
  let ws : Array ℤ := #[169,253,281,337,301,421,313,421,389,449,319,561,325,469,501,501,313,583,313,597,521,473,323,701,421,481,497,625,309,745,319,581,531,461,541,771,313,469,533,745,329,781,295,617,681,473,307,829,439,629,521,637,325,745,571,781,497,449,285,981,289,463,701,645,553,781,301,609,523,809,309,959,313,469,701,625,583,793,325,889,605,493,333,1041,445,379,421,701,169,979,469,557,431,391,445,909,169,595,639,777,169,725,169,721,837,409,169,933,169,789,425,861,169,709,455,533,641,369,457,1185,319,373,441,547,421,1015,169,645,407,773,169,981,457,385,789,693,169,729,169,1029,419,393,475,1087,441,397,647,553,169,1005,169,709,629,809,451,1005,169,409,437,969,467,853,169,577,871,417,169,1253,325]
  let us : Array ℤ := #[-5216,0,112,1648,304,6712,544,6712,4544,9032,784,21768,1024,11032,14408,14408,544,24760,544,26680,16728,11448,944,42664,6712,12280,13944,30744,464,49880,784,24488,17888,10232,19144,54560,544,11032,18120,49880,1232,56360,208,29560,39464,11448,424,65800,8152,31336,16728,32520,1024,49880,23128,56360,13944,9032,128,98208,160,10432,42664,33704,20680,56360,304,28408,16960,61800,464,92840,544,11032,42664,30744,24760,58600,1024,78280,27832,13528,1440,113376,8632,3904,6712,42664,-5216,97720,11032,21224,7512,4672,8632,82440,-5216,26392,32816,55640,-5216,46600,-5216,45944,67464,5896,-5216,87432,-5216,57800,7032,72456,-5216,43976,9632,18120,33112,3312,9832,154848,784,3520,8312,19912,6712,106504,-5216,33704,5760,54920,-5216,98208,9832,4288,57800,41384,-5216,47256,-5216,109920,6576,4808,11656,126624,8312,5080,34024,20680,-5216,104064,-5216,43976,31336,61800,9232,104064,-5216,5896,7992,95280,10832,70792,-5216,23944,74536,6440,-5216,174432,1024]
  let ps : Array ℤ := #[186432,141156,106632,84220,69496,61756,59288,61756,69496,84220,106632,141156,186432,141156,100000,72300,54528,43708,37744,35868,37744,43708,54528,72300,100000,141156,106632,72300,50104,35868,26968,21916,20352,21916,26968,35868,50104,72300,106632,84220,54528,35868,23600,15876,11976,11300,11976,15876,23600,35868,54528,84220,69496,43708,26968,15876,10624,8596,7920,8596,10624,15876,26968,43708,69496,61756,37744,21916,11976,8596,6568,5892,6568,8596,11976,21916,37744,61756,59288,35868,20352,11300,7920,5892,0,1012,4512,10724,20352,35868,59288,61756,37744,21916,11976,5716,2152,1012,2152,5716,11976,21916,37744,61756,69496,43708,26968,15876,9472,5716,4512,5716,9472,15876,26968,43708,69496,84220,54528,35868,23600,15876,11976,10724,11976,15876,23600,35868,54528,84220,106632,72300,50104,35868,26968,21916,20352,21916,26968,35868,50104,72300,106632,141156,100000,72300,54528,43708,37744,35868,37744,43708,54528,72300,100000,141156,186432,141156,106632,84220,69496,61756,59288,61756,69496,84220,106632,141156,186432]
  let ts : Array Bool := #[true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false]
  let idx (s : Fin 13 × Fin 13) := s.1.val*13+s.2.val
  let tag (v : Fin 169) := ts.getD v.val false
  let W (v : Fin 169) := ws.getD v.val 0
  let U (v : Fin 169) := us.getD v.val 0
  let P (s : Fin 13 × Fin 13) := ps.getD (idx s) 0
  let freeU (v : Fin 169) := fu.getD v.val 0
  let freeP (s : Fin 13 × Fin 13) := fp.getD (idx s) 0
  let rad (s : Fin 13 × Fin 13) : ℤ := (2*(s.1.val:ℤ)-13+1)^2+(2*(s.2.val:ℤ)-13+1)^2
  let r (s : Fin 13 × Fin 13) : Fin 13 × Fin 13 := (s.1.rev,s.2.rev)
  let cs : Array (Fin 27) := #[26,25,24,22,20,19,18,19,20,22,24,25,26,25,23,21,17,15,14,13,14,15,17,21,23,25,24,21,16,13,12,10,9,10,12,13,16,21,24,22,17,13,11,8,7,6,7,8,11,13,17,22,20,15,12,8,5,4,3,4,5,8,12,15,20,19,14,10,7,4,2,1,2,4,7,10,14,19,18,13,9,6,3,1,0,1,3,6,9,13,18,19,14,10,7,4,2,1,2,4,7,10,14,19,20,15,12,8,5,4,3,4,5,8,12,15,20,22,17,13,11,8,7,6,7,8,11,13,17,22,24,21,16,13,12,10,9,10,12,13,16,21,24,25,23,21,17,15,14,13,14,15,17,21,23,25,26,25,24,22,20,19,18,19,20,22,24,25,26]
  let key (s : Fin 13 × Fin 13) : Fin 27 := cs.getD (idx s) 0
  let rs : Array ℤ := #[0,4,8,16,20,32,36,40,52,64,68,72,80,100,104,116,128,136,144,148,160,164,180,200,208,244,288]
  let ls : Array ℤ := #[0,1012,2152,4512,5716,9472,10724,11976,15876,20352,21916,23600,26968,35868,37744,43708,50104,54528,59288,61756,69496,72300,84220,100000,106632,141156,186432]
  let hs : Array ℤ := #[0,5892,6568,7920,8596,10624,11300,11976,15876,20352,21916,23600,26968,35868,37744,43708,50104,54528,59288,61756,69496,72300,84220,100000,106632,141156,186432]
  let aa : Array Bool := #[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
  let fs : Array ℤ := #[0,676,1352,2704,3380,6848,8076,9328,13228,17704,19268,20952,24320,33220,35096,41060,47456,51880,56640,59108,66848,69652,81572,97352,103984,138508,183784]
  let R (k : Fin 27) := rs.getD k.val 0
  let lo (k : Fin 27) := ls.getD k.val 0
  let hi (k : Fin 27) := hs.getD k.val 0
  let paired (k : Fin 27) := aa.getD k.val false
  let F (k : Fin 27) := fs.getD k.val 0
  have look : ∀ s, rad s = R (key s) ∧ min (P s) (P (r s)) = lo (key s) ∧
      max (P s) (P (r s)) = hi (key s) ∧ (r s ≠ s ↔ paired (key s)=true) ∧
      freeP s=F (key s) := by decide +kernel
  have rowReg : ∀ v k, tag v ≠ true → W v*R k ≤ U v+lo k := by decide +kernel
  have rowPair : ∀ v k, paired k=true → W v*R k ≤ U v+hi k := by decide +kernel
  have rowFree : ∀ v k, W v*R k ≤ freeU v+F k := by decide +kernel
  refine ⟨tag,W,U,P,freeU,freeP,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro v s h
    change W v*rad s ≤ U v+min (P s) (P (r s))
    rw [(look s).1,(look s).2.1]
    exact rowReg v (key s) h
  · intro v s h
    change W v*rad s ≤ U v+max (P s) (P (r s))
    rw [(look s).1,(look s).2.2.1]
    exact rowPair v (key s) ((look s).2.2.2.1.mp h)
  · decide +kernel
  · intro v s
    change W v*rad s ≤ freeU v+freeP s
    rw [(look s).1,(look s).2.2.2.2]
    exact rowFree v (key s)
  · decide +kernel

namespace FiniteDelacorte

variable {I D : Type*} [Fintype I] [Fintype D]

theorem variance (w x : I → ℤ) :
    (∑ i, ∑ j, w i * w j * (x i - x j)^2) =
    2 * ((∑ i, w i) * (∑ i, w i * (x i)^2) - (∑ i, w i * x i)^2) := by
  calc
    _ = ∑ i, ∑ j, ((w i * (x i)^2) * w j -
        (2*(w i * x i)) * (w j * x j) + w i * (w j * (x j)^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ((w i * (x i)^2) * (∑ j, w j) -
        (2*(w i*x i)) * (∑ j, w j*x j) + w i * (∑ j, w j*(x j)^2)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      ring

theorem resolve (g : I → I → ℤ) (P : D → ℤ) (w : D → I → ℤ)
    (hg : ∀ i j, g i j = ∑ d, P d * (w d i * w d j)) (x : I → ℤ) :
    (∑ i, ∑ j, g i j * (x i - x j)^2) =
      ∑ d, P d * (2 * ((∑ i, w d i) * (∑ i, w d i * (x i)^2) -
        (∑ i, w d i * x i)^2)) := by
  calc
    _ = ∑ i, ∑ j, ∑ d, P d * ((w d i * w d j) * (x i - x j)^2) := by
      simp only [hg, Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑ d, ∑ j, P d * ((w d i * w d j) * (x i - x j)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ d, ∑ i, ∑ j, P d * ((w d i * w d j) * (x i - x j)^2) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [← Finset.mul_sum, variance]

theorem separated {O : Type*} (seat : I → O) (rad : I → O → ℤ)
    (lambda : O → ℤ) (mu : D → I → O → ℤ) (pen : D → ℤ)
    (U : I → ℤ) (V : D → ℤ) (total : ℤ)
    (hcap : ∑ i, lambda (seat i) = total)
    (hU : ∀ i, rad i (seat i) - lambda (seat i) - (∑ d, mu d i (seat i)) ≤ U i)
    (hV : ∀ d, (∑ i, mu d i (seat i)) - pen d ≤ V d) :
    (∑ i, rad i (seat i)) - (∑ d, pen d) ≤ total + (∑ i, U i) + (∑ d, V d) := by
  have hr := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hU i)
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun d _ => hV d)
  simp only [Finset.sum_sub_distrib] at hr hp
  have sw : (∑ i, ∑ d, mu d i (seat i)) = ∑ d, ∑ i, mu d i (seat i) := Finset.sum_comm
  omega

theorem gcd_as_totients (a b N : ℕ) (ha : 0 < a) (le : a ≤ N) :
    Nat.gcd a b = ∑ d ∈ (Finset.range (N+1)).filter (fun k => k ∣ a ∧ k ∣ b), Nat.totient d := by
  have hn : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  have eq : (Finset.range (N+1)).filter (fun k => k ∣ a ∧ k ∣ b) = (Nat.gcd a b).divisors := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h, h'⟩
      exact ⟨Nat.dvd_gcd h h',hn⟩
    · rintro ⟨h,_⟩
      have A : k ∣ a := h.trans (Nat.gcd_dvd_left a b)
      have B : k ∣ b := h.trans (Nat.gcd_dvd_right a b)
      exact ⟨by have := Nat.le_of_dvd ha A; omega, A, B⟩
  rw [eq, Nat.sum_totient]

theorem cast_ordered (g : I → I → ℕ) (x y : I → ℤ) :
    ((∑ i, ∑ j, g i j * (((x i - x j)^2 + (y i-y j)^2).toNat) : ℕ) : ℤ)
       = ∑ i, ∑ j, (g i j : ℤ) * ((x i-x j)^2+(y i-y j)^2) := by
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]

end FiniteDelacorte

namespace FiniteDelacorte

open scoped BigOperators

theorem common_half (a b N : ℕ) (ha : 0 < a) (hb : 0 < b) (hA : a ≤ N)
    (hB : b ≤ N) (hne : a ≠ b) : Nat.gcd a b ≤ N / 2 := by
  by_contra! bad
  have h₁ : a = Nat.gcd a b := Nat.eq_of_dvd_of_lt_two_mul ha.ne' (Nat.gcd_dvd_left _ _) (by omega)
  have h₂ : b = Nat.gcd a b := Nat.eq_of_dvd_of_lt_two_mul hb.ne' (Nat.gcd_dvd_right _ _) (by omega)
  exact hne (h₁.trans h₂.symm)

theorem projected_gcd (a b N : ℕ) (ha : 0 < a) (hb : 0 < b) (hA : a ≤ N)
    (hB : b ≤ N) (hne : a ≠ b) :
    (Nat.gcd a b : ℤ) = ∑ d : Fin (N / 2 + 1), ((Nat.totient d : ℤ) *
      ((if (d : ℕ) ∣ a then 1 else 0) * (if (d : ℕ) ∣ b then 1 else 0))) := by
  let g := Nat.gcd a b
  have pos : g ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  have hbound : g ≤ N/2 := common_half a b N ha hb hA hB hne
  have e : (Finset.range (N/2 + 1)).filter (fun d => d ∣ a ∧ d ∣ b) = g.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_, e, e'⟩
      exact ⟨Nat.dvd_gcd e e',pos⟩
    · rintro ⟨h,_⟩
      have le := Nat.le_of_dvd (Nat.pos_of_ne_zero pos) h
      exact ⟨by omega, h.trans (Nat.gcd_dvd_left _ _), h.trans (Nat.gcd_dvd_right _ _)⟩
  have ne : Nat.gcd a b = ∑ d ∈ Finset.range (N/2 + 1),
      if d ∣ a ∧ d ∣ b then Nat.totient d else 0 := by
    rw [← Finset.sum_filter, e, Nat.sum_totient]
  rw [ne]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => (Nat.totient d : ℤ)*((if d ∣ a then 1 else 0)*(if d ∣ b then 1 else 0)))]
  apply Finset.sum_congr rfl
  intro d _
  by_cases a₀ : d ∣ a <;> by_cases b₀ : d ∣ b <;> simp [a₀, b₀]

theorem coordinate_gcd {I : Type*} [Fintype I] (N : ℕ) (lab : I → ℕ)
    (inj : Function.Injective lab) (lo : ∀ i, 0 < lab i) (hi : ∀ i, lab i ≤ N)
    (x : I → ℤ) :
    let D := Fin (N / 2 + 1)
    let P : D → ℤ := fun d => (Nat.totient (d : ℕ) : ℤ)
    let w : D → I → ℤ := fun d i => if (d : ℕ) ∣ lab i then 1 else 0
    (∑ i, ∑ j, (Nat.gcd (lab i) (lab j) : ℤ) * (x i - x j)^2) =
      ∑ d : D, P d * (2 * ((∑ i, w d i) * (∑ i, w d i * (x i)^2) -
        (∑ i, w d i * x i)^2)) := by
  dsimp only
  let P (d : Fin (N / 2 + 1)) : ℤ := Nat.totient (d : ℕ)
  let w (d : Fin (N / 2 + 1)) (i : I) : ℤ := if (d : ℕ) ∣ lab i then 1 else 0
  let g (i j : I) : ℤ := ∑ d, P d * (w d i * w d j)
  have agree (i j : I) : (Nat.gcd (lab i) (lab j) : ℤ) * (x i-x j)^2 =
      g i j * (x i-x j)^2 := by
    by_cases h : i = j
    · simp [h]
    · rw [projected_gcd (lab i) (lab j) N (lo i) (lo j) (hi i) (hi j) (fun eq => h (inj eq))]
  simp_rw [agree]
  exact resolve g P w (fun _ _ => rfl) x

end FiniteDelacorte

namespace FiniteDelacorte

variable {I D S : Type*} [Fintype I] [Fintype D] [Fintype S]

theorem radial_majorant (P : D → ℤ) (nonneg : ∀ d, 0 ≤ P d)
    (w : D → I → ℤ) (x : I → ℤ) :
    (∑ d, P d * (2 * ((∑ i, w d i) * (∑ i, w d i * (x i)^2) -
      (∑ i, w d i * x i)^2))) ≤
      2 * (∑ i, (∑ d, P d * (∑ j, w d j) * w d i) * (x i)^2) := by
  calc
    _ ≤ ∑ d, (2 * P d * (∑ j, w d j)) * (∑ i, w d i * (x i)^2) := by
      apply Finset.sum_le_sum
      intro d _
      nlinarith only [mul_nonneg (nonneg d) (sq_nonneg (∑ i, w d i * x i))]
    _ = ∑ d, ∑ i, (2 * (P d * (∑ j, w d j) * w d i) * (x i)^2) := by
      apply Finset.sum_congr rfl
      intro d _
      conv_lhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, ∑ d, (2 * (P d * (∑ j, w d j) * w d i) * (x i)^2) := Finset.sum_comm
    _ = _ := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      conv_rhs => rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring

theorem necessary_site (seat : I ≃ S) (C : I → S → ℤ) (U : I → ℤ) (L : S → ℤ)
    (feas : ∀ i s, C i s ≤ U i + L s) (threshold fixed : ℤ)
    (score : threshold ≤ fixed + ∑ i, C i (seat i)) (v : I) :
    U v + L (seat v) - C v (seat v) ≤ (fixed + (∑ i, U i) + (∑ s, L s)) - threshold := by
  let gap i := U i + L (seat i) - C i (seat i)
  have positive (i : I) : 0 ≤ gap i := sub_nonneg.mpr (feas i (seat i))
  have one : gap v ≤ ∑ i, gap i :=
    Finset.single_le_sum (f := gap) (fun i _ => positive i) (Finset.mem_univ v)
  have total : (∑ i, gap i) = (∑ i, U i) + (∑ s, L s) - (∑ i, C i (seat i)) := by
    simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp seat]
  change U v + L (seat v) - C v (seat v) ≤ ∑ i, gap i at one
  omega

end FiniteDelacorte

namespace FiniteDelacorte

theorem strict_separator (B sx sy x y q r : ℤ)
    (pos : 0 < B) (distinct : q ≠ x ∨ r ≠ y)
    (ineq : B*((q^2+r^2)-(x^2+y^2)) ≤ 2*((q-x)*sx+(r-y)*sy)) :
    0 < (sx-B*x)*(q-x)+(sy-B*y)*(r-y) := by
  have dist : 0 < (q-x)^2+(r-y)^2 := by
    rcases distinct with hx|hy
    · have h : q-x ≠ 0 := sub_ne_zero.mpr hx
      nlinarith only [sq_pos_of_ne_zero h, sq_nonneg (r-y)]
    · have h : r-y ≠ 0 := sub_ne_zero.mpr hy
      nlinarith only [sq_pos_of_ne_zero h, sq_nonneg (q-x)]
  nlinarith only [ineq, mul_pos pos dist]

end FiniteDelacorte

namespace FiniteDelacorte

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem antipodal_price {x y u v A B : ℤ} (nx ny : Prop)
    (h : ¬(nx ∧ ny)) (xa : x ≤ u+A) (ya : y ≤ v+A)
    (xb : ¬nx → x ≤ u+B) (yb : ¬ny → y ≤ v+B) :
    x+y ≤ u+v+A+B := by
  by_cases h₁ : nx
  · have h₂ : ¬ny := fun e => h ⟨h₁,e⟩
    linarith only [xa,yb h₂]
  · linarith only [xb h₁,ya]

theorem paired_sum (e : I ≃ I) (cost upper price : I → ℤ)
    (h : ∀ s, cost s+cost (e s) ≤ upper s+upper (e s)+price s+price (e s)) :
    ∑ s, cost s ≤ (∑ s, upper s)+(∑ s, price s) := by
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => h s)
  simp only [Finset.sum_add_distrib, Equiv.sum_comp e] at H
  omega

theorem rev_radius (n x y : ℤ) :
    (2*(n-1-x)-n+1)^2+(2*(n-1-y)-n+1)^2 =
      (2*x-n+1)^2+(2*y-n+1)^2 := by ring

end FiniteDelacorte

namespace FiniteDelacorte

variable {S J : Type*} [Fintype S] [Fintype J]

theorem conditional_pair_bound (rev : S ≃ S) (inv : ∀ s, rev (rev s) = s)
    (label : S ≃ J) (ne : J → Prop) (C : J → S → ℤ) (U : J → ℤ) (P : S → ℤ)
    (once : ∀ s, ¬ (ne (label s) ∧ ne (label (rev s))))
    (ordinary : ∀ v s, ¬ne v → C v s ≤ U v + min (P s) (P (rev s)))
    (any : ∀ v s, rev s ≠ s → C v s ≤ U v + max (P s) (P (rev s))) :
    (∑ s, C (label s) s) ≤ (∑ v, U v) + ∑ s, P s := by
  classical
  rw [← label.sum_comp U]
  apply paired_sum rev (fun s => C (label s) s) (fun s => U (label s)) P
  intro s
  by_cases fixed : rev s = s
  · have no : ¬ ne (label s) := fun h => (once s) ⟨h,by simpa [fixed] using h⟩
    have h := ordinary (label s) s no
    simp only [fixed,min_self] at h
    simp only [fixed]
    omega
  · have fixed' : rev (rev s) ≠ rev s := by rw [inv];exact Ne.symm fixed
    have u := any (label s) s fixed
    have v := any (label (rev s)) (rev s) fixed'
    have a := ordinary (label s) s
    have b := ordinary (label (rev s)) (rev s)
    rw [inv,max_comm] at v
    simp only [inv,min_comm (P (rev s)) (P s)] at b
    have t := antipodal_price (ne (label s)) (ne (label (rev s))) (once s) u v a b
    have w := max_add_min (P s) (P (rev s))
    omega

end FiniteDelacorte

open FiniteDelacorte
set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certified_maximizer : ∀ n : ℕ, 9 ≤ n → n ≤ 13 →
    ∃ ρ : Equiv.Perm (Fin n × Fin n),
      let b := fun p => (finProdFinEquiv (ρ p)).val+1
      let quiet := fun (p : Fin n × Fin n) => ∀ q, p ≠ q → Nat.gcd (b p) (b q)=1
      (∀ τ : Equiv.Perm (Fin n × Fin n), OMA.S_oeis_a261177.val n
        (fun p => (finProdFinEquiv (τ p)).val+1) ≤ OMA.S_oeis_a261177.val n b) ∧
      OMA.S_oeis_a261177.val n b ≤ ([299686,594789,1104084,1940285,3221808]:List ℕ).getD (n-9) 0 ∧
      (∀ p : Fin n × Fin n, p.1.val=n/2 → p.2.val=n/2 → b p=1) ∧
      (∀ p q, b p ≠ 1 → b q ≠ 1 →
        (∀ j, j ≠ p → j ≠ q → Nat.gcd (b p) (b j)=Nat.gcd (b q) (b j)) →
        (finProdFinEquiv p).val < (finProdFinEquiv q).val → b p < b q) ∧
      (∀ p, ¬quiet p → ∃ x y : ℤ, ∀ q, quiet q →
        0 < x*((q.1.val:ℤ)-(p.1.val:ℤ))+y*((q.2.val:ℤ)-(p.2.val:ℤ))) := by
  let Cell (n : ℕ) := Fin n × Fin n
  let valuation (n : ℕ) (b : Cell n → ℕ) : ℕ :=
    (∑ p : Cell n, ∑ q : Cell n,
      Nat.gcd (b p) (b q) *
        ((((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ))^2 + (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ))^2).toNat) / 2
  let lab {n : ℕ} (σ : Equiv.Perm (Cell n)) (p : Cell n) : ℕ := (finProdFinEquiv (σ p) : ℕ) + 1
  have lab_injective {n} (σ : Equiv.Perm (Cell n)) : Function.Injective (lab σ) := by
    intro p q h
    apply σ.injective
    apply finProdFinEquiv.injective
    apply Fin.ext
    exact Nat.add_right_cancel h
  have lab_upper {n} (σ : Equiv.Perm (Cell n)) (p) : lab σ p ≤ n*n :=
    (finProdFinEquiv (σ p)).isLt
  have valuation_majorized (n : ℕ) (σ : Equiv.Perm (Cell n)) :
      let D := Fin (n*n/2+1)
      let w : D → Cell n → ℤ := fun d p => if (d : ℕ) ∣ lab σ p then 1 else 0
      let P : D → ℤ := fun d => (Nat.totient (d : ℕ) : ℤ)
      let X : Cell n → ℤ := fun p => 2*(p.1.val : ℤ)-(n:ℤ)+1
      let Y : Cell n → ℤ := fun p => 2*(p.2.val : ℤ)-(n:ℤ)+1
      4*(valuation n (lab σ) : ℤ) ≤ ∑ d : D, P d * (
        (∑ p, w d p) * (∑ p, w d p * ((X p)^2 + (Y p)^2)) -
        ((∑ p, w d p * X p)^2 + (∑ p, w d p * Y p)^2)) := by
    let b := lab σ
    let D := Fin (n*n/2+1)
    let P (d : D) : ℤ := Nat.totient (d : ℕ)
    let w (d : D) (p : Cell n) : ℤ := if (d : ℕ) ∣ b p then 1 else 0
    let x (p : Cell n) : ℤ := p.1.val
    let y (p : Cell n) : ℤ := p.2.val
    let X (p : Cell n) : ℤ := 2*x p - (n:ℤ)+1
    let Y (p : Cell n) : ℤ := 2*y p - (n:ℤ)+1
    let g (p q : Cell n) := Nat.gcd (b p) (b q)
    let h : ℕ := ∑ p, ∑ q, g p q * (((x p-x q)^2+(y p-y q)^2).toNat)
    have h0 : 2*(valuation n b) ≤ h := Nat.mul_div_le _ _
    have h1 : 2*(valuation n b : ℤ) ≤ (h:ℤ) := by exact_mod_cast h0
    have C : (h:ℤ) = ∑ p, ∑ q, (g p q : ℤ) * ((x p-x q)^2+(y p-y q)^2) := cast_ordered g x y
    have scale : 4*(∑ p, ∑ q, (g p q : ℤ)*((x p-x q)^2+(y p-y q)^2)) =
        (∑ p, ∑ q, (g p q : ℤ)*(X p-X q)^2) + (∑ p, ∑ q, (g p q : ℤ)*(Y p-Y q)^2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      dsimp only [X,Y]
      ring
    have coord (z : Cell n → ℤ) :
        (∑ p, ∑ q, (g p q : ℤ)*(z p-z q)^2) = ∑ d : D, P d * (2*(
        (∑ p, w d p) * (∑ p, w d p * (z p)^2) - (∑ p, w d p*z p)^2)) :=
      coordinate_gcd (n*n) b (lab_injective σ) (fun p => Nat.succ_pos _) (lab_upper σ) z
    rw [←C, coord X, coord Y] at scale
    let rhs := ∑ d : D, P d * ((∑ p, w d p) * (∑ p, w d p * ((X p)^2+(Y p)^2)) -
        ((∑ p, w d p*X p)^2+(∑ p, w d p*Y p)^2))
    have sumrhs : (∑ d : D, P d * (2*((∑ p, w d p)*(∑ p, w d p*(X p)^2) -
          (∑ p, w d p*X p)^2))) + (∑ d : D, P d * (2*((∑ p, w d p)*(∑ p, w d p*(Y p)^2) -
          (∑ p, w d p*Y p)^2))) = 2*rhs := by
      dsimp only [rhs]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    rw [sumrhs] at scale
    change 4*(valuation n b : ℤ) ≤ rhs
    omega
  let labelEq {n} (σ : Equiv.Perm (Cell n)) : Cell n ≃ Fin (n*n) := σ.trans finProdFinEquiv
  let wt (n : ℕ) (v : Fin (n*n)) : ℤ :=
    ∑ d : Fin (n*n/2+1), (Nat.totient (d:ℕ):ℤ)*
        (∑ k : Fin (n*n), if (d:ℕ) ∣ k.val+1 then (1:ℤ) else 0)*
        (if (d:ℕ) ∣ v.val+1 then 1 else 0)
  let radius (n : ℕ) (p : Cell n) : ℤ :=
    (2*(p.1.val:ℤ)-(n:ℤ)+1)^2+(2*(p.2.val:ℤ)-(n:ℤ)+1)^2
  have radial_grid (n) (σ : Equiv.Perm (Cell n)) :
      4*(valuation n (lab σ):ℤ) ≤ ∑ p, wt n (labelEq σ p)*radius n p := by
    let D := Fin (n*n/2+1)
    let w (d : D) (p : Cell n) : ℤ := if (d:ℕ) ∣ lab σ p then 1 else 0
    let P (d : D) : ℤ := Nat.totient (d:ℕ)
    let X (p : Cell n) : ℤ := 2*(p.1.val:ℤ)-(n:ℤ)+1
    let Y (p : Cell n) : ℤ := 2*(p.2.val:ℤ)-(n:ℤ)+1
    have group (d : D) : (∑ p, w d p) =
        ∑ k : Fin (n*n), if (d:ℕ) ∣ k.val+1 then (1:ℤ) else 0 :=
      (labelEq σ).sum_comp (fun k => if (d:ℕ) ∣ k.val+1 then (1:ℤ) else 0)
    have lemma₁ (d : D) : P d * ((∑ p, w d p) * (∑ p, w d p*radius n p) -
        ((∑ p, w d p*X p)^2 + (∑ p, w d p*Y p)^2)) ≤
        (P d*(∑ p, w d p))*(∑ p, w d p*radius n p) := by
      have pos : 0 ≤ P d := Int.natCast_nonneg _
      nlinarith only [mul_nonneg pos (add_nonneg (sq_nonneg (∑ p, w d p*X p)) (sq_nonneg (∑ p, w d p*Y p)))]
    calc
      _ ≤ ∑ d, P d * ((∑ p, w d p) * (∑ p, w d p*radius n p) -
        ((∑ p, w d p*X p)^2 + (∑ p, w d p*Y p)^2)) := valuation_majorized n σ
      _ ≤ ∑ d, (P d*(∑ p, w d p))*(∑ p, w d p*radius n p) := Finset.sum_le_sum (fun d _ => lemma₁ d)
      _ = ∑ d, ∑ p, (P d*(∑ j, w d j)*w d p)*radius n p := by
        apply Finset.sum_congr rfl
        intro d _
        conv_lhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = ∑ p, ∑ d, (P d*(∑ j, w d j)*w d p)*radius n p := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        rw [←Finset.sum_mul]
        congr 1
        simp only [wt,group]
        rfl
  have count_multiples (N d : ℕ) :
      (∑ k : Fin N, if d ∣ k.val+1 then (1:ℤ) else 0) = (N/d : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if d ∣ j+1 then (1:ℤ) else 0),
      Finset.sum_boole, Nat.card_multiples]
  let wtFast (N i : ℕ) : ℤ :=
    ∑ d ∈ Finset.range (N/2+1), (Nat.totient d:ℤ)*(N/d : ℕ)*(if d ∣ i+1 then 1 else 0)
  have wt_eq_fast (n : ℕ) (v : Fin (n*n)) : wt n v = wtFast (n*n) v.val := by
    simp only [wt,wtFast,count_multiples]
    rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => (Nat.totient d:ℤ)*(n*n/d : ℕ)*(if d ∣ v.val+1 then (1:ℤ) else 0))]
  let energy {I : Type} [Fintype I] (w : I → I → ℤ) (X Y : I → ℤ) : ℤ :=
    ∑ i, ∑ j, w i j*((X i-X j)^2+(Y i-Y j)^2)
  have swap_neutral {I : Type} [Fintype I] [DecidableEq I] (w : I → I → ℤ) (hs : ∀ i j, w i j = w j i)
      (a b : I) (ab : a ≠ b) (diag : w a a = 0) (iso : ∀ j, w b j = 0)
      (X Y : I → ℤ) :
      energy w (X ∘ Equiv.swap a b) (Y ∘ Equiv.swap a b) - energy w X Y =
        2*(∑ j, w a j * (((X b-X j)^2+(Y b-Y j)^2) - ((X a-X j)^2+(Y a-Y j)^2))) := by
    let G (i : I) := w a i*(((X b-X i)^2+(Y b-Y i)^2)-((X a-X i)^2+(Y a-Y i)^2))
    have con (i j : I) :
        w i j * (((X ∘ Equiv.swap a b) i - (X ∘ Equiv.swap a b) j)^2 +
                   ((Y ∘ Equiv.swap a b) i - (Y ∘ Equiv.swap a b) j)^2) -
        w i j * ((X i-X j)^2+(Y i-Y j)^2) =
        (if i = a then G j else 0) + (if j = a then G i else 0) := by
      by_cases h : i = a <;> by_cases k : j = a
      · subst i; subst j; simp [G,diag]
      · subst i
        by_cases t : j = b
        · subst j; simp [G,hs a b,iso,ab.symm]
        · simp [G,k,t,Equiv.swap_apply_of_ne_of_ne,Function.comp_apply,mul_sub]
      · subst j
        by_cases t : i = b
        · subst i; simp [G,hs a b,iso,ab.symm]
        · simp [G,h,t,Equiv.swap_apply_of_ne_of_ne,Function.comp_apply,hs i a]
          ring
      · by_cases s : i = b
        · subst i; simp [iso,h,k]
        · by_cases t : j = b
          · subst j; simp [hs i b,iso,h,k]
          · simp [h,k,s,t,Equiv.swap_apply_of_ne_of_ne]
    simp only [energy]
    simp only [← Finset.sum_sub_distrib,con,Finset.sum_add_distrib]
    simp [G, two_mul, Finset.sum_ite_irrel]
  have neutral_disk {I : Type} [Fintype I] [DecidableEq I] (w : I → I → ℤ) (hs : ∀ i j, w i j = w j i)
      (a b : I) (ab : a ≠ b) (diag : w a a = 0) (iso : ∀ j, w b j = 0)
      (X Y : I → ℤ)
      (optimal : energy w (X ∘ Equiv.swap a b) (Y ∘ Equiv.swap a b) ≤ energy w X Y) :
      (∑ j, w a j)*(((X b)^2+(Y b)^2)-((X a)^2+(Y a)^2)) ≤
        2*((X b-X a)*(∑ j, w a j*X j) + (Y b-Y a)*(∑ j, w a j*Y j)) := by
    have h := swap_neutral w hs a b ab diag iso X Y
    have term :
        (∑ j, w a j * (((X b-X j)^2+(Y b-Y j)^2) - ((X a-X j)^2+(Y a-Y j)^2))) =
          (∑ j, w a j)*(((X b)^2+(Y b)^2)-((X a)^2+(Y a)^2)) -
          2*((X b-X a)*(∑ j, w a j*X j)+(Y b-Y a)*(∑ j, w a j*Y j)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    omega
  let rawGrid (n : ℕ) (b : Cell n → ℕ) : ℕ :=
    ∑ p, ∑ q, Nat.gcd (b p) (b q) *
      (((p.1.val : ℤ)-(q.1.val:ℤ))^2 + ((p.2.val:ℤ)-(q.2.val:ℤ))^2).toNat
  let ex {n : ℕ} (b : Cell n → ℕ) (p q : Cell n) : ℤ :=
    if p=q then 0 else (Nat.gcd (b p) (b q):ℤ)-1
  let diskX {n : ℕ} (p : Cell n) : ℤ := p.1.val
  let diskY {n : ℕ} (p : Cell n) : ℤ := p.2.val
  have raw_energy (n : ℕ) (b : Cell n → ℕ) :
      (rawGrid n b : ℤ) =
        energy (fun _ _ : Cell n => 1) diskX diskY +
        energy (ex b) diskX diskY := by
    rw [show (rawGrid n b : ℤ) = _ from
      (cast_ordered (fun p q => Nat.gcd (b p) (b q)) diskX diskY)]
    simp only [energy]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i=j
    · simp [h]
    · simp only [ex,if_neg h]
      ring
  have energy_reindex {I : Type} [Fintype I] (τ : I ≃ I)
      (w : I → I → ℤ) (X Y : I → ℤ) :
      energy (fun i j => w (τ i) (τ j)) X Y = energy w (X ∘ τ.symm) (Y ∘ τ.symm) := by
    let F (i j : I) := w i j * (((X ∘ τ.symm) i-(X ∘ τ.symm) j)^2+
      ((Y ∘ τ.symm) i-(Y ∘ τ.symm) j)^2)
    calc
      _ = ∑ i, ∑ j, F (τ i) (τ j) := by simp [F,energy,Function.comp_apply]
      _ = ∑ i, ∑ j, F (τ i) j := by
        apply Finset.sum_congr rfl
        intro i _
        exact τ.sum_comp (F (τ i))
      _ = _ := τ.sum_comp (fun i => ∑ j, F i j)
  have swap_score {n : ℕ} (σ : Equiv.Perm (Cell n)) (a b : Cell n)
      (optimal : ∀ ρ : Equiv.Perm (Cell n), rawGrid n (lab ρ) ≤ rawGrid n (lab σ)) :
      energy (ex (lab σ)) (diskX ∘ Equiv.swap a b) (diskY ∘ Equiv.swap a b) ≤
        energy (ex (lab σ)) diskX diskY := by
    let τ := Equiv.swap a b
    let ρ := τ.trans σ
    have h0 : (rawGrid n (lab ρ):ℤ) ≤ (rawGrid n (lab σ):ℤ) := by exact_mod_cast optimal ρ
    rw [raw_energy,raw_energy] at h0
    have ht : ex (lab ρ) = fun i j => ex (lab σ) (τ i) (τ j) := by
      funext i j
      by_cases h : i=j
      · simp [ex,h]
      · have hk : τ i ≠ τ j := fun t => h (τ.injective t)
        simp only [ex,if_neg h,if_neg hk]
        rfl
    rw [ht, energy_reindex τ (ex (lab σ)) diskX diskY] at h0
    exact le_of_add_le_add_left h0
  have best_raw (n : ℕ) :
      ∃ σ : Equiv.Perm (Cell n), ∀ ρ : Equiv.Perm (Cell n), rawGrid n (lab ρ) ≤ rawGrid n (lab σ) := by
    simpa using
      (Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Cell n)))
        (fun σ => rawGrid n (lab σ)) Finset.univ_nonempty)
  let isolated {n} (σ : Equiv.Perm (Cell n)) (p : Cell n) : Prop := ∀ q, ex (lab σ) p q = 0
  have ex_symm {n} (b : Cell n → ℕ) (p q) : ex b p q = ex b q p := by
    by_cases eq : p=q
    · simp [eq]
    · simp [ex,eq,Ne.symm eq,Nat.gcd_comm]
  have ex_nonneg {n} (σ : Equiv.Perm (Cell n)) (p q) : 0 ≤ ex (lab σ) p q := by
    by_cases eq : p=q
    · simp [ex,eq]
    · simp only [ex,if_neg eq]
      have hp : 0 < lab σ p := Nat.succ_pos _
      have h := Nat.gcd_pos_of_pos_left (lab σ q) hp
      omega
  have supports_neutrals {n} (σ : Equiv.Perm (Cell n)) (p : Cell n)
      (maximal : ∀ ρ : Equiv.Perm (Cell n), rawGrid n (lab ρ) ≤ rawGrid n (lab σ))
      (notIso : ¬ isolated σ p) :
      ∃ a b : ℤ, ∀ q, isolated σ q →
        0 < a*(diskX q-diskX p)+b*(diskY q-diskY p) := by
    let w := ex (lab σ)
    let B := ∑ q, w p q
    let sx := ∑ q, w p q*diskX q
    let sy := ∑ q, w p q*diskY q
    have pos : 0 < B := by
      have hn : ¬∀ q, w p q=0 := notIso
      push_neg at hn
      obtain ⟨q,hq⟩ := hn
      have hq' : 0 < w p q := lt_of_le_of_ne (ex_nonneg σ p q) (Ne.symm hq)
      exact hq'.trans_le (Finset.single_le_sum (f:=fun j => w p j)
        (fun j _ => ex_nonneg σ p j) (Finset.mem_univ q))
    refine ⟨sx-B*diskX p,sy-B*diskY p,?_⟩
    intro q iso
    have neq : p ≠ q := fun h => notIso (h.symm ▸ iso)
    have coordinates : diskX q ≠ diskX p ∨ diskY q ≠ diskY p := by
      by_contra! h
      apply neq
      apply Prod.ext
      · apply Fin.ext
        exact_mod_cast (show (p.1.val:ℤ)=(q.1.val:ℤ) from h.1.symm)
      · apply Fin.ext
        exact_mod_cast (show (p.2.val:ℤ)=(q.2.val:ℤ) from h.2.symm)
    apply strict_separator B sx sy (diskX p) (diskY p) (diskX q) (diskY q) pos coordinates
    exact neutral_disk w (ex_symm (lab σ)) p q neq (by simp [w,ex]) iso diskX diskY
      (swap_score σ p q maximal)
  let reverseCell (n : ℕ) : Cell n ≃ Cell n := (Fin.revPerm).prodCongr Fin.revPerm
  have isolate_from_tag {n} (σ : Equiv.Perm (Cell n)) (tag : Fin (n*n) → Prop)
      (valid : ∀ v j : Fin (n*n), tag v → v ≠ j → Nat.gcd (v.val+1) (j.val+1) = 1)
      {s : Cell n} (hs : tag (labelEq σ s)) : isolated σ s := by
    intro q
    by_cases h : s=q
    · simp [ex,h]
    · have ne := fun eq => h ((labelEq σ).injective eq)
      have g := valid (labelEq σ s) (labelEq σ q) hs ne
      change Nat.gcd (lab σ s) (lab σ q) = 1 at g
      simp [ex,h,g]
  have odd_missing_bound (n : ℕ) (center : Cell n) (tag : Fin (n*n) → Prop)
      (W U : Fin (n*n) → ℤ) (P : Cell n → ℤ)
      (hW : ∀ v, wtFast (n*n) v.val = W v)
      (htag : ∀ v j : Fin (n*n), tag v → v ≠ j → Nat.gcd (v.val+1) (j.val+1)=1)
      (hregular : ∀ v s, ¬tag v → W v*radius n s ≤ U v+min (P s) (P (reverseCell n s)))
      (hany : ∀ v s, reverseCell n s ≠ s →
        W v*radius n s ≤ U v+max (P s) (P (reverseCell n s)))
      (hgeo : ∀ s : Cell n,
        diskX s + diskX (reverseCell n s) = 2*diskX center ∧
        diskY s + diskY (reverseCell n s) = 2*diskY center)
      (σ : Equiv.Perm (Cell n))
      (opt : ∀ ρ : Equiv.Perm (Cell n), rawGrid n (lab ρ) ≤ rawGrid n (lab σ))
      (bad : ¬isolated σ center) :
      4*(valuation n (lab σ) : ℤ) ≤ (∑ v, U v)+(∑ p, P p) := by
    obtain ⟨x,y,hs⟩ := supports_neutrals σ center opt bad
    have once (s : Cell n) : ¬(tag (labelEq σ s) ∧ tag (labelEq σ (reverseCell n s))) := by
      rintro ⟨h,k⟩
      have pos₁ := hs s (isolate_from_tag σ tag htag h)
      have pos₂ := hs (reverseCell n s) (isolate_from_tag σ tag htag k)
      have ex : diskX (reverseCell n s) = 2*diskX center-diskX s := by linarith only [(hgeo s).1]
      have ey : diskY (reverseCell n s) = 2*diskY center-diskY s := by linarith only [(hgeo s).2]
      rw [ex,ey] at pos₂
      nlinarith only [pos₁,pos₂]
    have inv (s : Cell n) : reverseCell n (reverseCell n s)=s := by
      exact (Prod.ext (Fin.rev_rev _) (Fin.rev_rev _))
    have first := radial_grid n σ
    simp only [wt_eq_fast,hW] at first
    exact first.trans (conditional_pair_bound (reverseCell n) inv (labelEq σ) tag
      (fun v s => W v*radius n s) U P once hregular hany)
  have swap_raw_eq {n} (σ : Equiv.Perm (Cell n)) (a b : Cell n) :
      (rawGrid n (lab ((Equiv.swap a b).trans σ)) : ℤ) =
        energy (fun _ _ : Cell n => 1) diskX diskY +
          energy (ex (lab σ)) (diskX ∘ Equiv.swap a b) (diskY ∘ Equiv.swap a b) := by
    rw [raw_energy]
    congr 1
    let τ := Equiv.swap a b
    have ht : ex (lab (τ.trans σ)) = fun i j => ex (lab σ) (τ i) (τ j) := by
      funext i j
      by_cases h : i=j
      · simp [ex,h]
      · have h' : τ i ≠ τ j := fun e => h (τ.injective e)
        simp only [ex,if_neg h,if_neg h']
        rfl
    rw [ht,energy_reindex τ (ex (lab σ)) diskX diskY] <;> rfl
  have normalize_one {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Cell n)) (a : Cell n)
      (neutral : isolated σ a) :
      ∃ ρ : Equiv.Perm (Cell n), lab ρ a = 1 ∧ rawGrid n (lab ρ) = rawGrid n (lab σ) := by
    let oneIndex : Fin (n*n) := ⟨0,Nat.mul_pos hn hn⟩
    let b := (labelEq σ).symm oneIndex
    have lbl : lab σ b = 1 := by
      change ((labelEq σ b).val+1)=1
      simp [b,oneIndex]
    by_cases eq : a=b
    · exact ⟨σ,by simpa [eq] using lbl,rfl⟩
    · let ρ := (Equiv.swap a b).trans σ
      have ib : isolated σ b := by
        intro i
        by_cases s : b=i
        · simp [ex,s]
        · simp [ex,s,lbl]
      have S := swap_neutral (ex (lab σ)) (ex_symm (lab σ)) a b eq
        (by simp [ex]) ib diskX diskY
      simp only [show ∀ i, ex (lab σ) a i=0 from neutral,zero_mul,Finset.sum_const_zero,mul_zero] at S
      refine ⟨ρ,?_,?_⟩
      · change lab σ ((Equiv.swap a b) a)=1
        simpa using lbl
      · have A := swap_raw_eq σ a b
        have B := raw_energy n (lab σ)
        change rawGrid n (lab ((Equiv.swap a b).trans σ)) = _
        omega
  have even_missing_bound (n : ℕ) (tag : Fin (n*n) → Prop) (crit : Cell n → Prop)
      (r m : Cell n → Cell n) (inv : ∀ s, r (r s) = s)
      (W U : Fin (n*n) → ℤ) (P : Cell n → ℤ)
      (hW : ∀ v, wtFast (n*n) v.val = W v)
      (htag : ∀ v j : Fin (n*n), tag v → v ≠ j → Nat.gcd (v.val+1) (j.val+1)=1)
      (hreg : ∀ v s, (¬tag v ∨ ¬crit s) → W v*radius n s ≤ U v+min (P s) (P (r s)))
      (hany : ∀ v s, r s ≠ s → W v*radius n s ≤ U v+max (P s) (P (r s)))
      (hgeo : ∀ s, crit s → radius n (m s) ≤ 2 ∧
        2*diskX s + diskX (r s) = 3*diskX (m s) ∧
        2*diskY s + diskY (r s) = 3*diskY (m s))
      (σ : Equiv.Perm (Cell n))
      (opt : ∀ ρ : Equiv.Perm (Cell n), rawGrid n (lab ρ) ≤ rawGrid n (lab σ))
      (bad : ∀ p, radius n p ≤ 2 → ¬isolated σ p) :
      4*(valuation n (lab σ) : ℤ) ≤ (∑ v, U v)+(∑ p, P p) := by
    classical
    let e := labelEq σ
    let R : Cell n ≃ Cell n := ⟨r,r,inv,inv⟩
    let flagged (v : Fin (n*n)) := tag v ∧ crit (e.symm v)
    have once (s : Cell n) : ¬(flagged (e s) ∧ flagged (e (R s))) := by
      rintro ⟨⟨h,k⟩,⟨hr,_⟩⟩
      have c : crit s := by simpa using k
      obtain ⟨hc,hx,hy⟩ := hgeo s c
      obtain ⟨x,y,hs⟩ := supports_neutrals σ (m s) opt (bad _ hc)
      have pos₁ := hs s (isolate_from_tag σ tag htag h)
      have pos₂ := hs (r s) (isolate_from_tag σ tag htag hr)
      have ex : diskX (r s)=3*diskX (m s)-2*diskX s := by linarith only [hx]
      have ey : diskY (r s)=3*diskY (m s)-2*diskY s := by linarith only [hy]
      rw [ex,ey] at pos₂
      nlinarith only [pos₁,pos₂]


    have paid := paired_sum R (fun s => W (e s)*radius n s) (fun s => U (e s)) P
    have pair (s : Cell n) : W (e s)*radius n s + W (e (R s))*radius n (R s) ≤
        U (e s)+U (e (R s))+P s+P (R s) := by
      have basic (p : Cell n) (h : ¬flagged (e p)) :
          W (e p)*radius n p ≤ U (e p)+min (P p) (P (r p)) := by
        apply hreg
        by_contra! both
        apply h
        exact ⟨both.1,by simpa using both.2⟩
      by_cases f : r s=s
      · have f' : R s=s := f
        have no : ¬flagged (e s) := fun h => once s ⟨h,by simpa [f'] using h⟩
        have z := basic s no
        rw [f,min_self] at z
        rw [f']
        omega
      · have f' : r (r s) ≠ r s := by rw [inv];exact Ne.symm f
        have z := hany (e s) s f
        have z' := hany (e (r s)) (r s) f'
        have u := basic s
        have u' := basic (r s)
        rw [inv,max_comm] at z'
        simp only [inv,min_comm (P (r s)) (P s)] at u'
        have t := antipodal_price (flagged (e s)) (flagged (e (r s)))
          (once s) z z' u u'
        have w := max_add_min (P s) (P (r s))
        change W (e s)*radius n s + W (e (r s))*radius n (r s) ≤ U (e s)+U (e (r s))+P s+P (r s)
        omega
    have total := paid pair
    rw [e.sum_comp] at total
    have first := radial_grid n σ
    simp only [wt_eq_fast,hW] at first
    exact first.trans total
  let revOr {n : ℕ} (b : Bool) : Fin n ≃ Fin n := if b then Fin.revPerm else Equiv.refl _
  let flip {n : ℕ} (u v : Bool) : Cell n ≃ Cell n := (revOr u).prodCongr (revOr v)
  have flip_axis {n} (b : Bool) (t z : Fin n) :
      (((revOr b t).val:ℤ)-((revOr b z).val:ℤ))^2 = ((t.val:ℤ)-(z.val:ℤ))^2 := by
    cases b with
    | false => rfl
    | true =>
      have ident (i : Fin n) : ((revOr true i).val:ℤ) = (n:ℤ)-1-(i.val:ℤ) := by
        change ((n-(i.val+1):ℕ):ℤ) = _
        have := i.isLt
        omega
      rw [ident,ident]
      ring
  have flip_raw {n} (u v : Bool) (σ : Equiv.Perm (Cell n)) :
      rawGrid n (lab ((flip u v).trans σ)) = rawGrid n (lab σ) := by
    let T : Cell n ≃ Cell n := flip u v
    let d (p q : Cell n) : ℕ := (((p.1.val:ℤ)-(q.1.val:ℤ))^2+((p.2.val:ℤ)-(q.2.val:ℤ))^2).toNat
    let f (p q : Cell n) := Nat.gcd (lab σ p) (lab σ q)*d p q
    have iso (p q : Cell n) : d (T p) (T q) = d p q := by
      exact congrArg Int.toNat (congrArg₂ (fun (a b : ℤ) => a+b)
        (flip_axis u p.1 q.1) (flip_axis v p.2 q.2))
    calc
      _ = ∑ p, ∑ q, f (T p) (T q) := by
        simp only [rawGrid]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        change Nat.gcd (lab σ (T p)) (lab σ (T q))*d p q = _
        simp only [f,iso]
      _ = ∑ p, ∑ q, f (T p) q := by
        apply Finset.sum_congr rfl
        intro p _
        exact T.sum_comp (f (T p))
      _ = _ := T.sum_comp (fun p => ∑ q, f p q)
  have place_center {n : ℕ} (hn : 0<n) (c : Cell n)
      (orbit : ∀ p : Cell n, radius n p ≤ 2 → ∃ u v : Bool, flip u v c=p)
      (σ : Equiv.Perm (Cell n)) {p : Cell n} (hp : radius n p ≤ 2) (hi : isolated σ p) :
      ∃ θ : Equiv.Perm (Cell n), lab θ c=1 ∧ rawGrid n (lab θ)=rawGrid n (lab σ) := by
    obtain ⟨ρ,one,eq⟩ := normalize_one hn σ p hi
    obtain ⟨u,v,h⟩ := orbit p hp
    refine ⟨(flip u v).trans ρ,?_,(flip_raw u v ρ).trans eq⟩
    change lab ρ (flip u v c)=1
    rw [h]; exact one
  have swap_twins {n : ℕ} (σ : Equiv.Perm (Cell n)) {a b : Cell n}
      (twin : ∀ j, j ≠ a → j ≠ b →
        Nat.gcd (lab σ a) (lab σ j)=Nat.gcd (lab σ b) (lab σ j)) :
      rawGrid n (lab ((Equiv.swap a b).trans σ)) = rawGrid n (lab σ) := by
    by_cases ab : a=b
    · subst b; simp
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    by_cases pq : p=q
    · subst q; simp
    change Nat.gcd (lab σ ((Equiv.swap a b) p)) (lab σ ((Equiv.swap a b) q)) * _ = _
    congr 1
    by_cases pa : p=a
    · subst p
      by_cases qb : q=b
      · subst q; simp [Nat.gcd_comm]
      · have qa := Ne.symm pq
        simpa [Equiv.swap_apply_of_ne_of_ne qa qb] using (twin q qa qb).symm
    · by_cases pb : p=b
      · subst p
        by_cases qa : q=a
        · subst q; simp [Nat.gcd_comm]
        · have qb := Ne.symm pq
          simpa [Equiv.swap_apply_of_ne_of_ne qa qb] using (twin q qa qb)
      · have fixed := Equiv.swap_apply_of_ne_of_ne pa pb
        by_cases qa : q=a
        · subst q
          simp only [fixed,Equiv.swap_apply_left,Nat.gcd_comm (lab σ p)]
          exact (twin p pa pb).symm
        · by_cases qb : q=b
          · subst q
            simp only [fixed,Equiv.swap_apply_right,Nat.gcd_comm (lab σ p)]
            exact twin p pa pb
          · simp [fixed,Equiv.swap_apply_of_ne_of_ne qa qb]
  have sort_twins_fixed {n : ℕ} (σ : Equiv.Perm (Cell n)) (c : Cell n) (oneσ : lab σ c=1) (priority : Cell n → ℤ) :
      ∃ ρ : Equiv.Perm (Cell n), lab ρ c=1 ∧ rawGrid n (lab ρ) = rawGrid n (lab σ) ∧
        (∀ a b : Cell n, a ≠ c → b ≠ c → priority a < priority b → (∀ j, j ≠ a → j ≠ b → Nat.gcd (lab ρ a) (lab ρ j)=Nat.gcd (lab ρ b) (lab ρ j)) → lab ρ a < lab ρ b) := by
    classical
    let raw (θ : Equiv.Perm (Cell n)) := rawGrid n (lab θ)
    let sec (θ : Equiv.Perm (Cell n)) : ℤ := ∑ p, priority p*(lab θ p : ℤ)
    let winners : Finset (Equiv.Perm (Cell n)) := Finset.univ.filter (fun θ => lab θ c=1 ∧ raw θ = raw σ)
    have winnerσ : σ ∈ winners := by simp [winners,oneσ]
    obtain ⟨ρ,hρ,hmax⟩ := Finset.exists_max_image winners sec ⟨σ,winnerσ⟩
    obtain ⟨one,score⟩ := (Finset.mem_filter.mp hρ).2
    refine ⟨ρ,one,score,?_⟩
    intro a b ac bc kab tw
    have ne : a ≠ b := fun e => (ne_of_lt kab) (congrArg priority e)
    by_contra! bad
    have neq : lab ρ a ≠ lab ρ b := fun e => ne (lab_injective ρ e)
    have rev : (lab ρ b:ℤ) < (lab ρ a:ℤ) := by exact_mod_cast lt_of_le_of_ne bad (Ne.symm neq)
    let θ := (Equiv.swap a b).trans ρ
    have θwin : θ ∈ winners := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change lab ρ ((Equiv.swap a b) c)=1 ∧ _
      exact ⟨by simpa [Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm] using one,(swap_twins ρ tw).trans score⟩⟩
    have bound := hmax θ θwin
    have diff (p : Cell n) :
        priority p*(lab θ p:ℤ)-priority p*(lab ρ p:ℤ) =
         (if p=a then priority a*((lab ρ b:ℤ)-(lab ρ a:ℤ)) else 0) +
         (if p=b then priority b*((lab ρ a:ℤ)-(lab ρ b:ℤ)) else 0) := by
      change priority p * (lab ρ ((Equiv.swap a b) p):ℤ) - _ = _
      by_cases h : p=a
      · subst p; simp [ne]; ring
      · by_cases k : p=b
        · subst p; simp [ne.symm]; ring
        · simp [h,k,Equiv.swap_apply_of_ne_of_ne]
    have delta : sec θ-sec ρ = priority a*((lab ρ b:ℤ)-(lab ρ a:ℤ))+
        priority b*((lab ρ a:ℤ)-(lab ρ b:ℤ)) := by
      let A := priority a*((lab ρ b:ℤ)-(lab ρ a:ℤ))
      let B := priority b*((lab ρ a:ℤ)-(lab ρ b:ℤ))
      have single (i : Cell n) (k : ℤ) : (∑ p : Cell n, if p=i then k else 0)=k := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ ne; simp [ne]
        · simp
      calc
        _ = ∑ p, (priority p*(lab θ p:ℤ)-priority p*(lab ρ p:ℤ)) :=
          (Finset.sum_sub_distrib (fun p : Cell n => priority p*(lab θ p:ℤ))
            (fun p : Cell n => priority p*(lab ρ p:ℤ))).symm
        _ = ∑ p : Cell n, ((if p=a then A else 0)+(if p=b then B else 0)) :=
          Finset.sum_congr rfl (fun p _ => diff p)
        _ = A+B := by rw [Finset.sum_add_distrib,single,single]
    nlinarith only [bound,delta,mul_pos (sub_pos.mpr kab) (sub_pos.mpr rev)]
  have viable {n} (σ : Equiv.Perm (Cell n)) (p : Cell n) :
      isolated σ p ↔ ∀ q, p ≠ q → Nat.gcd (lab σ p) (lab σ q)=1 := by
    constructor
    · intro h q ne
      have z := h q
      change ex (lab σ) p q=0 at z
      simp only [ex,if_neg ne] at z
      omega
    · intro h q
      by_cases b : p=q
      · simp [ex,b]
      · simp [ex,b,h q b]
  have upper (n : ℕ) (σ : Equiv.Perm (Cell n))
      (W U : Fin (n*n) → ℤ) (P : Cell n → ℤ)
      (hW : ∀ v, wtFast (n*n) v.val = W v)
      (row : ∀ v s, W v*radius n s ≤ U v + P s) :
      4*(valuation n (lab σ):ℤ) ≤ (∑ v,U v)+(∑ s,P s) := by
    have a := radial_grid n σ
    simp only [wt_eq_fast,hW] at a
    have b := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => row (labelEq σ s) s)
    simp only [Finset.sum_add_distrib,Equiv.sum_comp] at b
    exact a.trans b

  have priced9 (σ : Equiv.Perm (Cell 9))
      (opt : ∀ ρ : Equiv.Perm (Cell 9), rawGrid 9 (lab ρ) ≤ rawGrid 9 (lab σ)) :
      valuation 9 (lab σ) ≤ 299686 ∧
      ((∀ p, radius 9 p ≤ 2 → ¬isolated σ p) → valuation 9 (lab σ) < 298864) := by
    obtain ⟨tag,W,U,P,F,G,hw,ht,hreg,hany,ts,hfree,freeval⟩ := price9
    have reg := upper 9 σ W F G hw hfree
    rw [freeval] at reg
    constructor
    · omega
    · intro missing
      have h := odd_missing_bound 9 (4,4) (fun v => tag v=true) W U P hw ht hreg hany
        (by decide +kernel) σ opt (missing (4,4) (by decide +kernel))
      rw [ts] at h
      omega

  have priced10 (σ : Equiv.Perm (Cell 10))
      (opt : ∀ ρ : Equiv.Perm (Cell 10), rawGrid 10 (lab ρ) ≤ rawGrid 10 (lab σ)) :
      valuation 10 (lab σ) ≤ 594789 ∧
      ((∀ p, radius 10 p ≤ 2 → ¬isolated σ p) → valuation 10 (lab σ) < 593378) := by
    obtain ⟨tag,W,U,P,F,G,K,r,m,hw,ht,inv,geo,hreg,hany,ts,hfree,freeval⟩ := price10
    have reg := upper 10 σ W F G hw hfree
    rw [freeval] at reg
    constructor
    · omega
    · intro missing
      have h := even_missing_bound 10 (fun v => tag v=true) (fun s => K s=true) r m inv
        W U P hw ht hreg hany geo σ opt missing
      rw [ts] at h
      omega

  have priced11 (σ : Equiv.Perm (Cell 11))
      (opt : ∀ ρ : Equiv.Perm (Cell 11), rawGrid 11 (lab ρ) ≤ rawGrid 11 (lab σ)) :
      valuation 11 (lab σ) ≤ 1104084 ∧
      ((∀ p, radius 11 p ≤ 2 → ¬isolated σ p) → valuation 11 (lab σ) < 1101739) := by
    obtain ⟨tag,W,U,P,F,G,hw,ht,hreg,hany,ts,hfree,freeval⟩ := price11
    have reg := upper 11 σ W F G hw hfree
    rw [freeval] at reg
    constructor
    · omega
    · intro missing
      have h := odd_missing_bound 11 (5,5) (fun v => tag v=true) W U P hw ht hreg hany
        (by decide +kernel) σ opt (missing (5,5) (by decide +kernel))
      rw [ts] at h
      omega

  have priced12 (σ : Equiv.Perm (Cell 12))
      (opt : ∀ ρ : Equiv.Perm (Cell 12), rawGrid 12 (lab ρ) ≤ rawGrid 12 (lab σ)) :
      valuation 12 (lab σ) ≤ 1940285 ∧
      ((∀ p, radius 12 p ≤ 2 → ¬isolated σ p) → valuation 12 (lab σ) < 1936342) := by
    obtain ⟨tag,W,U,P,F,G,K,r,m,hw,ht,inv,geo,hreg,hany,ts,hfree,freeval⟩ := price12
    have reg := upper 12 σ W F G hw hfree
    rw [freeval] at reg
    constructor
    · omega
    · intro missing
      have h := even_missing_bound 12 (fun v => tag v=true) (fun s => K s=true) r m inv
        W U P hw ht hreg hany geo σ opt missing
      rw [ts] at h
      omega

  have priced13 (σ : Equiv.Perm (Cell 13))
      (opt : ∀ ρ : Equiv.Perm (Cell 13), rawGrid 13 (lab ρ) ≤ rawGrid 13 (lab σ)) :
      valuation 13 (lab σ) ≤ 3221808 ∧
      ((∀ p, radius 13 p ≤ 2 → ¬isolated σ p) → valuation 13 (lab σ) < 3216080) := by
    obtain ⟨tag,W,U,P,F,G,hw,ht,hreg,hany,ts,hfree,freeval⟩ := price13
    have reg := upper 13 σ W F G hw hfree
    rw [freeval] at reg
    constructor
    · omega
    · intro missing
      have h := odd_missing_bound 13 (6,6) (fun v => tag v=true) W U P hw ht hreg hany
        (by decide +kernel) σ opt (missing (6,6) (by decide +kernel))
      rw [ts] at h
      omega

  intro n hn9 hn13
  have ns : n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
  let low (k : ℕ) := ([298864,593378,1101739,1936342,3216080] : List ℕ).getD (k-9) 0
  let up (k : ℕ) := ([299686,594789,1104084,1940285,3221808] : List ℕ).getD (k-9) 0
  obtain ⟨σ,best⟩ := best_raw n
  have estimates : valuation n (lab σ) ≤ up n ∧
      ((∀ p, radius n p ≤ 2 → ¬isolated σ p) → valuation n (lab σ) < low n) := by
    rcases ns with rfl|rfl|rfl|rfl|rfl
    · exact priced9 σ best
    · exact priced10 σ best
    · exact priced11 σ best
    · exact priced12 σ best
    · exact priced13 σ best

  have mono (a b : Equiv.Perm (Cell n)) (h : rawGrid n (lab a) ≤ rawGrid n (lab b)) :
      valuation n (lab a) ≤ valuation n (lab b) := Nat.div_le_div_right h
  have acquired : low n ≤ OMA.S_oeis_a261177.a n := by
    rcases ns with rfl|rfl|rfl|rfl|rfl
    · exact OMA.R_oeis_a261177_R1.lower_9
    · exact OMA.R_oeis_a261177_R1.lower_10
    · exact OMA.R_oeis_a261177_R1.lower_11
    · exact OMA.R_oeis_a261177_R1.lower_12
    · exact OMA.R_oeis_a261177_R1.lower_13
  have limit : OMA.S_oeis_a261177.a n ≤ valuation n (lab σ) := by
    apply Finset.sup_le
    intro θ _
    exact mono θ σ (best θ)
  have exi : ∃ p, radius n p ≤ 2 ∧ isolated σ p := by
    by_contra! no
    exact (not_lt_of_ge (acquired.trans limit)) (estimates.2 no)

  obtain ⟨p,inner,neu⟩ := exi
  let m : Fin n := ⟨n/2,by omega⟩
  let c : Cell n := (m,m)
  have orbit : ∀ s : Cell n, radius n s ≤ 2 → ∃ u v : Bool, flip u v c=s := by
    rcases ns with rfl|rfl|rfl|rfl|rfl
    · change ∀ s : Cell 9, radius 9 s ≤ 2 → ∃ u v : Bool, flip u v (4,4)=s
      decide +kernel
    · change ∀ s : Cell 10, radius 10 s ≤ 2 → ∃ u v : Bool, flip u v (5,5)=s
      decide +kernel
    · change ∀ s : Cell 11, radius 11 s ≤ 2 → ∃ u v : Bool, flip u v (5,5)=s
      decide +kernel
    · change ∀ s : Cell 12, radius 12 s ≤ 2 → ∃ u v : Bool, flip u v (6,6)=s
      decide +kernel
    · change ∀ s : Cell 13, radius 13 s ≤ 2 → ∃ u v : Bool, flip u v (6,6)=s
      decide +kernel
  obtain ⟨θ,one,raw⟩ := place_center (by omega : 0<n) c orbit σ inner neu
  let priority (s : Cell n) : ℤ := (finProdFinEquiv s).val
  obtain ⟨ρ,one',raw',asc⟩ := sort_twins_fixed θ c one priority
  have rel : rawGrid n (lab ρ) = rawGrid n (lab σ) := raw'.trans raw
  have best' (t) : rawGrid n (lab t) ≤ rawGrid n (lab ρ) := rel ▸ best t
  have su : valuation n (lab ρ) ≤ up n := (mono ρ σ rel.le).trans estimates.1
  have c0 (q : Cell n) (hx : q.1.val=n/2) (hy : q.2.val=n/2) : lab ρ q=1 := by
    have eq : q=c := Prod.ext (Fin.ext hx) (Fin.ext hy)
    simpa [eq] using one'
  have sort (a b : Cell n) (a1 : lab ρ a ≠ 1) (b1 : lab ρ b ≠ 1)
      (tw : ∀ j, j ≠ a → j ≠ b → Nat.gcd (lab ρ a) (lab ρ j)=Nat.gcd (lab ρ b) (lab ρ j))
      (less : (finProdFinEquiv a).val < (finProdFinEquiv b).val) : lab ρ a < lab ρ b := by
    exact asc a b (fun e => a1 (e ▸ one')) (fun e => b1 (e ▸ one'))
      (Int.ofNat_lt.mpr less) tw
  have support (a : Cell n) (na : ¬∀ j, a ≠ j → Nat.gcd (lab ρ a) (lab ρ j)=1) :
      ∃ x y : ℤ, ∀ b : Cell n, (∀ j, b ≠ j → Nat.gcd (lab ρ b) (lab ρ j)=1) →
        0 < x*((b.1.val:ℤ)-(a.1.val:ℤ))+y*((b.2.val:ℤ)-(a.2.val:ℤ)) := by
    obtain ⟨x,y,line⟩ := supports_neutrals ρ a best' (fun e => na ((viable ρ a).1 e))
    exact ⟨x,y,fun b h => line b ((viable ρ b).2 h)⟩
  exact ⟨ρ,(fun θ => mono θ ρ (best' θ)),su,c0,sort,support⟩

/-- Certified upper bound for every layout, not just the normalized representative. -/
theorem certified_upper (n : ℕ) (h : 9 ≤ n) (k : n ≤ 13)
    (σ : Equiv.Perm (Fin n × Fin n)) :
    OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (σ p)).val+1) ≤
      ([299686,594789,1104084,1940285,3221808]:List ℕ).getD (n-9) 0 := by
  obtain ⟨ρ,maximal,bound,_⟩ := certified_maximizer n h k
  exact (maximal σ).trans bound
def H1 : Prop := ∀ n : ℕ, (n=9 ∨ n=11 ∨ n=13) → ∀ σ : Equiv.Perm (Fin n × Fin n),
  let b := fun p => (finProdFinEquiv (σ p)).val + 1
  let quiet := fun (p : Fin n × Fin n) => ∀ q, p ≠ q → Nat.gcd (b p) (b q)=1
  (∀ p : Fin n × Fin n, p.1.val=n/2 → p.2.val=n/2 → b p=1) →
  (∀ p q, b p ≠ 1 → b q ≠ 1 →
    (∀ j, j ≠ p → j ≠ q → Nat.gcd (b p) (b j)=Nat.gcd (b q) (b j)) →
    (finProdFinEquiv p).val < (finProdFinEquiv q).val → b p < b q) →
  (∀ p, ¬quiet p → ∃ x y : ℤ, ∀ q, quiet q →
    0 < x*((q.1.val:ℤ)-(p.1.val:ℤ))+y*((q.2.val:ℤ)-(p.2.val:ℤ))) →
  OMA.S_oeis_a261177.val n b ≤ ([299686,594789,1104084,1940285,3221808] : List ℕ).getD (n-9) 0 →
  OMA.S_oeis_a261177.val n b ≤ ([298864,593378,1101739,1936342,3216080] : List ℕ).getD (n-9) 0

def H2 : Prop := ∀ n : ℕ, (n=10 ∨ n=12) → ∀ σ : Equiv.Perm (Fin n × Fin n),
  let b := fun p => (finProdFinEquiv (σ p)).val + 1
  let quiet := fun (p : Fin n × Fin n) => ∀ q, p ≠ q → Nat.gcd (b p) (b q)=1
  (∀ p : Fin n × Fin n, p.1.val=n/2 → p.2.val=n/2 → b p=1) →
  (∀ p q, b p ≠ 1 → b q ≠ 1 →
    (∀ j, j ≠ p → j ≠ q → Nat.gcd (b p) (b j)=Nat.gcd (b q) (b j)) →
    (finProdFinEquiv p).val < (finProdFinEquiv q).val → b p < b q) →
  (∀ p, ¬quiet p → ∃ x y : ℤ, ∀ q, quiet q →
    0 < x*((q.1.val:ℤ)-(p.1.val:ℤ))+y*((q.2.val:ℤ)-(p.2.val:ℤ))) →
  OMA.S_oeis_a261177.val n b ≤ ([299686,594789,1104084,1940285,3221808] : List ℕ).getD (n-9) 0 →
  OMA.S_oeis_a261177.val n b ≤ ([298864,593378,1101739,1936342,3216080] : List ℕ).getD (n-9) 0

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1.H4 := by
  intro ho he n h k σ
  obtain ⟨ρ,maximal,cap,center,sorted,support⟩ := certified_maximizer n h k
  have side : (n=9 ∨ n=11 ∨ n=13) ∨ (n=10 ∨ n=12) := by omega
  have bound : OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (ρ p)).val+1) ≤
      ([298864,593378,1101739,1936342,3216080]:List ℕ).getD (n-9) 0 := by
    rcases side with a|b
    · exact ho n a ρ center sorted support cap
    · exact he n b ρ center sorted support cap
  have eq :
      ([0,0,10,180,1392,6149,21350,57192,137617,298864,593378,1101739,1936342,3216080]:List ℕ).getD n 0 =
      ([298864,593378,1101739,1936342,3216080]:List ℕ).getD (n-9) 0 := by
    have ns : n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
    rcases ns with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  exact (maximal σ).trans bound
end OMA.R_oeis_a261177_R1_H1_R1_H4_R1
