import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1

/-! Verify the remaining two-block extensions of the outside-star prefixes. -/

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4132 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(1363153176582,[(10,0xc802ca02302132808c802c841b100d210bc4034420702131081940444206420d1081c802c242e2103090b)]),(864275667720,[(12,0xe0024a002a0052800e0024842ea005210ba4034842f80112084c80148213020b2084a80148212900d208494004441e41091107)]),(172123333899,[(8,0xc405cc00702053001c405c820682152081d00344233400d09049800c241241030904)]),(6398383522446,[(2,0xe0014c00340131104)]),(6234703939747,[(1,0x310191101)])] [(0,6,[(8,0x80002080000)]),(0,6,[(8,0x80000082000)]),(0,6,[(7,0x2000082000)]),(0,6,[(7,0x0)]),(0,6,[(6,0x2)]),(0,6,[(6,0x82)]),(0,6,[(6,0x2082)]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(2,0,[])],finish [(1149484162179,[(18,0xe0004c02710013009c085cc02780012809c085ca02780012026c4004809b02172026a405c809b100111069404c441a40511106c400440ab0217102a9404c40aa6013090a90134242a2059090a)]),(5748363020294,[(10,0xc802ca022a0092808c802c841b10192106a8024841a420d102cc802c242f200b0822c084c208a420d0822)]),(1963787294856,[(6,0xe0034842e900d210bc801480aea005202ba080c80ae22150827)]),(174270809355,[(1,0x260030828)]),(5652801095055,[(3,0x340011101d0004242740010825)]),(4776099209881,[(1,0x3400d1023)])] [(0,6,[(9,0x2000002080000)]),(0,6,[(8,0x80002080000)]),(0,6,[(8,0x80000082000)]),(0,6,[(7,0x2000082000)]),(0,6,[(7,0x0)]),(0,6,[(6,0x2)]),(0,6,[(6,0x82)]),(0,6,[(6,0x2082)]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(2,0,[])],finish [(6310955501574,[(8,0xc802ca023200b202ac403480ab100d108194044420640551081c802c208a21030822)]),(3063298922632,[(13,0x3800d2800a8014a003800d208bc8014822ea005208ba4034822f800d202ba801480ae900d202ba043480ae500110229045c408a41170827)]),(4138907012624,[(1,0x260190822)]),(3625506877841,[(2,0xd0044423340110824)]),(4226343395993,[(1,0x380153008)]),(5089548980383,[(1,0x340051025)]),(2371380955299,[(2,0xc403cc007100f1028)]),(5779558123812,[(1,0x310092081)])] [(0,6,[(8,0x80002080000)]),(0,6,[(7,0x2000082000)]),(0,6,[(7,0x2000082000)]),(0,6,[(6,0x0)]),(0,6,[(6,0x2)]),(0,6,[(5,0x82)]),(0,6,[(5,0x2082)]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(2,0,[])],finish [(943359274115,[(9,0x380012103a802c840e88052103e0004821aa00b2086a2014821a4207140c90434503242071088)]),(1363153176582,[(8,0xe0044901702132405c802c841b08152106c084c501b08151081c084c4206480b1081)]),(4162810550408,[(3,0x320012084c082c82124109110a)]),(6221584762123,[(6,0xc2004c00702053001c8024900308012088a08248223400d108c)]),(2525995250065,[(2,0xd0044440e48111103)]),(3676587582105,[(1,0x2a009240c)]),(2807801357339,[(1,0x380013002)]),(5330236064166,[(2,0xd0014501f08111102)])] [(0,6,[(8,0x80000082000)]),(0,6,[(7,0x2000082000)]),(0,6,[(7,0x2000082000)]),(0,6,[(7,0x0)]),(0,6,[(6,0x2)]),(0,6,[(6,0x82)]),(0,6,[(6,0x2082)]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(2,0,[])],finish [(5547530673283,[(9,0x380013009e0004821a88052086e000480a28805202890434501240511404901444232410d102c)]),(6291678470150,[(4,0xe00449016a0092405c20544222480b1088)]),(2373290100107,[(6,0xc2004c00720192400c8064822308012088c200440b24801102c)]),(5100882898319,[(2,0xa805c82174001108a)]),(3539148628633,[(3,0x308112021a8024808681172021)]),(3990037352607,[(2,0xc802c80a740131022)]),(5023698862768,[(1,0x340151403)])] [(0,6,[(7,0x2000082000)]),(0,6,[(7,0x2000082000)]),(0,6,[(6,0x80082000)]),(0,6,[(6,0x0)]),(0,6,[(6,0x2)]),(0,6,[(5,0x82)]),(0,6,[(5,0x2082)]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(2,0,[])],finish [(3451831060864,[(8,0xe004cc02380132108a802c842380132085a803c8216820320859042c440e4211108b)]),(1699239451779,[(11,0x302173009c8014821b02172086e000480a320052028c085c80a281052028c085c42324051108cc085c40aa410d102a)]),(4661689108486,[(2,0xc802c841a8209202a)]),(3625506877841,[(3,0x3401111039010c440f4011108c)]),(5875610837657,[(1,0x2a0092021)]),(1791014097055,[(2,0xd0014409642131022)])] [(0,6,[(7,0x2000082000)]),(0,6,[(7,0x2000082000)]),(0,6,[(6,0x80082000)]),(0,6,[(6,0x0)]),(0,6,[(6,0x2)]),(0,6,[(5,0x82)]),(0,6,[(5,0x2082)]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(2,0,[])],finish [(5547564215427,[(6,0xe0004821b10012086c085c821a900b2086a2014821a82192086)]),(2522104731784,[(6,0xe0014a003020b2800e0034900b020b2402e0014842e8815210b)]),(6771340576011,[(3,0x310172400a4024900308012088)]),(3039429987856,[(3,0x308052803c2014841290152104)]),(1241258283167,[(1,0x310112109)])] [(0,6,[(7,0x0)]),(0,6,[(6,0x2)]),(0,6,[(6,0x82)]),(0,6,[(6,0x2082)]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(2,0,[])],finish [(6647042301059,[(7,0x380012809c085ca02780012026c4004809b02172026a405c809a88052026)]),(813397362694,[(5,0x308152808c4034901702132405c4064841b08152106)]),(1416178962568,[(3,0x3800d210ba4034842e8815210b)]),(6771336414475,[(2,0xe0044900290092400)]),(3039429987856,[(2,0xc201480aa8217202a)])] [(0,6,[(7,0x0)]),(0,6,[(6,0x2)]),(0,6,[(6,0x82)]),(0,6,[(6,0x2082)]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(2,0,[])],finish [(943359274115,[(8,0xe0004821b10012086a402c821a88052086e000480a310012028a402c80a288052028)]),(3071860545672,[(3,0x380052800e0034900a8105202b)]),(3436069413529,[(3,0x3080f2801c2044821f080f2021)]),(1800064434601,[(1,0x310052407)]),(5318516253103,[(1,0x2900f2406)])] [(0,6,[(6,0x0)]),(0,6,[(6,0x2)]),(0,6,[(5,0x82)]),(0,6,[(5,0x2082)]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(2,0,[])],finish [(703051991424,[(7,0x380132108c402c842290132108e004c821710152085a404c8216820f2085)]),(6647041776771,[(8,0xe0004a00b02172802c085c821b80012028c400480a302172028a405c80a281052028)]),(3039395384848,[(1,0x28217202a)])] [(0,6,[(6,0x0)]),(0,6,[(6,0x2)]),(0,6,[(5,0x82)]),(0,6,[(5,0x2082)]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(2,0,[])],finish [(4448019045507,[(2,0xc4005100b02174402)]),(263641549190,[(11,0x3200b4802c2055200b02134802c802d100b200b4104c4035041308154104c802d020b100d4082c2055020b02134082)]),(6361833805960,[(1,0x3020b5002)]),(927809086105,[(1,0x308015004)]),(6189060608159,[(1,0x310115005)])] [(0,6,[(4,0x0)]),(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(666073180673,[(5,0x3020f5000c083d203320194406c4005101b020f4406)]),(263641549190,[(3,0x3200b4104c4035041308154104)]),(6363981287560,[(1,0x320054806)]),(4572317320459,[(1,0x308014804)]),(89350440216,[(2,0xc400d40330813500c)])] [(2,0,[]),(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(3562176432134,[(1,0x308155000)]),(6361833805960,[(3,0x320054806c202d201b2005440a)]),(4714403775026,[(1,0x3100b500b)]),(4182381206474,[(1,0x310074405)])] [(2,0,[]),(2,0,[]),(0,6,[(2,0x0)]),(0,6,[(2,0x0)]),(0,6,[(2,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(3012420618246,[(2,0xc4035400302135000)]),(6361157475080,[(2,0xc8015201b020b4806)])] [(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[(2,0x0)]),(0,6,[(2,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(4661688059910,[(2,0xc2055400302135000)])] [(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[(2,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],skip 1,skip 1,skip 1,skip 1,skip 1,skip 1,finish [] [],finish [] [],finish [] [],finish [] [],finish [] [],skip 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4132 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4132]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4132])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4132] tree4132 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4354 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(5571559823496,[(3,0x3020b4806c405d021b020b4086)]),(1536849184011,[(3,0x308014804c2005080f0801410b)]),(2461085707663,[(1,0x302134408)]),(2821806772383,[(3,0x31011420ac084d082b10114109)]),(1209773270048,[(1,0x310154406)]),(4478119772332,[(1,0x308154080)])] [(0,6,[(3,0x0)]),(0,6,[(2,0x0)]),(0,6,[(3,0x0)]),(0,6,[(2,0x0)]),(0,6,[(2,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(567288932865,[(4,0xc083d201b00854806c083d101300854404)]),(3657778605187,[(3,0x310014402c400504330083410c)]),(435441813894,[(4,0xc200d200b08034204c0815081308034104)]),(6192154302600,[(1,0x300854203)]),(123707034904,[(1,0x310034208)])] [(2,0,[]),(0,6,[(3,0x0)]),(0,6,[(4,0x0)]),(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(6121315637384,[(3,0x3080b4806c0245201b0091440a)]),(1357295889807,[(1,0x310134408)]),(5316062552219,[(1,0x300814208)]),(5143236595871,[(1,0x31011420a)]),(2500964916386,[(1,0x3080d4200)])] [(2,0,[]),(2,0,[]),(0,6,[(3,0x0)]),(0,6,[(2,0x0)]),(0,6,[(2,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(4757290232963,[(5,0x302174805c020d201710014402c085d100b00834402)]),(5703812145817,[(1,0x308014805)])] [(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(1242232789128,[(2,0xc082d201b00914806)])] [(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[(2,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],skip 1,skip 1,skip 1,skip 1,skip 1,skip 1,finish [] [],finish [] [],finish [] [],finish [] [],finish [] [],skip 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4354 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4354]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4354])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4354] tree4354 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4360 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(3589059128451,[(6,0xc020d201710014402c020d100b1001410cc020d043310014049)]),(57484691846,[(9,0x308154802c084d200b02134402c4065081308154204c0815081308154104c2055011302054044)]),(6123463118984,[(1,0x300914203)])] [(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[(4,0x0)]),(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(5573707305096,[(3,0x302074806c405d080f020b4203)]),(1156740416907,[(2,0xc2005201308014103)]),(4007273934223,[(1,0x302134408)]),(1495348070816,[(2,0xc4055100f10154106)]),(4466863640739,[(1,0x308014204)])] [(2,0,[]),(0,6,[(2,0x0)]),(0,6,[(3,0x0)]),(0,6,[(2,0x0)]),(0,6,[(2,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(6104798644230,[(2,0xc4065081308154204)]),(6226514040968,[(3,0x300854806c0215102b00854203)]),(5212983135259,[(1,0x310034403)]),(2397885701282,[(1,0x3080d4802)])] [(2,0,[]),(2,0,[]),(0,6,[(3,0x0)]),(0,6,[(2,0x0)]),(0,6,[(2,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(5925487795331,[(4,0xc020d202f10014402c085d100b00834402)]),(3924574081160,[(1,0x302074806)]),(4432999322891,[(1,0x308014805)])] [(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[(3,0x0)]),(0,6,[(3,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [(1482630635904,[(1,0x300834809)]),(4649987351617,[(1,0x302074804)])] [(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[(2,0x0)]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(2,0,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],skip 1,skip 1,skip 1,skip 1,skip 1,skip 1,finish [] [],finish [] [],finish [] [],finish [] [],finish [] [],skip 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4360 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4360]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4360])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4360] tree4360 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4610 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [],finish [] [],finish [] [],finish [] [],finish [] [],finish [] []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4610 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4610]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4610])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4610] tree4610 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4612 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 1,finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[])],finish [] [],finish [] [],finish [] [],finish [] [],finish [] []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4612 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4612]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4612])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4612] tree4612 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4616 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 1,skip 1,finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [],finish [] [],finish [] [],finish [] [],finish [] [],finish [] []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4616 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4616]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4616])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4616] tree4616 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 1,skip 1,skip 1,finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[])],finish [] [],finish [] [],finish [] [],finish [] [],finish [] []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4624]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4624])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4624] tree4624 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4640 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 1,skip 1,skip 1,skip 1,finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[]),(0,6,[])],finish [] [],finish [] [],finish [] [],finish [] [],finish [] [],finish [] []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4640 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4640]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4640])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4640] tree4640 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 1,skip 1,skip 1,skip 1,skip 1,finish [] [(0,6,[]),(0,6,[]),(0,6,[])],finish [] [(0,6,[]),(0,6,[]),(0,6,[])],finish [] [],finish [] [],finish [] [],finish [] [],finish [] []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4672]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4672])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4672] tree4672 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4736 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 1,skip 1,skip 1,skip 1,skip 1,skip 1,finish [] [(0,6,[]),(0,6,[]),(0,6,[])],finish [] [],finish [] [],finish [] [],finish [] [],finish [] []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4736 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4736]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4736])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4736] tree4736 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree4864 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 1,skip 1,skip 1,skip 1,skip 1,skip 1,skip 1,finish [] [],finish [] [],finish [] [],finish [] [],finish [] []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness4864 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4864]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 4864])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 4864] tree4864 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree6148 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness6148 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6148]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6148])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 6148] tree6148 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree6160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness6160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6160]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6160])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 6160] tree6160 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree6208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness6208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6208]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6208])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 6208] tree6208 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree6272 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness6272 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6272]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6272])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 6272] tree6272 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree6400 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness6400 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6400]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6400])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 6400] tree6400 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private def tree6656 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem witness6656 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6656]) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 6656])).mpr
    (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_checked 1 [140, 6656] tree6656 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro m hm
  change m ∈ ([4132, 4354, 4360, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness4132
  · exact witness4354
  · exact witness4360
  · exact witness4610
  · exact witness4612
  · exact witness4616
  · exact witness4624
  · exact witness4640
  · exact witness4672
  · exact witness4736
  · exact witness4864
  · exact witness6148
  · exact witness6160
  · exact witness6208
  · exact witness6272
  · exact witness6400
  · exact witness6656
