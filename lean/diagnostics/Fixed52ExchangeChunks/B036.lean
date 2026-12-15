import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ExchangeRecordBinding
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ChunkDecoder

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.B036
open OAI.BFSSQuantum FCP.BFSSFixed52

/-! Literal block 36, pinned to the exact original six-character records. -/
private def textRecords (b : Fin 256) (s : String) : List (ℕ × ℤ) :=
  (blockRecords s.toList).map fun r => (65536 * b.val + r.1, r.2)

private theorem textRecords_append (b : Fin 256) (s t : String)
    (h : s.toList.length % 6 = 0) :
    textRecords b (s ++ t) = textRecords b s ++ textRecords b t := by
  unfold textRecords
  rw [String.toList_append, blockRecords_append_aligned _ _ h, List.map_append]

private def src0 : List (ℕ × ℤ) := [(2359314, -42), (2359332, -42), (2372184, -18), (2372400, -39)]
private def dst0 : List (ℕ × ℤ) := [(2359332, -42), (2359314, -42), (2380392, -18), (2380464, 39)]

private theorem decode0 : textRecords 36 "00125600245632586e333059" = src0 := by
  decide +kernel

private theorem transform0 : src0.map exchangeRecord = dst0 := by
  decide +kernel

private def src1 : List (ℕ × ℤ) := [(2372760, -6), (2372904, -15), (2373744, -39), (2373800, -15)]
private def dst1 : List (ℕ × ℤ) := [(2382120, -6), (2381976, -15), (2380912, 39), (2381080, -15)]

private theorem decode1 : textRecords 36 "34987a35287138705938a871" = src1 := by
  decide +kernel

private theorem transform1 : src1.map exchangeRecord = dst1 := by
  decide +kernel

private def src2 : List (ℕ × ℤ) := [(2373912, 24), (2380392, -18), (2380464, 39), (2380912, 39)]
private def dst2 : List (ℕ × ℤ) := [(2380968, 24), (2372184, -18), (2372400, -39), (2373744, -39)]

private theorem decode2 : textRecords 36 "39189852686e52b0a75470a7" = src2 := by
  decide +kernel

private theorem transform2 : src2.map exchangeRecord = dst2 := by
  decide +kernel

private def src3 : List (ℕ × ℤ) := [(2380968, 24), (2381080, -15), (2381976, -15), (2382120, -6)]
private def dst3 : List (ℕ × ℤ) := [(2373912, 24), (2373800, -15), (2372904, -15), (2372760, -6)]

private theorem decode3 : textRecords 36 "54a89855187158987159287a" = src3 := by
  decide +kernel

private theorem transform3 : src3.map exchangeRecord = dst3 := by
  decide +kernel

private def src4 : List (ℕ × ℤ) := [(2384496, -48), (2384552, -24), (2384664, 24), (2385000, -24)]
private def dst4 : List (ℕ × ℤ) := [(2384496, -48), (2384664, 24), (2384552, -24), (2386008, 24)]

private theorem decode4 : textRecords 36 "62705062a868631898646868" = src4 := by
  decide +kernel

private theorem transform4 : src4.map exchangeRecord = dst4 := by
  decide +kernel

private def src5 : List (ℕ × ℤ) := [(2385072, 24), (2386008, 24), (2386224, 24), (2396745, 20)]
private def dst5 : List (ℕ × ℤ) := [(2386224, 24), (2385000, -24), (2385072, 24), (2396745, 20)]

private theorem decode5 : textRecords 36 "64b098685898693098924994" = src5 := by
  decide +kernel

private theorem transform5 : src5.map exchangeRecord = dst5 := by
  decide +kernel

private def src6 : List (ℕ × ℤ) := [(2396754, -10), (2396772, -10), (2396810, -10), (2396817, -10)]
private def dst6 : List (ℕ × ℤ) := [(2396772, -10), (2396754, -10), (2396940, -10), (2396961, -10)]

private theorem decode6 : textRecords 36 "925276926476928a76929176" = src6 := by
  decide +kernel

private theorem transform6 : src6.map exchangeRecord = dst6 := by
  decide +kernel

private def src7 : List (ℕ × ℤ) := [(2396940, -10), (2396961, -10), (2397258, -10), (2397265, -10)]
private def dst7 : List (ℕ × ℤ) := [(2396810, -10), (2396817, -10), (2398284, -10), (2398305, -10)]

private theorem decode7 : textRecords 36 "930c76932176944a76945176" = src7 := by
  decide +kernel

private theorem transform7 : src7.map exchangeRecord = dst7 := by
  decide +kernel

private def src8 : List (ℕ × ℤ) := [(2397321, -10), (2397330, -24), (2397348, -8), (2397460, -8)]
private def dst8 : List (ℕ × ℤ) := [(2398473, -10), (2398500, -24), (2398482, -8), (2398370, -8)]

private theorem decode8 : textRecords 36 "94897694926894a478951478" = src8 := by
  decide +kernel

private theorem transform8 : src8.map exchangeRecord = dst8 := by
  decide +kernel

private def src9 : List (ℕ × ℤ) := [(2397474, -8), (2398284, -10), (2398305, -10), (2398356, -8)]
private def dst9 : List (ℕ × ℤ) := [(2398356, -8), (2397258, -10), (2397265, -10), (2397474, -8)]

private theorem decode9 : textRecords 36 "952278984c76986176989478" = src9 := by
  decide +kernel

private theorem transform9 : src9.map exchangeRecord = dst9 := by
  decide +kernel

private def src10 : List (ℕ × ℤ) := [(2398370, -8), (2398473, -10), (2398482, -8), (2398500, -24)]
private def dst10 : List (ℕ × ℤ) := [(2397460, -8), (2397321, -10), (2397348, -8), (2397330, -24)]

private theorem decode10 : textRecords 36 "98a278990976991278992468" = src10 := by
  decide +kernel

private theorem transform10 : src10.map exchangeRecord = dst10 := by
  decide +kernel

private def src11 : List (ℕ × ℤ) := [(2400842, 26), (2400849, 8), (2400905, 8), (2400932, 13)]
private def dst11 : List (ℕ × ℤ) := [(2409036, 26), (2409057, 8), (2409225, 8), (2409234, 13)]

private theorem decode11 : textRecords 36 "a24a9aa25188a28988a2a48d" = src11 := by
  decide +kernel

private theorem transform11 : src11.map exchangeRecord = dst11 := by
  decide +kernel

private def src12 : List (ℕ × ℤ) := [(2401044, 13), (2401058, -26), (2401353, 8), (2401380, 13)]
private def dst12 : List (ℕ × ℤ) := [(2409122, 13), (2409108, -26), (2410569, 8), (2410578, 13)]

private theorem decode12 : textRecords 36 "a3148da32266a44988a4648d" = src12 := by
  decide +kernel

private theorem transform12 : src12.map exchangeRecord = dst12 := by
  decide +kernel

private def src13 : List (ℕ × ℤ) := [(2401425, -6), (2401548, 13), (2401569, -2), (2402388, 13)]
private def dst13 : List (ℕ × ℤ) := [(2410785, -6), (2410634, 13), (2410641, -2), (2409570, 13)]

private theorem decode13 : textRecords 36 "a4917aa50c8da5217ea8548d" = src13 := by
  decide +kernel

private theorem transform13 : src13.map exchangeRecord = dst13 := by
  decide +kernel

private def src14 : List (ℕ × ℤ) := [(2402402, -26), (2402444, 13), (2402465, -2), (2402570, -26)]
private def dst14 : List (ℕ × ℤ) := [(2409556, -26), (2409738, 13), (2409745, -2), (2409612, -26)]

private theorem decode14 : textRecords 36 "a86266a88c8da8a17ea90a66" = src14 := by
  decide +kernel

private theorem transform14 : src14.map exchangeRecord = dst14 := by
  decide +kernel

private def src15 : List (ℕ × ℤ) := [(2402577, -2), (2409036, 26), (2409057, 8), (2409108, -26)]
private def dst15 : List (ℕ × ℤ) := [(2409633, -2), (2400842, 26), (2400849, 8), (2401058, -26)]

private theorem decode15 : textRecords 36 "a9117ec24c9ac26188c29466" = src15 := by
  decide +kernel

private theorem transform15 : src15.map exchangeRecord = dst15 := by
  decide +kernel

private def src16 : List (ℕ × ℤ) := [(2409122, 13), (2409225, 8), (2409234, 13), (2409556, -26)]
private def dst16 : List (ℕ × ℤ) := [(2401044, 13), (2400905, 8), (2400932, 13), (2402402, -26)]

private theorem decode16 : textRecords 36 "c2a28dc30988c3128dc45466" = src16 := by
  decide +kernel

private theorem transform16 : src16.map exchangeRecord = dst16 := by
  decide +kernel

private def src17 : List (ℕ × ℤ) := [(2409570, 13), (2409612, -26), (2409633, -2), (2409738, 13)]
private def dst17 : List (ℕ × ℤ) := [(2402388, 13), (2402570, -26), (2402577, -2), (2402444, 13)]

private theorem decode17 : textRecords 36 "c4628dc48c66c4a17ec50a8d" = src17 := by
  decide +kernel

private theorem transform17 : src17.map exchangeRecord = dst17 := by
  decide +kernel

private def src18 : List (ℕ × ℤ) := [(2409745, -2), (2410569, 8), (2410578, 13), (2410634, 13)]
private def dst18 : List (ℕ × ℤ) := [(2402465, -2), (2401353, 8), (2401380, 13), (2401548, 13)]

private theorem decode18 : textRecords 36 "c5117ec84988c8528dc88a8d" = src18 := by
  decide +kernel

private theorem transform18 : src18.map exchangeRecord = dst18 := by
  decide +kernel

private def src19 : List (ℕ × ℤ) := [(2410641, -2), (2410785, -6), (2422512, 24), (2422680, 24)]
private def dst19 : List (ℕ × ℤ) := [(2401569, -2), (2401425, -6), (2423664, 24), (2423720, 24)]

private theorem decode19 : textRecords 36 "c8917ec9217af6f098f79898" = src19 := by
  decide +kernel

private theorem transform19 : src19.map exchangeRecord = dst19 := by
  decide +kernel

private def src20 : List (ℕ × ℤ) := [(2423664, 24), (2423720, 24), (2424024, 24), (2424168, 24)]
private def dst20 : List (ℕ × ℤ) := [(2422512, 24), (2422680, 24), (2424168, 24), (2424024, 24)]

private theorem decode20 : textRecords 36 "fb7098fba898fcd898fd6898" = src20 := by
  decide +kernel

private theorem transform20 : src20.map exchangeRecord = dst20 := by
  decide +kernel

private def src21 : List (ℕ × ℤ) := [(2424240, -48)]
private def dst21 : List (ℕ × ℤ) := [(2424240, -48)]

private theorem decode21 : textRecords 36 "fdb050" = src21 := by
  decide +kernel

private theorem transform21 : src21.map exchangeRecord = dst21 := by
  decide +kernel

private theorem decodeTail22 : textRecords 36 "" = [] := rfl
private theorem mapTail22 : ([] : List (ℕ × ℤ)).map exchangeRecord = [] := rfl

private theorem decodeTail21 :
    textRecords 36 ("fdb050" ++ "") = (src21 ++ []) := by
  exact (textRecords_append 36 "fdb050" "" (by decide +kernel)).trans
    (congrArg₂ List.append decode21 decodeTail22)

private theorem mapTail21 :
    ((src21 ++ [])).map exchangeRecord = (dst21 ++ []) := by
  rw [List.map_append, transform21, mapTail22]

private theorem decodeTail20 :
    textRecords 36 ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")) = (src20 ++ (src21 ++ [])) := by
  exact (textRecords_append 36 "fb7098fba898fcd898fd6898" ("fdb050" ++ "") (by decide +kernel)).trans
    (congrArg₂ List.append decode20 decodeTail21)

private theorem mapTail20 :
    ((src20 ++ (src21 ++ []))).map exchangeRecord = (dst20 ++ (dst21 ++ [])) := by
  rw [List.map_append, transform20, mapTail21]

private theorem decodeTail19 :
    textRecords 36 ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))) = (src19 ++ (src20 ++ (src21 ++ []))) := by
  exact (textRecords_append 36 "c8917ec9217af6f098f79898" ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")) (by decide +kernel)).trans
    (congrArg₂ List.append decode19 decodeTail20)

private theorem mapTail19 :
    ((src19 ++ (src20 ++ (src21 ++ [])))).map exchangeRecord = (dst19 ++ (dst20 ++ (dst21 ++ []))) := by
  rw [List.map_append, transform19, mapTail20]

private theorem decodeTail18 :
    textRecords 36 ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))) = (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))) := by
  exact (textRecords_append 36 "c5117ec84988c8528dc88a8d" ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))) (by decide +kernel)).trans
    (congrArg₂ List.append decode18 decodeTail19)

private theorem mapTail18 :
    ((src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))).map exchangeRecord = (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))) := by
  rw [List.map_append, transform18, mapTail19]

private theorem decodeTail17 :
    textRecords 36 ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))) = (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))) := by
  exact (textRecords_append 36 "c4628dc48c66c4a17ec50a8d" ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))) (by decide +kernel)).trans
    (congrArg₂ List.append decode17 decodeTail18)

private theorem mapTail17 :
    ((src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))).map exchangeRecord = (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ []))))) := by
  rw [List.map_append, transform17, mapTail18]

private theorem decodeTail16 :
    textRecords 36 ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))) = (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))) := by
  exact (textRecords_append 36 "c2a28dc30988c3128dc45466" ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode16 decodeTail17)

private theorem mapTail16 :
    ((src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))).map exchangeRecord = (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))))) := by
  rw [List.map_append, transform16, mapTail17]

private theorem decodeTail15 :
    textRecords 36 ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))) = (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))) := by
  exact (textRecords_append 36 "a9117ec24c9ac26188c29466" ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode15 decodeTail16)

private theorem mapTail15 :
    ((src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))).map exchangeRecord = (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ []))))))) := by
  rw [List.map_append, transform15, mapTail16]

private theorem decodeTail14 :
    textRecords 36 ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))) = (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))) := by
  exact (textRecords_append 36 "a86266a88c8da8a17ea90a66" ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode14 decodeTail15)

private theorem mapTail14 :
    ((src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))).map exchangeRecord = (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))))))) := by
  rw [List.map_append, transform14, mapTail15]

private theorem decodeTail13 :
    textRecords 36 ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))) = (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))) := by
  exact (textRecords_append 36 "a4917aa50c8da5217ea8548d" ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode13 decodeTail14)

private theorem mapTail13 :
    ((src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))).map exchangeRecord = (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ []))))))))) := by
  rw [List.map_append, transform13, mapTail14]

private theorem decodeTail12 :
    textRecords 36 ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))) = (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))) := by
  exact (textRecords_append 36 "a3148da32266a44988a4648d" ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode12 decodeTail13)

private theorem mapTail12 :
    ((src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))).map exchangeRecord = (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))))))))) := by
  rw [List.map_append, transform12, mapTail13]

private theorem decodeTail11 :
    textRecords 36 ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))) = (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))) := by
  exact (textRecords_append 36 "a24a9aa25188a28988a2a48d" ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode11 decodeTail12)

private theorem mapTail11 :
    ((src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))).map exchangeRecord = (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ []))))))))))) := by
  rw [List.map_append, transform11, mapTail12]

private theorem decodeTail10 :
    textRecords 36 ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))) = (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))) := by
  exact (textRecords_append 36 "98a278990976991278992468" ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode10 decodeTail11)

private theorem mapTail10 :
    ((src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))).map exchangeRecord = (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))))))))))) := by
  rw [List.map_append, transform10, mapTail11]

private theorem decodeTail9 :
    textRecords 36 ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))))) = (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))) := by
  exact (textRecords_append 36 "952278984c76986176989478" ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode9 decodeTail10)

private theorem mapTail9 :
    ((src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))).map exchangeRecord = (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ []))))))))))))) := by
  rw [List.map_append, transform9, mapTail10]

private theorem decodeTail8 :
    textRecords 36 ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))))) = (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))) := by
  exact (textRecords_append 36 "94897694926894a478951478" ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode8 decodeTail9)

private theorem mapTail8 :
    ((src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))))).map exchangeRecord = (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))))))))))))) := by
  rw [List.map_append, transform8, mapTail9]

private theorem decodeTail7 :
    textRecords 36 ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))))))) = (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))))) := by
  exact (textRecords_append 36 "930c76932176944a76945176" ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode7 decodeTail8)

private theorem mapTail7 :
    ((src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))))).map exchangeRecord = (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ []))))))))))))))) := by
  rw [List.map_append, transform7, mapTail8]

private theorem decodeTail6 :
    textRecords 36 ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))))))) = (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))))) := by
  exact (textRecords_append 36 "925276926476928a76929176" ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode6 decodeTail7)

private theorem mapTail6 :
    ((src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))))))).map exchangeRecord = (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))))))))))))))) := by
  rw [List.map_append, transform6, mapTail7]

private theorem decodeTail5 :
    textRecords 36 ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))))))))) = (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))))))) := by
  exact (textRecords_append 36 "64b098685898693098924994" ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode5 decodeTail6)

private theorem mapTail5 :
    ((src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))))))).map exchangeRecord = (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ []))))))))))))))))) := by
  rw [List.map_append, transform5, mapTail6]

private theorem decodeTail4 :
    textRecords 36 ("62705062a868631898646868" ++ ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))))))))) = (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))))))) := by
  exact (textRecords_append 36 "62705062a868631898646868" ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode4 decodeTail5)

private theorem mapTail4 :
    ((src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))))))))).map exchangeRecord = (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))))))))))))))))) := by
  rw [List.map_append, transform4, mapTail5]

private theorem decodeTail3 :
    textRecords 36 ("54a89855187158987159287a" ++ ("62705062a868631898646868" ++ ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))))))))))) = (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))))))))) := by
  exact (textRecords_append 36 "54a89855187158987159287a" ("62705062a868631898646868" ++ ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode3 decodeTail4)

private theorem mapTail3 :
    ((src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))))))))).map exchangeRecord = (dst3 ++ (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ []))))))))))))))))))) := by
  rw [List.map_append, transform3, mapTail4]

private theorem decodeTail2 :
    textRecords 36 ("39189852686e52b0a75470a7" ++ ("54a89855187158987159287a" ++ ("62705062a868631898646868" ++ ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))))))))))) = (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))))))))) := by
  exact (textRecords_append 36 "39189852686e52b0a75470a7" ("54a89855187158987159287a" ++ ("62705062a868631898646868" ++ ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode2 decodeTail3)

private theorem mapTail2 :
    ((src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))))))))))).map exchangeRecord = (dst2 ++ (dst3 ++ (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))))))))))))))))))) := by
  rw [List.map_append, transform2, mapTail3]

private theorem decodeTail1 :
    textRecords 36 ("34987a35287138705938a871" ++ ("39189852686e52b0a75470a7" ++ ("54a89855187158987159287a" ++ ("62705062a868631898646868" ++ ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))))))))))))) = (src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))))))))))) := by
  exact (textRecords_append 36 "34987a35287138705938a871" ("39189852686e52b0a75470a7" ++ ("54a89855187158987159287a" ++ ("62705062a868631898646868" ++ ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode1 decodeTail2)

private theorem mapTail1 :
    ((src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))))))))))).map exchangeRecord = (dst1 ++ (dst2 ++ (dst3 ++ (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ []))))))))))))))))))))) := by
  rw [List.map_append, transform1, mapTail2]

private theorem decodeTail0 :
    textRecords 36 ("00125600245632586e333059" ++ ("34987a35287138705938a871" ++ ("39189852686e52b0a75470a7" ++ ("54a89855187158987159287a" ++ ("62705062a868631898646868" ++ ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))))))))))))) = (src0 ++ (src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))))))))))) := by
  exact (textRecords_append 36 "00125600245632586e333059" ("34987a35287138705938a871" ++ ("39189852686e52b0a75470a7" ++ ("54a89855187158987159287a" ++ ("62705062a868631898646868" ++ ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ ""))))))))))))))))))))) (by decide +kernel)).trans
    (congrArg₂ List.append decode0 decodeTail1)

private theorem mapTail0 :
    ((src0 ++ (src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))))))))))))).map exchangeRecord = (dst0 ++ (dst1 ++ (dst2 ++ (dst3 ++ (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))))))))))))))))))))) := by
  rw [List.map_append, transform0, mapTail1]

def records : List (ℕ × ℤ) := [(2359314, -42), (2359332, -42), (2372184, -18), (2372400, -39), (2372760, -6), (2372904, -15), (2373744, -39), (2373800, -15), (2373912, 24), (2380392, -18), (2380464, 39), (2380912, 39), (2380968, 24), (2381080, -15), (2381976, -15), (2382120, -6), (2384496, -48), (2384552, -24), (2384664, 24), (2385000, -24), (2385072, 24), (2386008, 24), (2386224, 24), (2396745, 20), (2396754, -10), (2396772, -10), (2396810, -10), (2396817, -10), (2396940, -10), (2396961, -10), (2397258, -10), (2397265, -10), (2397321, -10), (2397330, -24), (2397348, -8), (2397460, -8), (2397474, -8), (2398284, -10), (2398305, -10), (2398356, -8), (2398370, -8), (2398473, -10), (2398482, -8), (2398500, -24), (2400842, 26), (2400849, 8), (2400905, 8), (2400932, 13), (2401044, 13), (2401058, -26), (2401353, 8), (2401380, 13), (2401425, -6), (2401548, 13), (2401569, -2), (2402388, 13), (2402402, -26), (2402444, 13), (2402465, -2), (2402570, -26), (2402577, -2), (2409036, 26), (2409057, 8), (2409108, -26), (2409122, 13), (2409225, 8), (2409234, 13), (2409556, -26), (2409570, 13), (2409612, -26), (2409633, -2), (2409738, 13), (2409745, -2), (2410569, 8), (2410578, 13), (2410634, 13), (2410641, -2), (2410785, -6), (2422512, 24), (2422680, 24), (2423664, 24), (2423720, 24), (2424024, 24), (2424168, 24), (2424240, -48)]
def mapped : List (ℕ × ℤ) := [(2359332, -42), (2359314, -42), (2380392, -18), (2380464, 39), (2382120, -6), (2381976, -15), (2380912, 39), (2381080, -15), (2380968, 24), (2372184, -18), (2372400, -39), (2373744, -39), (2373912, 24), (2373800, -15), (2372904, -15), (2372760, -6), (2384496, -48), (2384664, 24), (2384552, -24), (2386008, 24), (2386224, 24), (2385000, -24), (2385072, 24), (2396745, 20), (2396772, -10), (2396754, -10), (2396940, -10), (2396961, -10), (2396810, -10), (2396817, -10), (2398284, -10), (2398305, -10), (2398473, -10), (2398500, -24), (2398482, -8), (2398370, -8), (2398356, -8), (2397258, -10), (2397265, -10), (2397474, -8), (2397460, -8), (2397321, -10), (2397348, -8), (2397330, -24), (2409036, 26), (2409057, 8), (2409225, 8), (2409234, 13), (2409122, 13), (2409108, -26), (2410569, 8), (2410578, 13), (2410785, -6), (2410634, 13), (2410641, -2), (2409570, 13), (2409556, -26), (2409738, 13), (2409745, -2), (2409612, -26), (2409633, -2), (2400842, 26), (2400849, 8), (2401058, -26), (2401044, 13), (2400905, 8), (2400932, 13), (2402402, -26), (2402388, 13), (2402570, -26), (2402577, -2), (2402444, 13), (2402465, -2), (2401353, 8), (2401380, 13), (2401548, 13), (2401569, -2), (2401425, -6), (2423664, 24), (2423720, 24), (2422512, 24), (2422680, 24), (2424168, 24), (2424024, 24), (2424240, -48)]

theorem source_eq : colorSourceBlock 36 = records := by
  change textRecords 36 (seedBlocks[36]?.getD "") = records
  calc
    _ = textRecords 36 ("00125600245632586e333059" ++ ("34987a35287138705938a871" ++ ("39189852686e52b0a75470a7" ++ ("54a89855187158987159287a" ++ ("62705062a868631898646868" ++ ("64b098685898693098924994" ++ ("925276926476928a76929176" ++ ("930c76932176944a76945176" ++ ("94897694926894a478951478" ++ ("952278984c76986176989478" ++ ("98a278990976991278992468" ++ ("a24a9aa25188a28988a2a48d" ++ ("a3148da32266a44988a4648d" ++ ("a4917aa50c8da5217ea8548d" ++ ("a86266a88c8da8a17ea90a66" ++ ("a9117ec24c9ac26188c29466" ++ ("c2a28dc30988c3128dc45466" ++ ("c4628dc48c66c4a17ec50a8d" ++ ("c5117ec84988c8528dc88a8d" ++ ("c8917ec9217af6f098f79898" ++ ("fb7098fba898fcd898fd6898" ++ ("fdb050" ++ "")))))))))))))))))))))) :=
      congrArg (textRecords 36) (by decide +kernel)
    _ = (src0 ++ (src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ [])))))))))))))))))))))) := decodeTail0
    _ = _ := rfl

#print axioms source_eq

theorem map_eq : records.map exchangeRecord = mapped := by
  calc
    _ = ((src0 ++ (src1 ++ (src2 ++ (src3 ++ (src4 ++ (src5 ++ (src6 ++ (src7 ++ (src8 ++ (src9 ++ (src10 ++ (src11 ++ (src12 ++ (src13 ++ (src14 ++ (src15 ++ (src16 ++ (src17 ++ (src18 ++ (src19 ++ (src20 ++ (src21 ++ []))))))))))))))))))))))).map exchangeRecord := rfl
    _ = (dst0 ++ (dst1 ++ (dst2 ++ (dst3 ++ (dst4 ++ (dst5 ++ (dst6 ++ (dst7 ++ (dst8 ++ (dst9 ++ (dst10 ++ (dst11 ++ (dst12 ++ (dst13 ++ (dst14 ++ (dst15 ++ (dst16 ++ (dst17 ++ (dst18 ++ (dst19 ++ (dst20 ++ (dst21 ++ [])))))))))))))))))))))) := mapTail0
    _ = _ := rfl

#print axioms map_eq

private theorem bounded_check : (records.all fun r => decide (r.1 < 2 ^ 24)) = true := by
  decide +kernel

theorem source_bounded : ∀ r ∈ records, r.1 < 2 ^ 24 :=
  fun r hr => of_decide_eq_true ((List.all_eq_true.mp bounded_check) r hr)

#print axioms source_bounded

end FCP.BFSSFixed52ExchangeChunks.B036
