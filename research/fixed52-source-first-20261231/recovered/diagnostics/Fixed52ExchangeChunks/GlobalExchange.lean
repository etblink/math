import diagnostics.Fixed52ExchangeChunks.Shard0
import diagnostics.Fixed52ExchangeChunks.Shard1
import diagnostics.Fixed52ExchangeChunks.Shard2
import diagnostics.Fixed52ExchangeChunks.Shard3
import diagnostics.Fixed52ExchangeChunks.Shard4
import diagnostics.Fixed52ExchangeChunks.Shard5
import diagnostics.Fixed52ExchangeChunks.Shard6
import diagnostics.Fixed52ExchangeChunks.Shard7
import diagnostics.Fixed52ColorPartitionFull.GlobalAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.GlobalExchange
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor

private def Invariant (bs : List (Fin 256)) : Prop :=
  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)

private theorem append_invariant (bs cs : List (Fin 256))
    (hb : Invariant bs) (hc : Invariant cs) : Invariant (bs ++ cs) := by
  unfold Invariant exchangeGroupRecords at *
  intro m
  rw [List.flatMap_append, recordSum_append_color, recordSum_append_color, hb m, hc m, mul_add]

private theorem local0 : Invariant FCP.BFSSFixed52ExchangeChunks.Shard0.blocks := FCP.BFSSFixed52ExchangeChunks.Shard0.shard_exchange

private theorem local1 : Invariant FCP.BFSSFixed52ExchangeChunks.Shard1.blocks := FCP.BFSSFixed52ExchangeChunks.Shard1.shard_exchange

private theorem local2 : Invariant FCP.BFSSFixed52ExchangeChunks.Shard2.blocks := FCP.BFSSFixed52ExchangeChunks.Shard2.shard_exchange

private theorem local3 : Invariant FCP.BFSSFixed52ExchangeChunks.Shard3.blocks := FCP.BFSSFixed52ExchangeChunks.Shard3.shard_exchange

private theorem local4 : Invariant FCP.BFSSFixed52ExchangeChunks.Shard4.blocks := FCP.BFSSFixed52ExchangeChunks.Shard4.shard_exchange

private theorem local5 : Invariant FCP.BFSSFixed52ExchangeChunks.Shard5.blocks := FCP.BFSSFixed52ExchangeChunks.Shard5.shard_exchange

private theorem local6 : Invariant FCP.BFSSFixed52ExchangeChunks.Shard6.blocks := FCP.BFSSFixed52ExchangeChunks.Shard6.shard_exchange

private theorem local7 : Invariant FCP.BFSSFixed52ExchangeChunks.Shard7.blocks := FCP.BFSSFixed52ExchangeChunks.Shard7.shard_exchange

def allBlocks : List (Fin 256) := (FCP.BFSSFixed52ExchangeChunks.Shard0.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard1.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard2.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard3.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard4.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks)))))))

section
attribute [local irreducible] Invariant

private theorem suffix7 : Invariant FCP.BFSSFixed52ExchangeChunks.Shard7.blocks := local7

private theorem suffix6 : Invariant (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks) :=
  append_invariant FCP.BFSSFixed52ExchangeChunks.Shard6.blocks FCP.BFSSFixed52ExchangeChunks.Shard7.blocks local6 suffix7

private theorem suffix5 : Invariant (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks)) :=
  append_invariant FCP.BFSSFixed52ExchangeChunks.Shard5.blocks (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks) local5 suffix6

private theorem suffix4 : Invariant (FCP.BFSSFixed52ExchangeChunks.Shard4.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks))) :=
  append_invariant FCP.BFSSFixed52ExchangeChunks.Shard4.blocks (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks)) local4 suffix5

private theorem suffix3 : Invariant (FCP.BFSSFixed52ExchangeChunks.Shard3.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard4.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks)))) :=
  append_invariant FCP.BFSSFixed52ExchangeChunks.Shard3.blocks (FCP.BFSSFixed52ExchangeChunks.Shard4.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks))) local3 suffix4

private theorem suffix2 : Invariant (FCP.BFSSFixed52ExchangeChunks.Shard2.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard3.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard4.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks))))) :=
  append_invariant FCP.BFSSFixed52ExchangeChunks.Shard2.blocks (FCP.BFSSFixed52ExchangeChunks.Shard3.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard4.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks)))) local2 suffix3

private theorem suffix1 : Invariant (FCP.BFSSFixed52ExchangeChunks.Shard1.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard2.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard3.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard4.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks)))))) :=
  append_invariant FCP.BFSSFixed52ExchangeChunks.Shard1.blocks (FCP.BFSSFixed52ExchangeChunks.Shard2.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard3.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard4.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks))))) local1 suffix2

private theorem suffix0 : Invariant (FCP.BFSSFixed52ExchangeChunks.Shard0.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard1.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard2.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard3.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard4.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks))))))) :=
  append_invariant FCP.BFSSFixed52ExchangeChunks.Shard0.blocks (FCP.BFSSFixed52ExchangeChunks.Shard1.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard2.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard3.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard4.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard5.blocks ++ (FCP.BFSSFixed52ExchangeChunks.Shard6.blocks ++ FCP.BFSSFixed52ExchangeChunks.Shard7.blocks)))))) local0 suffix1

private theorem assembled : Invariant allBlocks := suffix0

end

theorem all_blocks_covered : allBlocks.Perm (List.finRange 256) := by
  change ([41, 50, 101, 166, 37, 38, 117, 174, 76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224, 42, 49, 102, 165, 57, 58, 118, 173, 79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227, 45, 54, 121, 186, 77, 150, 197, 198, 80, 136, 116, 172, 112, 168, 88, 152, 204, 212, 125, 190, 33, 34, 12, 20, 92, 156, 236, 244, 216, 60, 248, 252, 46, 53, 122, 185, 78, 149, 217, 218, 83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255, 69, 134, 201, 210, 81, 138, 73, 146, 109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0, 70, 133, 202, 209, 82, 137, 74, 145, 110, 181, 75, 147, 43, 51, 103, 167, 10, 17, 66, 129, 234, 241, 221, 222, 99, 163, 29, 30, 39, 7, 195, 3, 89, 154, 205, 214, 105, 178, 85, 142, 113, 170, 84, 140, 44, 52, 120, 184, 13, 22, 93, 158, 237, 246, 229, 230, 124, 188, 225, 226, 56, 24, 220, 28, 90, 153, 206, 213, 106, 177, 86, 141, 114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] : List (Fin 256)).Perm (List.finRange 256)
  decide +kernel

#print axioms all_blocks_covered

theorem all_records_exchange (m : Occupation) :
    recordSum (exchangeMask m).val (exchangeGroupRecords allBlocks) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords allBlocks) := assembled m

#print axioms all_records_exchange

private theorem source_sum (t : Occupation) :
    recordSum t.val (exchangeGroupRecords allBlocks) = seedCoefficient t.val := by
  unfold exchangeGroupRecords
  rw [recordSum_perm_color t.val (all_blocks_covered.flatMap_right colorSourceBlock)]
  exact colorSourceAll_sum t FCP.BFSSFixed52ColorPartitionFull.GlobalAssembly.all_blocks_checked

theorem frozen_signed_exchange (m : Occupation) :
    seedCoefficient (exchangeMask m).val = exchangeSign m * seedCoefficient m.val := by
  calc
    _ = recordSum (exchangeMask m).val (exchangeGroupRecords allBlocks) := (source_sum (exchangeMask m)).symm
    _ = exchangeSign m * recordSum m.val (exchangeGroupRecords allBlocks) := all_records_exchange m
    _ = _ := congrArg (fun x : ℤ => exchangeSign m * x) (source_sum m)

#print axioms frozen_signed_exchange

theorem literal_plane02_zero (m : Occupation) :
    packedColorPlane (0 : Fin 3) (2 : Fin 3) (integerPacked (fun t => seedCoefficient t.val)) m = 0 :=
  packedPlane02_zero_of_signed_exchange (fun t => seedCoefficient t.val) frozen_signed_exchange FCP.BFSSFixed52ColorPartitionFull.GlobalAssembly.literal_plane01_zero m

#print axioms literal_plane02_zero

end FCP.BFSSFixed52ExchangeChunks.GlobalExchange
