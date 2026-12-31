import diagnostics.Fixed52ExchangeChunks.T015
import diagnostics.Fixed52ExchangeChunks.T023
import diagnostics.Fixed52ExchangeChunks.T046
import diagnostics.Fixed52ExchangeChunks.T053
import diagnostics.Fixed52ExchangeChunks.T061
import diagnostics.Fixed52ExchangeChunks.T062
import diagnostics.Fixed52ExchangeChunks.T063
import diagnostics.Fixed52ExchangeChunks.T078
import diagnostics.Fixed52ExchangeChunks.T083
import diagnostics.Fixed52ExchangeChunks.T091
import diagnostics.Fixed52ExchangeChunks.T095
import diagnostics.Fixed52ExchangeChunks.T115
import diagnostics.Fixed52ExchangeChunks.T119
import diagnostics.Fixed52ExchangeChunks.T122
import diagnostics.Fixed52ExchangeChunks.T126
import diagnostics.Fixed52ExchangeChunks.T139
import diagnostics.Fixed52ExchangeChunks.T149
import diagnostics.Fixed52ExchangeChunks.T155
import diagnostics.Fixed52ExchangeChunks.T159
import diagnostics.Fixed52ExchangeChunks.T171
import diagnostics.Fixed52ExchangeChunks.T175
import diagnostics.Fixed52ExchangeChunks.T185
import diagnostics.Fixed52ExchangeChunks.T189
import diagnostics.Fixed52ExchangeChunks.T207
import diagnostics.Fixed52ExchangeChunks.T215
import diagnostics.Fixed52ExchangeChunks.T217
import diagnostics.Fixed52ExchangeChunks.T218
import diagnostics.Fixed52ExchangeChunks.T219
import diagnostics.Fixed52ExchangeChunks.T239
import diagnostics.Fixed52ExchangeChunks.T247
import diagnostics.Fixed52ExchangeChunks.T251
import diagnostics.Fixed52ExchangeChunks.T255

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.Shard3
open OAI.BFSSQuantum FCP.BFSSFixed52

private theorem invariant_append (bs cs : List (Fin 256))
    (hb : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords bs))
    (hc : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords cs) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords cs)) :
    ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords (bs ++ cs)) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords (bs ++ cs)) := by
  intro m
  unfold exchangeGroupRecords at *
  rw [List.flatMap_append, recordSum_append_color, recordSum_append_color, hb m, hc m, mul_add]

private theorem orbit0 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [46, 53]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [46, 53]) := by
  intro m
  have hp : exchangeGroupRecords [46, 53] = colorSourceBlock 46 ++ colorSourceBlock 53 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T053.block_transport, FCP.BFSSFixed52ExchangeChunks.T046.block_transport]
  ring

private theorem orbit1 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [122, 185]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [122, 185]) := by
  intro m
  have hp : exchangeGroupRecords [122, 185] = colorSourceBlock 122 ++ colorSourceBlock 185 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T185.block_transport, FCP.BFSSFixed52ExchangeChunks.T122.block_transport]
  ring

private theorem orbit2 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [78, 149]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [78, 149]) := by
  intro m
  have hp : exchangeGroupRecords [78, 149] = colorSourceBlock 78 ++ colorSourceBlock 149 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T149.block_transport, FCP.BFSSFixed52ExchangeChunks.T078.block_transport]
  ring

private theorem orbit3 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [217, 218]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [217, 218]) := by
  intro m
  have hp : exchangeGroupRecords [217, 218] = colorSourceBlock 217 ++ colorSourceBlock 218 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T218.block_transport, FCP.BFSSFixed52ExchangeChunks.T217.block_transport]
  ring

private theorem orbit4 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [83, 139]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [83, 139]) := by
  intro m
  have hp : exchangeGroupRecords [83, 139] = colorSourceBlock 83 ++ colorSourceBlock 139 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T139.block_transport, FCP.BFSSFixed52ExchangeChunks.T083.block_transport]
  ring

private theorem orbit5 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [119, 175]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [119, 175]) := by
  intro m
  have hp : exchangeGroupRecords [119, 175] = colorSourceBlock 119 ++ colorSourceBlock 175 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T175.block_transport, FCP.BFSSFixed52ExchangeChunks.T119.block_transport]
  ring

private theorem orbit6 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [115, 171]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [115, 171]) := by
  intro m
  have hp : exchangeGroupRecords [115, 171] = colorSourceBlock 115 ++ colorSourceBlock 171 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T171.block_transport, FCP.BFSSFixed52ExchangeChunks.T115.block_transport]
  ring

private theorem orbit7 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [91, 155]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [91, 155]) := by
  intro m
  have hp : exchangeGroupRecords [91, 155] = colorSourceBlock 91 ++ colorSourceBlock 155 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T155.block_transport, FCP.BFSSFixed52ExchangeChunks.T091.block_transport]
  ring

private theorem orbit8 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [207, 215]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [207, 215]) := by
  intro m
  have hp : exchangeGroupRecords [207, 215] = colorSourceBlock 207 ++ colorSourceBlock 215 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T215.block_transport, FCP.BFSSFixed52ExchangeChunks.T207.block_transport]
  ring

private theorem orbit9 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [126, 189]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [126, 189]) := by
  intro m
  have hp : exchangeGroupRecords [126, 189] = colorSourceBlock 126 ++ colorSourceBlock 189 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T189.block_transport, FCP.BFSSFixed52ExchangeChunks.T126.block_transport]
  ring

private theorem orbit10 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [61, 62]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [61, 62]) := by
  intro m
  have hp : exchangeGroupRecords [61, 62] = colorSourceBlock 61 ++ colorSourceBlock 62 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T062.block_transport, FCP.BFSSFixed52ExchangeChunks.T061.block_transport]
  ring

private theorem orbit11 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [15, 23]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [15, 23]) := by
  intro m
  have hp : exchangeGroupRecords [15, 23] = colorSourceBlock 15 ++ colorSourceBlock 23 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T023.block_transport, FCP.BFSSFixed52ExchangeChunks.T015.block_transport]
  ring

private theorem orbit12 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [95, 159]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [95, 159]) := by
  intro m
  have hp : exchangeGroupRecords [95, 159] = colorSourceBlock 95 ++ colorSourceBlock 159 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T159.block_transport, FCP.BFSSFixed52ExchangeChunks.T095.block_transport]
  ring

private theorem orbit13 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [239, 247]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [239, 247]) := by
  intro m
  have hp : exchangeGroupRecords [239, 247] = colorSourceBlock 239 ++ colorSourceBlock 247 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T247.block_transport, FCP.BFSSFixed52ExchangeChunks.T239.block_transport]
  ring

private theorem orbit14 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [219]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [219]) := by
  intro m
  have hp : exchangeGroupRecords [219] = colorSourceBlock 219 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T219.block_transport m

private theorem orbit15 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [63]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [63]) := by
  intro m
  have hp : exchangeGroupRecords [63] = colorSourceBlock 63 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T063.block_transport m

private theorem orbit16 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [251]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [251]) := by
  intro m
  have hp : exchangeGroupRecords [251] = colorSourceBlock 251 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T251.block_transport m

private theorem orbit17 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [255]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [255]) := by
  intro m
  have hp : exchangeGroupRecords [255] = colorSourceBlock 255 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T255.block_transport m

def blocks : List (Fin 256) := [46, 53, 122, 185, 78, 149, 217, 218, 83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255]

private def ExchangeInvariant (bs : List (Fin 256)) : Prop :=
  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)

private theorem invariant_append_named (bs cs : List (Fin 256))
    (hb : ExchangeInvariant bs) (hc : ExchangeInvariant cs) :
    ExchangeInvariant (bs ++ cs) := by
  unfold ExchangeInvariant at *
  exact invariant_append bs cs hb hc

private theorem namedOrbit0 : ExchangeInvariant [46, 53] := orbit0

private theorem namedOrbit1 : ExchangeInvariant [122, 185] := orbit1

private theorem namedOrbit2 : ExchangeInvariant [78, 149] := orbit2

private theorem namedOrbit3 : ExchangeInvariant [217, 218] := orbit3

private theorem namedOrbit4 : ExchangeInvariant [83, 139] := orbit4

private theorem namedOrbit5 : ExchangeInvariant [119, 175] := orbit5

private theorem namedOrbit6 : ExchangeInvariant [115, 171] := orbit6

private theorem namedOrbit7 : ExchangeInvariant [91, 155] := orbit7

private theorem namedOrbit8 : ExchangeInvariant [207, 215] := orbit8

private theorem namedOrbit9 : ExchangeInvariant [126, 189] := orbit9

private theorem namedOrbit10 : ExchangeInvariant [61, 62] := orbit10

private theorem namedOrbit11 : ExchangeInvariant [15, 23] := orbit11

private theorem namedOrbit12 : ExchangeInvariant [95, 159] := orbit12

private theorem namedOrbit13 : ExchangeInvariant [239, 247] := orbit13

private theorem namedOrbit14 : ExchangeInvariant [219] := orbit14

private theorem namedOrbit15 : ExchangeInvariant [63] := orbit15

private theorem namedOrbit16 : ExchangeInvariant [251] := orbit16

private theorem namedOrbit17 : ExchangeInvariant [255] := orbit17

section
attribute [local irreducible] ExchangeInvariant

private theorem suffix17 : ExchangeInvariant [255] := namedOrbit17

private theorem suffix16 : ExchangeInvariant [251, 255] := by
  exact invariant_append_named [251] [255] namedOrbit16 suffix17

private theorem suffix15 : ExchangeInvariant [63, 251, 255] := by
  exact invariant_append_named [63] [251, 255] namedOrbit15 suffix16

private theorem suffix14 : ExchangeInvariant [219, 63, 251, 255] := by
  exact invariant_append_named [219] [63, 251, 255] namedOrbit14 suffix15

private theorem suffix13 : ExchangeInvariant [239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [239, 247] [219, 63, 251, 255] namedOrbit13 suffix14

private theorem suffix12 : ExchangeInvariant [95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [95, 159] [239, 247, 219, 63, 251, 255] namedOrbit12 suffix13

private theorem suffix11 : ExchangeInvariant [15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [15, 23] [95, 159, 239, 247, 219, 63, 251, 255] namedOrbit11 suffix12

private theorem suffix10 : ExchangeInvariant [61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [61, 62] [15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit10 suffix11

private theorem suffix9 : ExchangeInvariant [126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [126, 189] [61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit9 suffix10

private theorem suffix8 : ExchangeInvariant [207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [207, 215] [126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit8 suffix9

private theorem suffix7 : ExchangeInvariant [91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [91, 155] [207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit7 suffix8

private theorem suffix6 : ExchangeInvariant [115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [115, 171] [91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit6 suffix7

private theorem suffix5 : ExchangeInvariant [119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [119, 175] [115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit5 suffix6

private theorem suffix4 : ExchangeInvariant [83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [83, 139] [119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit4 suffix5

private theorem suffix3 : ExchangeInvariant [217, 218, 83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [217, 218] [83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit3 suffix4

private theorem suffix2 : ExchangeInvariant [78, 149, 217, 218, 83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [78, 149] [217, 218, 83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit2 suffix3

private theorem suffix1 : ExchangeInvariant [122, 185, 78, 149, 217, 218, 83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [122, 185] [78, 149, 217, 218, 83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit1 suffix2

private theorem suffix0 : ExchangeInvariant [46, 53, 122, 185, 78, 149, 217, 218, 83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] := by
  exact invariant_append_named [46, 53] [122, 185, 78, 149, 217, 218, 83, 139, 119, 175, 115, 171, 91, 155, 207, 215, 126, 189, 61, 62, 15, 23, 95, 159, 239, 247, 219, 63, 251, 255] namedOrbit0 suffix1

private theorem assembled : ExchangeInvariant blocks := suffix0

end

theorem shard_exchange : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords blocks) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords blocks) := assembled

#print axioms shard_exchange

end FCP.BFSSFixed52ExchangeChunks.Shard3
