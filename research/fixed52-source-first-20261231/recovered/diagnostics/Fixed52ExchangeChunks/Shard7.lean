import diagnostics.Fixed52ExchangeChunks.T014
import diagnostics.Fixed52ExchangeChunks.T021
import diagnostics.Fixed52ExchangeChunks.T027
import diagnostics.Fixed52ExchangeChunks.T031
import diagnostics.Fixed52ExchangeChunks.T047
import diagnostics.Fixed52ExchangeChunks.T055
import diagnostics.Fixed52ExchangeChunks.T059
import diagnostics.Fixed52ExchangeChunks.T086
import diagnostics.Fixed52ExchangeChunks.T087
import diagnostics.Fixed52ExchangeChunks.T090
import diagnostics.Fixed52ExchangeChunks.T094
import diagnostics.Fixed52ExchangeChunks.T106
import diagnostics.Fixed52ExchangeChunks.T114
import diagnostics.Fixed52ExchangeChunks.T123
import diagnostics.Fixed52ExchangeChunks.T127
import diagnostics.Fixed52ExchangeChunks.T141
import diagnostics.Fixed52ExchangeChunks.T143
import diagnostics.Fixed52ExchangeChunks.T153
import diagnostics.Fixed52ExchangeChunks.T157
import diagnostics.Fixed52ExchangeChunks.T169
import diagnostics.Fixed52ExchangeChunks.T177
import diagnostics.Fixed52ExchangeChunks.T187
import diagnostics.Fixed52ExchangeChunks.T191
import diagnostics.Fixed52ExchangeChunks.T206
import diagnostics.Fixed52ExchangeChunks.T213
import diagnostics.Fixed52ExchangeChunks.T223
import diagnostics.Fixed52ExchangeChunks.T238
import diagnostics.Fixed52ExchangeChunks.T245
import diagnostics.Fixed52ExchangeChunks.T249
import diagnostics.Fixed52ExchangeChunks.T250
import diagnostics.Fixed52ExchangeChunks.T253
import diagnostics.Fixed52ExchangeChunks.T254

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.Shard7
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

private theorem orbit0 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [90, 153]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [90, 153]) := by
  intro m
  have hp : exchangeGroupRecords [90, 153] = colorSourceBlock 90 ++ colorSourceBlock 153 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T153.block_transport, FCP.BFSSFixed52ExchangeChunks.T090.block_transport]
  ring

private theorem orbit1 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [206, 213]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [206, 213]) := by
  intro m
  have hp : exchangeGroupRecords [206, 213] = colorSourceBlock 206 ++ colorSourceBlock 213 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T213.block_transport, FCP.BFSSFixed52ExchangeChunks.T206.block_transport]
  ring

private theorem orbit2 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [106, 177]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [106, 177]) := by
  intro m
  have hp : exchangeGroupRecords [106, 177] = colorSourceBlock 106 ++ colorSourceBlock 177 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T177.block_transport, FCP.BFSSFixed52ExchangeChunks.T106.block_transport]
  ring

private theorem orbit3 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [86, 141]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [86, 141]) := by
  intro m
  have hp : exchangeGroupRecords [86, 141] = colorSourceBlock 86 ++ colorSourceBlock 141 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T141.block_transport, FCP.BFSSFixed52ExchangeChunks.T086.block_transport]
  ring

private theorem orbit4 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [114, 169]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [114, 169]) := by
  intro m
  have hp : exchangeGroupRecords [114, 169] = colorSourceBlock 114 ++ colorSourceBlock 169 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T169.block_transport, FCP.BFSSFixed52ExchangeChunks.T114.block_transport]
  ring

private theorem orbit5 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [87, 143]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [87, 143]) := by
  intro m
  have hp : exchangeGroupRecords [87, 143] = colorSourceBlock 87 ++ colorSourceBlock 143 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T143.block_transport, FCP.BFSSFixed52ExchangeChunks.T087.block_transport]
  ring

private theorem orbit6 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [47, 55]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [47, 55]) := by
  intro m
  have hp : exchangeGroupRecords [47, 55] = colorSourceBlock 47 ++ colorSourceBlock 55 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T055.block_transport, FCP.BFSSFixed52ExchangeChunks.T047.block_transport]
  ring

private theorem orbit7 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [123, 187]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [123, 187]) := by
  intro m
  have hp : exchangeGroupRecords [123, 187] = colorSourceBlock 123 ++ colorSourceBlock 187 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T187.block_transport, FCP.BFSSFixed52ExchangeChunks.T123.block_transport]
  ring

private theorem orbit8 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [14, 21]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [14, 21]) := by
  intro m
  have hp : exchangeGroupRecords [14, 21] = colorSourceBlock 14 ++ colorSourceBlock 21 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T021.block_transport, FCP.BFSSFixed52ExchangeChunks.T014.block_transport]
  ring

private theorem orbit9 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [94, 157]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [94, 157]) := by
  intro m
  have hp : exchangeGroupRecords [94, 157] = colorSourceBlock 94 ++ colorSourceBlock 157 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T157.block_transport, FCP.BFSSFixed52ExchangeChunks.T094.block_transport]
  ring

private theorem orbit10 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [238, 245]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [238, 245]) := by
  intro m
  have hp : exchangeGroupRecords [238, 245] = colorSourceBlock 238 ++ colorSourceBlock 245 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T245.block_transport, FCP.BFSSFixed52ExchangeChunks.T238.block_transport]
  ring

private theorem orbit11 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [249, 250]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [249, 250]) := by
  intro m
  have hp : exchangeGroupRecords [249, 250] = colorSourceBlock 249 ++ colorSourceBlock 250 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T250.block_transport, FCP.BFSSFixed52ExchangeChunks.T249.block_transport]
  ring

private theorem orbit12 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [127, 191]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [127, 191]) := by
  intro m
  have hp : exchangeGroupRecords [127, 191] = colorSourceBlock 127 ++ colorSourceBlock 191 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T191.block_transport, FCP.BFSSFixed52ExchangeChunks.T127.block_transport]
  ring

private theorem orbit13 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [253, 254]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [253, 254]) := by
  intro m
  have hp : exchangeGroupRecords [253, 254] = colorSourceBlock 253 ++ colorSourceBlock 254 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T254.block_transport, FCP.BFSSFixed52ExchangeChunks.T253.block_transport]
  ring

private theorem orbit14 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [59]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [59]) := by
  intro m
  have hp : exchangeGroupRecords [59] = colorSourceBlock 59 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T059.block_transport m

private theorem orbit15 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [27]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [27]) := by
  intro m
  have hp : exchangeGroupRecords [27] = colorSourceBlock 27 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T027.block_transport m

private theorem orbit16 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [223]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [223]) := by
  intro m
  have hp : exchangeGroupRecords [223] = colorSourceBlock 223 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T223.block_transport m

private theorem orbit17 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [31]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [31]) := by
  intro m
  have hp : exchangeGroupRecords [31] = colorSourceBlock 31 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T031.block_transport m

def blocks : List (Fin 256) := [90, 153, 206, 213, 106, 177, 86, 141, 114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31]

private def ExchangeInvariant (bs : List (Fin 256)) : Prop :=
  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)

private theorem invariant_append_named (bs cs : List (Fin 256))
    (hb : ExchangeInvariant bs) (hc : ExchangeInvariant cs) :
    ExchangeInvariant (bs ++ cs) := by
  unfold ExchangeInvariant at *
  exact invariant_append bs cs hb hc

private theorem namedOrbit0 : ExchangeInvariant [90, 153] := orbit0

private theorem namedOrbit1 : ExchangeInvariant [206, 213] := orbit1

private theorem namedOrbit2 : ExchangeInvariant [106, 177] := orbit2

private theorem namedOrbit3 : ExchangeInvariant [86, 141] := orbit3

private theorem namedOrbit4 : ExchangeInvariant [114, 169] := orbit4

private theorem namedOrbit5 : ExchangeInvariant [87, 143] := orbit5

private theorem namedOrbit6 : ExchangeInvariant [47, 55] := orbit6

private theorem namedOrbit7 : ExchangeInvariant [123, 187] := orbit7

private theorem namedOrbit8 : ExchangeInvariant [14, 21] := orbit8

private theorem namedOrbit9 : ExchangeInvariant [94, 157] := orbit9

private theorem namedOrbit10 : ExchangeInvariant [238, 245] := orbit10

private theorem namedOrbit11 : ExchangeInvariant [249, 250] := orbit11

private theorem namedOrbit12 : ExchangeInvariant [127, 191] := orbit12

private theorem namedOrbit13 : ExchangeInvariant [253, 254] := orbit13

private theorem namedOrbit14 : ExchangeInvariant [59] := orbit14

private theorem namedOrbit15 : ExchangeInvariant [27] := orbit15

private theorem namedOrbit16 : ExchangeInvariant [223] := orbit16

private theorem namedOrbit17 : ExchangeInvariant [31] := orbit17

section
attribute [local irreducible] ExchangeInvariant

private theorem suffix17 : ExchangeInvariant [31] := namedOrbit17

private theorem suffix16 : ExchangeInvariant [223, 31] := by
  exact invariant_append_named [223] [31] namedOrbit16 suffix17

private theorem suffix15 : ExchangeInvariant [27, 223, 31] := by
  exact invariant_append_named [27] [223, 31] namedOrbit15 suffix16

private theorem suffix14 : ExchangeInvariant [59, 27, 223, 31] := by
  exact invariant_append_named [59] [27, 223, 31] namedOrbit14 suffix15

private theorem suffix13 : ExchangeInvariant [253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [253, 254] [59, 27, 223, 31] namedOrbit13 suffix14

private theorem suffix12 : ExchangeInvariant [127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [127, 191] [253, 254, 59, 27, 223, 31] namedOrbit12 suffix13

private theorem suffix11 : ExchangeInvariant [249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [249, 250] [127, 191, 253, 254, 59, 27, 223, 31] namedOrbit11 suffix12

private theorem suffix10 : ExchangeInvariant [238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [238, 245] [249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit10 suffix11

private theorem suffix9 : ExchangeInvariant [94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [94, 157] [238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit9 suffix10

private theorem suffix8 : ExchangeInvariant [14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [14, 21] [94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit8 suffix9

private theorem suffix7 : ExchangeInvariant [123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [123, 187] [14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit7 suffix8

private theorem suffix6 : ExchangeInvariant [47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [47, 55] [123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit6 suffix7

private theorem suffix5 : ExchangeInvariant [87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [87, 143] [47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit5 suffix6

private theorem suffix4 : ExchangeInvariant [114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [114, 169] [87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit4 suffix5

private theorem suffix3 : ExchangeInvariant [86, 141, 114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [86, 141] [114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit3 suffix4

private theorem suffix2 : ExchangeInvariant [106, 177, 86, 141, 114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [106, 177] [86, 141, 114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit2 suffix3

private theorem suffix1 : ExchangeInvariant [206, 213, 106, 177, 86, 141, 114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [206, 213] [106, 177, 86, 141, 114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit1 suffix2

private theorem suffix0 : ExchangeInvariant [90, 153, 206, 213, 106, 177, 86, 141, 114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] := by
  exact invariant_append_named [90, 153] [206, 213, 106, 177, 86, 141, 114, 169, 87, 143, 47, 55, 123, 187, 14, 21, 94, 157, 238, 245, 249, 250, 127, 191, 253, 254, 59, 27, 223, 31] namedOrbit0 suffix1

private theorem assembled : ExchangeInvariant blocks := suffix0

end

theorem shard_exchange : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords blocks) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords blocks) := assembled

#print axioms shard_exchange

end FCP.BFSSFixed52ExchangeChunks.Shard7
