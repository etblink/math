import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange
import diagnostics.Fixed52Generated.P6R000Range
import diagnostics.Fixed52Generated.P6R004Range
import diagnostics.Fixed52Generated.P6R008Range
import diagnostics.Fixed52Generated.P6R012Range
import diagnostics.Fixed52Generated.P6R016Range
import diagnostics.Fixed52Generated.P6R020Range
import diagnostics.Fixed52Generated.P6R024Range
import diagnostics.Fixed52Generated.P6R028Range
import diagnostics.Fixed52Generated.P6R032Range
import diagnostics.Fixed52Generated.P6R036Range
import diagnostics.Fixed52Generated.P6R040Range
import diagnostics.Fixed52Generated.P6R044Range
import diagnostics.Fixed52Generated.P6R048Range
import diagnostics.Fixed52Generated.P6R052Range
import diagnostics.Fixed52Generated.P6R056Range
import diagnostics.Fixed52Generated.P6R060Range
import diagnostics.Fixed52Generated.P6R064Range
import diagnostics.Fixed52Generated.P6R068Range
import diagnostics.Fixed52Generated.P6R072Range
import diagnostics.Fixed52Generated.P6R076Range
import diagnostics.Fixed52Generated.P6R080Range
import diagnostics.Fixed52Generated.P6R084Range
import diagnostics.Fixed52Generated.P6R088Range
import diagnostics.Fixed52Generated.P6R092Range
import diagnostics.Fixed52Generated.P6R096Range
import diagnostics.Fixed52Generated.P6R100Range
import diagnostics.Fixed52Generated.P6R104Range
import diagnostics.Fixed52Generated.P6R108Range
import diagnostics.Fixed52Generated.P6R112Range
import diagnostics.Fixed52Generated.P6R116Range
import diagnostics.Fixed52Generated.P6R120Range
import diagnostics.Fixed52Generated.P6R124Range
import diagnostics.Fixed52Generated.P6R128Range
import diagnostics.Fixed52Generated.P6R132Range
import diagnostics.Fixed52Generated.P6R136Range
import diagnostics.Fixed52Generated.P6R140Range
import diagnostics.Fixed52Generated.P6R144Range
import diagnostics.Fixed52Generated.P6R148Range
import diagnostics.Fixed52Generated.P6R152Range
import diagnostics.Fixed52Generated.P6R156Range
import diagnostics.Fixed52Generated.P6R160Range
import diagnostics.Fixed52Generated.P6R164Range
import diagnostics.Fixed52Generated.P6R168Range
import diagnostics.Fixed52Generated.P6R172Range
import diagnostics.Fixed52Generated.P6R176Range
import diagnostics.Fixed52Generated.P6R180Range
import diagnostics.Fixed52Generated.P6R184Range
import diagnostics.Fixed52Generated.P6R188Range
import diagnostics.Fixed52Generated.P6R192Range
import diagnostics.Fixed52Generated.P6R196Range
import diagnostics.Fixed52Generated.P6R200Range
import diagnostics.Fixed52Generated.P6R204Range
import diagnostics.Fixed52Generated.P6R208Range
import diagnostics.Fixed52Generated.P6R212Range
import diagnostics.Fixed52Generated.P6R216Range
import diagnostics.Fixed52Generated.P6R220Range
import diagnostics.Fixed52Generated.P6R224Range
import diagnostics.Fixed52Generated.P6R228Range
import diagnostics.Fixed52Generated.P6R232Range
import diagnostics.Fixed52Generated.P6R236Range
import diagnostics.Fixed52Generated.P6R240Range
import diagnostics.Fixed52Generated.P6R244Range
import diagnostics.Fixed52Generated.P6R248Range
import diagnostics.Fixed52Generated.P6R252Range

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

theorem global_plane6_range0_8 : ActiveBucketRange 6 0 8 :=
  activeBucketRange_join 6 0 4 8
    FCP.BFSSFixed52Independent.Generated.P6R000.range_zero FCP.BFSSFixed52Independent.Generated.P6R004.range_zero

theorem global_plane6_range8_16 : ActiveBucketRange 6 8 16 :=
  activeBucketRange_join 6 8 12 16
    FCP.BFSSFixed52Independent.Generated.P6R008.range_zero FCP.BFSSFixed52Independent.Generated.P6R012.range_zero

theorem global_plane6_range16_24 : ActiveBucketRange 6 16 24 :=
  activeBucketRange_join 6 16 20 24
    FCP.BFSSFixed52Independent.Generated.P6R016.range_zero FCP.BFSSFixed52Independent.Generated.P6R020.range_zero

theorem global_plane6_range24_32 : ActiveBucketRange 6 24 32 :=
  activeBucketRange_join 6 24 28 32
    FCP.BFSSFixed52Independent.Generated.P6R024.range_zero FCP.BFSSFixed52Independent.Generated.P6R028.range_zero

theorem global_plane6_range32_40 : ActiveBucketRange 6 32 40 :=
  activeBucketRange_join 6 32 36 40
    FCP.BFSSFixed52Independent.Generated.P6R032.range_zero FCP.BFSSFixed52Independent.Generated.P6R036.range_zero

theorem global_plane6_range40_48 : ActiveBucketRange 6 40 48 :=
  activeBucketRange_join 6 40 44 48
    FCP.BFSSFixed52Independent.Generated.P6R040.range_zero FCP.BFSSFixed52Independent.Generated.P6R044.range_zero

theorem global_plane6_range48_56 : ActiveBucketRange 6 48 56 :=
  activeBucketRange_join 6 48 52 56
    FCP.BFSSFixed52Independent.Generated.P6R048.range_zero FCP.BFSSFixed52Independent.Generated.P6R052.range_zero

theorem global_plane6_range56_64 : ActiveBucketRange 6 56 64 :=
  activeBucketRange_join 6 56 60 64
    FCP.BFSSFixed52Independent.Generated.P6R056.range_zero FCP.BFSSFixed52Independent.Generated.P6R060.range_zero

theorem global_plane6_range64_72 : ActiveBucketRange 6 64 72 :=
  activeBucketRange_join 6 64 68 72
    FCP.BFSSFixed52Independent.Generated.P6R064.range_zero FCP.BFSSFixed52Independent.Generated.P6R068.range_zero

theorem global_plane6_range72_80 : ActiveBucketRange 6 72 80 :=
  activeBucketRange_join 6 72 76 80
    FCP.BFSSFixed52Independent.Generated.P6R072.range_zero FCP.BFSSFixed52Independent.Generated.P6R076.range_zero

theorem global_plane6_range80_88 : ActiveBucketRange 6 80 88 :=
  activeBucketRange_join 6 80 84 88
    FCP.BFSSFixed52Independent.Generated.P6R080.range_zero FCP.BFSSFixed52Independent.Generated.P6R084.range_zero

theorem global_plane6_range88_96 : ActiveBucketRange 6 88 96 :=
  activeBucketRange_join 6 88 92 96
    FCP.BFSSFixed52Independent.Generated.P6R088.range_zero FCP.BFSSFixed52Independent.Generated.P6R092.range_zero

theorem global_plane6_range96_104 : ActiveBucketRange 6 96 104 :=
  activeBucketRange_join 6 96 100 104
    FCP.BFSSFixed52Independent.Generated.P6R096.range_zero FCP.BFSSFixed52Independent.Generated.P6R100.range_zero

theorem global_plane6_range104_112 : ActiveBucketRange 6 104 112 :=
  activeBucketRange_join 6 104 108 112
    FCP.BFSSFixed52Independent.Generated.P6R104.range_zero FCP.BFSSFixed52Independent.Generated.P6R108.range_zero

theorem global_plane6_range112_120 : ActiveBucketRange 6 112 120 :=
  activeBucketRange_join 6 112 116 120
    FCP.BFSSFixed52Independent.Generated.P6R112.range_zero FCP.BFSSFixed52Independent.Generated.P6R116.range_zero

theorem global_plane6_range120_128 : ActiveBucketRange 6 120 128 :=
  activeBucketRange_join 6 120 124 128
    FCP.BFSSFixed52Independent.Generated.P6R120.range_zero FCP.BFSSFixed52Independent.Generated.P6R124.range_zero

theorem global_plane6_range128_136 : ActiveBucketRange 6 128 136 :=
  activeBucketRange_join 6 128 132 136
    FCP.BFSSFixed52Independent.Generated.P6R128.range_zero FCP.BFSSFixed52Independent.Generated.P6R132.range_zero

theorem global_plane6_range136_144 : ActiveBucketRange 6 136 144 :=
  activeBucketRange_join 6 136 140 144
    FCP.BFSSFixed52Independent.Generated.P6R136.range_zero FCP.BFSSFixed52Independent.Generated.P6R140.range_zero

theorem global_plane6_range144_152 : ActiveBucketRange 6 144 152 :=
  activeBucketRange_join 6 144 148 152
    FCP.BFSSFixed52Independent.Generated.P6R144.range_zero FCP.BFSSFixed52Independent.Generated.P6R148.range_zero

theorem global_plane6_range152_160 : ActiveBucketRange 6 152 160 :=
  activeBucketRange_join 6 152 156 160
    FCP.BFSSFixed52Independent.Generated.P6R152.range_zero FCP.BFSSFixed52Independent.Generated.P6R156.range_zero

theorem global_plane6_range160_168 : ActiveBucketRange 6 160 168 :=
  activeBucketRange_join 6 160 164 168
    FCP.BFSSFixed52Independent.Generated.P6R160.range_zero FCP.BFSSFixed52Independent.Generated.P6R164.range_zero

theorem global_plane6_range168_176 : ActiveBucketRange 6 168 176 :=
  activeBucketRange_join 6 168 172 176
    FCP.BFSSFixed52Independent.Generated.P6R168.range_zero FCP.BFSSFixed52Independent.Generated.P6R172.range_zero

theorem global_plane6_range176_184 : ActiveBucketRange 6 176 184 :=
  activeBucketRange_join 6 176 180 184
    FCP.BFSSFixed52Independent.Generated.P6R176.range_zero FCP.BFSSFixed52Independent.Generated.P6R180.range_zero

theorem global_plane6_range184_192 : ActiveBucketRange 6 184 192 :=
  activeBucketRange_join 6 184 188 192
    FCP.BFSSFixed52Independent.Generated.P6R184.range_zero FCP.BFSSFixed52Independent.Generated.P6R188.range_zero

theorem global_plane6_range192_200 : ActiveBucketRange 6 192 200 :=
  activeBucketRange_join 6 192 196 200
    FCP.BFSSFixed52Independent.Generated.P6R192.range_zero FCP.BFSSFixed52Independent.Generated.P6R196.range_zero

theorem global_plane6_range200_208 : ActiveBucketRange 6 200 208 :=
  activeBucketRange_join 6 200 204 208
    FCP.BFSSFixed52Independent.Generated.P6R200.range_zero FCP.BFSSFixed52Independent.Generated.P6R204.range_zero

theorem global_plane6_range208_216 : ActiveBucketRange 6 208 216 :=
  activeBucketRange_join 6 208 212 216
    FCP.BFSSFixed52Independent.Generated.P6R208.range_zero FCP.BFSSFixed52Independent.Generated.P6R212.range_zero

theorem global_plane6_range216_224 : ActiveBucketRange 6 216 224 :=
  activeBucketRange_join 6 216 220 224
    FCP.BFSSFixed52Independent.Generated.P6R216.range_zero FCP.BFSSFixed52Independent.Generated.P6R220.range_zero

theorem global_plane6_range224_232 : ActiveBucketRange 6 224 232 :=
  activeBucketRange_join 6 224 228 232
    FCP.BFSSFixed52Independent.Generated.P6R224.range_zero FCP.BFSSFixed52Independent.Generated.P6R228.range_zero

theorem global_plane6_range232_240 : ActiveBucketRange 6 232 240 :=
  activeBucketRange_join 6 232 236 240
    FCP.BFSSFixed52Independent.Generated.P6R232.range_zero FCP.BFSSFixed52Independent.Generated.P6R236.range_zero

theorem global_plane6_range240_248 : ActiveBucketRange 6 240 248 :=
  activeBucketRange_join 6 240 244 248
    FCP.BFSSFixed52Independent.Generated.P6R240.range_zero FCP.BFSSFixed52Independent.Generated.P6R244.range_zero

theorem global_plane6_range248_256 : ActiveBucketRange 6 248 256 :=
  activeBucketRange_join 6 248 252 256
    FCP.BFSSFixed52Independent.Generated.P6R248.range_zero FCP.BFSSFixed52Independent.Generated.P6R252.range_zero

theorem global_plane6_range0_16 : ActiveBucketRange 6 0 16 :=
  activeBucketRange_join 6 0 8 16
    global_plane6_range0_8 global_plane6_range8_16

theorem global_plane6_range16_32 : ActiveBucketRange 6 16 32 :=
  activeBucketRange_join 6 16 24 32
    global_plane6_range16_24 global_plane6_range24_32

theorem global_plane6_range32_48 : ActiveBucketRange 6 32 48 :=
  activeBucketRange_join 6 32 40 48
    global_plane6_range32_40 global_plane6_range40_48

theorem global_plane6_range48_64 : ActiveBucketRange 6 48 64 :=
  activeBucketRange_join 6 48 56 64
    global_plane6_range48_56 global_plane6_range56_64

theorem global_plane6_range64_80 : ActiveBucketRange 6 64 80 :=
  activeBucketRange_join 6 64 72 80
    global_plane6_range64_72 global_plane6_range72_80

theorem global_plane6_range80_96 : ActiveBucketRange 6 80 96 :=
  activeBucketRange_join 6 80 88 96
    global_plane6_range80_88 global_plane6_range88_96

theorem global_plane6_range96_112 : ActiveBucketRange 6 96 112 :=
  activeBucketRange_join 6 96 104 112
    global_plane6_range96_104 global_plane6_range104_112

theorem global_plane6_range112_128 : ActiveBucketRange 6 112 128 :=
  activeBucketRange_join 6 112 120 128
    global_plane6_range112_120 global_plane6_range120_128

theorem global_plane6_range128_144 : ActiveBucketRange 6 128 144 :=
  activeBucketRange_join 6 128 136 144
    global_plane6_range128_136 global_plane6_range136_144

theorem global_plane6_range144_160 : ActiveBucketRange 6 144 160 :=
  activeBucketRange_join 6 144 152 160
    global_plane6_range144_152 global_plane6_range152_160

theorem global_plane6_range160_176 : ActiveBucketRange 6 160 176 :=
  activeBucketRange_join 6 160 168 176
    global_plane6_range160_168 global_plane6_range168_176

theorem global_plane6_range176_192 : ActiveBucketRange 6 176 192 :=
  activeBucketRange_join 6 176 184 192
    global_plane6_range176_184 global_plane6_range184_192

theorem global_plane6_range192_208 : ActiveBucketRange 6 192 208 :=
  activeBucketRange_join 6 192 200 208
    global_plane6_range192_200 global_plane6_range200_208

theorem global_plane6_range208_224 : ActiveBucketRange 6 208 224 :=
  activeBucketRange_join 6 208 216 224
    global_plane6_range208_216 global_plane6_range216_224

theorem global_plane6_range224_240 : ActiveBucketRange 6 224 240 :=
  activeBucketRange_join 6 224 232 240
    global_plane6_range224_232 global_plane6_range232_240

theorem global_plane6_range240_256 : ActiveBucketRange 6 240 256 :=
  activeBucketRange_join 6 240 248 256
    global_plane6_range240_248 global_plane6_range248_256

theorem global_plane6_range0_32 : ActiveBucketRange 6 0 32 :=
  activeBucketRange_join 6 0 16 32
    global_plane6_range0_16 global_plane6_range16_32

theorem global_plane6_range32_64 : ActiveBucketRange 6 32 64 :=
  activeBucketRange_join 6 32 48 64
    global_plane6_range32_48 global_plane6_range48_64

theorem global_plane6_range64_96 : ActiveBucketRange 6 64 96 :=
  activeBucketRange_join 6 64 80 96
    global_plane6_range64_80 global_plane6_range80_96

theorem global_plane6_range96_128 : ActiveBucketRange 6 96 128 :=
  activeBucketRange_join 6 96 112 128
    global_plane6_range96_112 global_plane6_range112_128

theorem global_plane6_range128_160 : ActiveBucketRange 6 128 160 :=
  activeBucketRange_join 6 128 144 160
    global_plane6_range128_144 global_plane6_range144_160

theorem global_plane6_range160_192 : ActiveBucketRange 6 160 192 :=
  activeBucketRange_join 6 160 176 192
    global_plane6_range160_176 global_plane6_range176_192

theorem global_plane6_range192_224 : ActiveBucketRange 6 192 224 :=
  activeBucketRange_join 6 192 208 224
    global_plane6_range192_208 global_plane6_range208_224

theorem global_plane6_range224_256 : ActiveBucketRange 6 224 256 :=
  activeBucketRange_join 6 224 240 256
    global_plane6_range224_240 global_plane6_range240_256

theorem global_plane6_range0_64 : ActiveBucketRange 6 0 64 :=
  activeBucketRange_join 6 0 32 64
    global_plane6_range0_32 global_plane6_range32_64

theorem global_plane6_range64_128 : ActiveBucketRange 6 64 128 :=
  activeBucketRange_join 6 64 96 128
    global_plane6_range64_96 global_plane6_range96_128

theorem global_plane6_range128_192 : ActiveBucketRange 6 128 192 :=
  activeBucketRange_join 6 128 160 192
    global_plane6_range128_160 global_plane6_range160_192

theorem global_plane6_range192_256 : ActiveBucketRange 6 192 256 :=
  activeBucketRange_join 6 192 224 256
    global_plane6_range192_224 global_plane6_range224_256

theorem global_plane6_range0_128 : ActiveBucketRange 6 0 128 :=
  activeBucketRange_join 6 0 64 128
    global_plane6_range0_64 global_plane6_range64_128

theorem global_plane6_range128_256 : ActiveBucketRange 6 128 256 :=
  activeBucketRange_join 6 128 192 256
    global_plane6_range128_192 global_plane6_range192_256

theorem global_plane6_range0_256 : ActiveBucketRange 6 0 256 :=
  activeBucketRange_join 6 0 128 256
    global_plane6_range0_128 global_plane6_range128_256

#print axioms global_plane6_range0_256

end
end FCP.BFSSFixed52Independent
